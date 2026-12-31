#!/usr/bin/env node
// Tests for everything in site/lib.
//
// The frontend is hand-written down to sha256 and keccak256, which is only
// defensible if those pieces are pinned by vectors rather than by confidence.
// Everything with a published test vector is checked against it; everything
// else is checked against a live replica, so the agent, the candid decoder and
// the certificate reader are exercised on bytes the IC actually produced
// rather than on bytes this repo also wrote.
//
//   node tools/test-site-lib.mjs                 # offline tests only
//   node tools/test-site-lib.mjs --live <id>     # plus a live local replica
//
// `--live` takes the poll canister id (dfx canister id poll).

import { execFileSync } from "node:child_process";
import { createHash, webcrypto } from "node:crypto";
// The site libraries reach WebCrypto through the browser global; provide it
// under Node 18, where it exists but is not global.
if (!globalThis.crypto) globalThis.crypto = webcrypto;
import { mkdtempSync, readdirSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { runInThisContext } from "node:vm";
import { sha256, sha224, toHex, utf8, fromHex, concat } from "../site/lib/sha256.js";
import { keccak256, selector, sha3_256 } from "../site/lib/keccak.js";
import {
  ANONYMOUS,
  principalToBytes,
  principalToText,
  derEncodeEd25519,
  selfAuthenticating,
} from "../site/lib/principal.js";
import * as cbor from "../site/lib/cbor.js";
import * as candid from "../site/lib/candid.js";
import { Agent, Ed25519Identity, requestId } from "../site/lib/agent.js";
import { certifiedData, parseCertificate, hashTree } from "../site/lib/certificate.js";
import * as eh from "../site/lib/election-hash.js";
import { HOME, config, configFromURL, hostFor, isLocal, movedTo, pageURL, servingHost, siteHostOf } from "../site/config.js";
import { allElections, computeVerdict, firstView, GREEN, YELLOW, RED, BAD } from "../site/lib/verifier.js";
import { canisterState, localRootKey, registryRecord, siteHostState } from "../site/lib/provenance.js";
import { Verifier } from "../site/lib/ic-git-core.js";
import { newSelection } from "../site/lib/selection.js";

/// The identity used for the administrative calls the live test needs
/// (creating an election and enrolling the generated voter). Named rather than
/// ambient, for the reason in tools/check.sh: an administrative identity that
/// gets picked up from whatever `dfx identity use` ran last is one nobody
/// chose.
///
/// `||` rather than `??` on purpose: shell's `${VAR:-default}` treats an
/// exported-but-empty variable as unset, and `??` does not. With `??`, an empty
/// `ADMIN_IDENTITY` from a CI matrix or a sourced env file would make
/// demo-election.sh fall back to its default and pass, then send `--identity ''`
/// from here and die mid-run. The two must agree on what "unset" means.
const ADMIN_IDENTITY = process.env.ADMIN_IDENTITY || "icvote-localtest-admin";

let passed = 0;
let failed = 0;

function check(label, actual, expected) {
  const a = typeof actual === "object" ? JSON.stringify(actual) : String(actual);
  const e = typeof expected === "object" ? JSON.stringify(expected) : String(expected);
  if (a === e) {
    passed++;
    console.log(`  ok    ${label}`);
  } else {
    failed++;
    console.log(`  FAIL  ${label}\n          expected ${e}\n          actual   ${a}`);
  }
}

/// A group that throws is a failure, and the checks it never reached with it.
/// Most groups are not awaited, so without the catch the throw is a rejection
/// nobody holds, which the boot test below swallows for the page's sake: the
/// run then ended "0 failed", exit 0, short of every check after the throw.
async function group(name, fn) {
  console.log(`\n${name}`);
  try {
    return await fn();
  } catch (e) {
    failed++;
    console.log(`  FAIL  ${name}: the group threw\n          ${e?.stack ?? e}`);
  }
}

// --- hashing --------------------------------------------------------------

group("sha256 / sha224 (NIST vectors)", () => {
  check("sha256('')", toHex(sha256(utf8(""))),
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
  check("sha256('abc')", toHex(sha256(utf8("abc"))),
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
  check("sha256(448-bit msg)", toHex(sha256(utf8("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"))),
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1");
  // Multi-block, exercising the padding branch where length spills a block.
  check("sha256(1,000,000 x 'a')", toHex(sha256(utf8("a".repeat(1000000)))),
    "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0");
  check("sha224('abc')", toHex(sha224(utf8("abc"))),
    "23097d223405d8228642a477bda255b32aadbce4bda0b3f7e36c9da7");
});

group("keccak256", () => {
  check("keccak256('')", toHex(keccak256(utf8(""))),
    "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470");
  check("keccak256('abc')", toHex(keccak256(utf8("abc"))),
    "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45");
  // The selector ic-git pins in docs/ATTESTATION.md. If this fails, our
  // keccak is wrong and every registry read would hit the wrong slot.
  check("selector('get(string)')", selector("get(string)"), "693ec85e");

  // The permutation, cross-checked against Node's own SHA3-256 rather than
  // against digests written from memory. SHA3-256 and keccak256 are the same
  // sponge with a different padding byte, so agreeing on every length that
  // crosses a block boundary is agreement about all 24 rounds.
  let sha3Mismatch = null;
  for (const n of [0, 1, 135, 136, 137, 271, 272, 273, 500]) {
    const msg = utf8("a".repeat(n));
    const ours = toHex(sha3_256(msg));
    const theirs = createHash("sha3-256").update(Buffer.from(msg)).digest("hex");
    if (ours !== theirs && !sha3Mismatch) sha3Mismatch = `length ${n}: ${ours} != ${theirs}`;
  }
  check("permutation agrees with Node's sha3-256 across block boundaries", sha3Mismatch, null);
});

group("principals", () => {
  check("management canister", principalToText(new Uint8Array([])), "aaaaa-aa");
  check("anonymous", principalToText(ANONYMOUS), "2vxsx-fae");
  check("round-trip", principalToText(principalToBytes("2vxsx-fae")), "2vxsx-fae");
  const known = "umobs-yiaaa-aaaab-agyrq-cai";
  check("round-trip (canister)", principalToText(principalToBytes(known)), known);
  let threw = false;
  try {
    principalToBytes("2vxsx-faf");
  } catch {
    threw = true;
  }
  check("rejects a bad checksum", threw, true);
});

group("cbor", () => {
  const value = new Map([
    ["request_type", "query"],
    ["arg", new Uint8Array([1, 2, 3])],
    ["ingress_expiry", 1785026947500345000n],
    ["paths", [[utf8("time")]]],
  ]);
  const round = cbor.decode(cbor.encode(value));
  check("text survives", round.get("request_type"), "query");
  check("bytes survive", toHex(round.get("arg")), "010203");
  check("u64 survives", round.get("ingress_expiry"), 1785026947500345000n);
  check("nested arrays survive", toHex(round.get("paths")[0][0]), toHex(utf8("time")));
  let threw = false;
  try {
    cbor.decode(new Uint8Array([0xa1, 0x61, 0x61, 0x01, 0xff]));
  } catch {
    threw = true;
  }
  check("rejects trailing bytes", threw, true);
});

group("candid encoding", () => {
  check("encodeArgs([nat64 0])", toHex(candid.encodeArgs([["nat64", 0n]])),
    "4449444c0001780000000000000000");
  check("encodeArgs([nat64 1, nat32 2])",
    toHex(candid.encodeArgs([["nat64", 1n], ["nat32", 2]])),
    "4449444c000278790100000000000000" + "02000000");
  // blob is `vec nat8`: one type-table entry (6d 7b), shared by every blob
  // argument, values length-prefixed.
  check("encodeArgs([blob 010203])",
    toHex(candid.encodeArgs([["blob", new Uint8Array([1, 2, 3])]])),
    "4449444c016d7b010003010203");
  check("encodeArgs([nat64 1, blob 0102, blob ff]) shares the table entry",
    toHex(candid.encodeArgs([["nat64", 1n], ["blob", new Uint8Array([1, 2])], ["blob", new Uint8Array([255])]])),
    "4449444c016d7b03780000" + "0100000000000000" + "020102" + "01ff");
  let threw = false;
  try {
    candid.encodeArgs([["text", "hello"]]);
  } catch {
    threw = true;
  }
  check("refuses unsupported argument types", threw, true);
  check("fieldHash('id') is stable", candid.fieldHash("id"), 23515);
});

group("candid decoding knows where the reply ends", () => {
  const refusal = (hex) => { try { candid.decodeOne(fromHex(hex), principalToText); return null; } catch (e) { return e.message; } };
  const one = "4449444c0001780100000000000000"; // (1 : nat64)
  check("a whole reply", candid.decodeOne(fromHex(one), principalToText), 1n);
  check("a byte after the last value is refused", refusal(one + "00"), "1 bytes follow the candid reply's last value");
  check("a nat64 cut short is refused", refusal(one.slice(0, -2)), "truncated candid message");
  check("a nat32 cut short is refused", refusal("4449444c000179010000"), "truncated candid message");
  // vec null, claiming 2^42 values in no bytes: refused by its count, not
  // walked.
  check("a vec that claims more values than bytes are left is refused",
    refusal("4449444c016d7f010080808080808001"), "truncated candid message: a vec of 4398046511104 values in 0 bytes");
  // vec nat8 and a record still read: (record { id = 7 : nat64 }, blob 0102).
  const id = candid.leb(candid.fieldHash("id")).map((b) => b.toString(16).padStart(2, "0")).join("");
  check("a record and a blob read whole",
    (() => { const [rec, blob] = candid.decodeArgs(fromHex("4449444c026c01" + id + "786d7b020001" + "0700000000000000" + "020102"), principalToText); return [String(rec.id), toHex(blob)]; })(),
    ["7", "0102"]);
});

group("request id (representation-independent hash)", () => {
  // Field order must not change the id; that is the property the whole
  // signing scheme rests on.
  const a = requestId({ request_type: "call", method_name: "cast", sender: ANONYMOUS });
  const b = requestId({ sender: ANONYMOUS, method_name: "cast", request_type: "call" });
  check("order-independent", toHex(a), toHex(b));
  const c = requestId({ request_type: "call", method_name: "casT", sender: ANONYMOUS });
  check("content-sensitive", toHex(a) !== toHex(c), true);
  // The interface spec's own example, and a number: hashed as its unsigned
  // LEB128 (624485 is e5 8e 26), which candid.js writes for both uses.
  check("the interface spec's example request",
    toHex(requestId({ request_type: "call", canister_id: fromHex("00000000000004d2"), method_name: "hello", arg: fromHex("4449444c00fd2a") })),
    "8781291c347db32a9d8c10eb62b710fce5a93be676474c42babc74c51858f94b");
  check("leb(624485)", toHex(new Uint8Array(candid.leb(624485))), "e58e26");
  check("a number is hashed as its LEB128", toHex(requestId({ n: 624485n })),
    toHex(sha256(concat(sha256(utf8("n")), sha256(fromHex("e58e26"))))));
});

await group("identity storage round-trip", async () => {
  // Regression: WebCrypto's pkcs8 export is v1 (private seed only), and an
  // earlier fromPkcs8 read the last 32 bytes as the public key -- so every
  // reloaded identity silently became a different principal, which on a live
  // canister reads as NotEligible for an enrolled voter.
  const a = await Ed25519Identity.generate();
  const b = await Ed25519Identity.fromPkcs8(await a.exportPkcs8());
  check("pkcs8 round-trip preserves the principal", b.principalText, a.principalText);
  const msg = utf8("round-trip signing check");
  const sig = await b.signMessage(msg);
  const key = await crypto.subtle.importKey("raw", a.der.slice(12), { name: "Ed25519" }, false, ["verify"]);
  check("the reloaded key still signs for the original public key",
    await crypto.subtle.verify({ name: "Ed25519" }, key, sig, msg), true);
});

group("election hashing", () => {
  // Chain order-sensitivity and manifest binding, matching the Rust tests.
  const m = "a".repeat(64);
  const g = eh.logGenesis(m);
  const k1 = new Uint8Array(44).fill(1);
  const k2 = new Uint8Array(44).fill(2);
  const s1 = new Uint8Array(64).fill(8);
  const s2 = new Uint8Array(64).fill(9);
  const ab = eh.logAppend(eh.logAppend(g, 0, k1, 0, 1, 9, s1), 1, k2, 1, 2, 9, s2);
  const ba = eh.logAppend(eh.logAppend(g, 0, k2, 1, 2, 9, s2), 1, k1, 0, 1, 9, s1);
  check("chain is order-sensitive", ab !== ba, true);
  check("chain is bound to its manifest",
    eh.logAppend(eh.logGenesis("b".repeat(64)), 0, k1, 0, 1, 9, s1) !== eh.logAppend(g, 0, k1, 0, 1, 9, s1), true);
  check("chain commits to the signature",
    eh.logAppend(g, 0, k1, 0, 1, 9, s1) !== eh.logAppend(g, 0, k1, 0, 1, 9, s2), true);
  check("chain commits to the signature's expiry",
    eh.logAppend(g, 0, k1, 0, 1, 9, s1) !== eh.logAppend(g, 0, k1, 0, 1, 8, s1), true);
  // The signed ballot message separates every field, matching the Rust test.
  const cid = "umobs-yiaaa-aaaab-agyrq-cai";
  const base = toHex(eh.ballotSigMessage(cid, m, 0, 9n));
  check("ballot message binds the canister",
    base !== toHex(eh.ballotSigMessage("aaaaa-aa", m, 0, 9n)), true);
  check("ballot message binds the manifest",
    base !== toHex(eh.ballotSigMessage(cid, "b".repeat(64), 0, 9n)), true);
  check("ballot message binds the choice",
    base !== toHex(eh.ballotSigMessage(cid, m, 1, 9n)), true);
  check("ballot message binds the expiry",
    base !== toHex(eh.ballotSigMessage(cid, m, 0, 8n)), true);
  check("ballot message accepts pre-decoded canister bytes",
    toHex(eh.ballotSigMessage(principalToBytes(cid), m, 0, 9n)), base);
  // The manifest commits to the trustee policy, matching the Rust test
  // `trustees_and_threshold_are_bound_into_the_manifest`. A policy the hash
  // did not cover could be swapped after the trustees approved it.
  const draft = {
    id: 1n, title: "t", question: "q", options: ["a", "b"], admin: cid,
    trustees: [], threshold: 0, roll_hash: "0".repeat(64),
    pin: {
      repo: "r", commit: "c", bundle_sha256: "b", site_canister: "s",
      module_sha256: "m", poll_module_sha256: "p", registry_chain_id: 1n, registry_address: "0x0",
    },
  };
  const mh0 = eh.manifestHash(draft);
  check("manifest hash binds the trustee list",
    mh0 !== eh.manifestHash({ ...draft, trustees: ["aaaaa-aa"] }), true);
  check("manifest hash binds the threshold",
    mh0 !== eh.manifestHash({ ...draft, threshold: 1 }), true);
  // Witness recomputation over every shape, as in hashing.rs.
  const leaves = Array.from({ length: 9 }, (_, i) => toHex(sha256(utf8(`leaf${i}`))));
  const root = buildRoot(leaves);
  for (let i = 0; i < leaves.length; i++) {
    check(`witness[${i}] recomputes the root`, eh.merkleRecompute(leaves[i], witness(leaves, i)), root);
  }
});

function buildRoot(leaves) {
  if (leaves.length === 0) return eh.merkleEmpty();
  let level = [...leaves];
  while (level.length > 1) {
    const next = [];
    let i = 0;
    for (; i + 1 < level.length; i += 2) next.push(eh.merkleNode(level[i], level[i + 1]));
    if (i < level.length) next.push(level[i]);
    level = next;
  }
  return level[0];
}

function witness(leaves, index) {
  const steps = [];
  let level = [...leaves];
  let idx = index;
  while (level.length > 1) {
    const next = [];
    let i = 0;
    for (; i + 1 < level.length; i += 2) next.push(eh.merkleNode(level[i], level[i + 1]));
    const promoted = i < level.length;
    if (promoted) next.push(level[i]);
    if (!(promoted && idx === level.length - 1)) {
      steps.push(
        idx % 2 === 0
          ? { sibling: level[idx + 1], sibling_is_right: true }
          : { sibling: level[idx - 1], sibling_is_right: false }
      );
    }
    idx = Math.floor(idx / 2);
    level = next;
  }
  return steps;
}

// --- the verdict ----------------------------------------------------------

group("trustees attesting the count (election-hash.js trusteesAttesting)", () => {
  const manifest = { trustees: ["t1", "t2", "t3"] };
  const rec = (ballots, subject = "aa") => ({ stage: { Close: null }, subject, ballots });
  const yes = (trustee) => ({ trustee, approve: true });
  check("two of three approve", eh.trusteesAttesting(rec([yes("t1"), yes("t2"), { trustee: "t3", approve: false }]), manifest, "aa"), 2);
  check("a trustee listed twice counts once", eh.trusteesAttesting(rec([yes("t1"), yes("t1")]), manifest, "aa"), 1);
  check("...and not at all when one of the entries rejects", eh.trusteesAttesting(rec([yes("t1"), { trustee: "t1", approve: false }]), manifest, "aa"), 0);
  check("an outsider does not count", eh.trusteesAttesting(rec([yes("t9"), yes("t2")]), manifest, "aa"), 1);
  check("approvals of another tally do not count", eh.trusteesAttesting(rec([yes("t1"), yes("t2")], "bb"), manifest, "aa"), 0);
  check("no record: none", eh.trusteesAttesting(null, manifest, "aa"), 0);
});

group("what a voter is shown is what the signature covers (election-hash.js ballotText)", () => {
  // The manifest is hashed and the choice signed against that hash, as a
  // number. The view is another query's answer: one that swapped two
  // options must not change what is shown beside each number.
  const manifest = { id: 7, title: "Budget", question: "Adopt it?", options: ["Yes", "No"], manifest_hash: "ignored" };
  const lying = { id: 7, title: "Budget", question: "Reject it?", options: ["No", "Yes"], phase: { Open: null } };
  check("an open election: the manifest's text and order, whatever the view says", eh.ballotText(lying, manifest), { id: 7, title: "Budget", question: "Adopt it?", options: ["Yes", "No"] });
  check("a draft with no manifest: the view's", eh.ballotText(lying, null), { id: 7, title: "Budget", question: "Reject it?", options: ["No", "Yes"] });
  // And the page asks nothing else for them.
  const app = readFileSync(new URL("../site/app.js", import.meta.url), "utf8");
  check("app.js reads no title, question or options off the view", /\bview\.(title|question|options)\b/.test(app), false);
});

group("what the page shows first (verifier.js firstView)", () => {
  const e = (id, phase) => ({ id, phase: { [phase]: null } });
  const none = firstView([]);
  check("no elections: nothing checked, so YELLOW, and no ballot", [none.verdict?.verdict, none.verdict?.ballot, none.verdict?.checks], [YELLOW, "blocked", []]);
  check("...saying there are none, not asking for a choice", [none.summary.startsWith("No elections yet."), /pick/i.test(none.summary)], [true, false]);
  const chosen = (list) => { const v = firstView(list); return [String(v.select), v.verdict ?? null]; };
  check("one election, not open: opened at once", chosen([e(4n, "Draft")]), ["4", null]);
  check("several, one of them open: that one", chosen([e(1n, "Closed"), e(2n, "Open"), e(3n, "Draft")]), ["2", null]);
  for (const [what, list] of [["several, none open", [e(1n, "Closed"), e(2n, "Draft")]], ["several open", [e(1n, "Open"), e(2n, "Open")]]]) {
    const v = firstView(list);
    check(`${what}: a choice asked for, YELLOW and no ballot`, [String(v.select), v.verdict?.verdict, v.verdict?.ballot, v.summary.startsWith("Pick an election.")], ["undefined", YELLOW, "blocked", true]);
  }
});

await group("the elections are read a page at a time (verifier.js allElections)", async () => {
  // A canister of ids 1..7 that answers three to a page.
  const ids = [1n, 2n, 3n, 4n, 5n, 6n, 7n];
  const asked = [];
  const canister = async (from, limit) => {
    asked.push([from, limit]);
    const rest = ids.filter((id) => id >= from);
    const elections = rest.slice(0, 3).map((id) => ({ id }));
    return { elections, next: rest.length > 3 ? rest[3] : null };
  };
  const all = await allElections(canister, 50);
  check("every election once, in order", all.map((e) => String(e.id)), ids.map(String));
  check("asked from where each page said the next starts", asked.map(([from, limit]) => `${from}/${limit}`), ["0/50", "4/50", "7/50"]);
  check("none: an empty list", await allElections(async () => ({ elections: [], next: null })), []);
  // A canister that names a next page it has already given is not
  // followed round and round.
  const thrown = async (fn) => { try { await fn(); return null; } catch (e) { return e.message; } };
  const round = await thrown(() => allElections(async () => ({ elections: [{ id: 1n }], next: 0n })));
  check("a list that does not go forward is refused", /does not go forward/.test(round ?? ""), true);
  // And the page asks for them no other way.
  const app = readFileSync(new URL("../site/app.js", import.meta.url), "utf8");
  check("app.js lists elections by the page", [/query\("list_elections"\)/.test(app), /list_elections_page/.test(app)], [false, true]);
});

group("one election on screen, one ballot form (selection.js)", () => {
  // Two open elections with the voter on both rolls, A = [Yes, No] and
  // B = [Reject, Adopt, Abstain]: the case in which a form left over from A
  // would cast into B, with A's option number.
  const me = "voter-principal";
  const election = (id, options, phase = { Open: null }) => ({
    view: { id, phase, manifest_hash: `hash-${id}` },
    manifest: { id, title: `Election ${id}`, question: "?", options },
    roll: [me], log: [], head: {}, approvals: [],
    board: { manifestHash: `computed-${id}` },
  });
  const A = () => election(1n, ["Yes", "No"]);
  const B = () => election(2n, ["Reject", "Adopt", "Abstain"]);
  const green = { verdict: GREEN, ballot: "allowed" };
  const yellow = { verdict: YELLOW, ballot: "requires-acknowledgement" };
  const red = { verdict: RED, ballot: "blocked" };
  const refusal = (fn) => { try { fn(); return null; } catch (e) { return e.message; } };
  const changed = /The election on screen changed before this ballot was sent\. Nothing was cast\./;

  // One election, start to finish.
  let s = newSelection(me);
  check("before any pick there is no ballot", [s.ballot().gate, s.ballot().options, s.ballot().ticket], ["loading", null, null]);
  check("...and token 0 is no pick", [s.holds(0), s.loaded(0, A()), s.checked(0, green)], [false, false, false]);
  const a = s.select(1n);
  check("picked: no options, no ticket", [String(s.id), s.ballot().gate, s.ballot().options, s.ballot().ticket], ["1", "loading", null, null]);
  check("a verdict before the election's data is not kept", [s.checked(a, green), s.verdict], [false, null]);
  check("loaded", s.loaded(a, A()), true);
  check("loaded but unchecked: still no options, no ticket", [s.ballot().gate, s.ballot().options, s.ballot().ticket], ["checking", null, null]);
  check("checked", s.checked(a, green), true);
  const ticketA = s.ballot().ticket;
  check("checked GREEN: the options, and a ticket naming the election, the hash this client computed and the options",
    [s.ballot().gate, String(ticketA.electionId), ticketA.manifestHash, ticketA.options], ["none", "1", "computed-1", ["Yes", "No"]]);
  check("the ticket cannot be edited", [Object.isFrozen(ticketA), Object.isFrozen(ticketA.options)], [true, true]);
  check("a second verdict for the same pick is not kept", [s.checked(a, red), s.verdict.verdict], [false, GREEN]);
  check("nor a second load", s.loaded(a, B()), false);

  // The finding: B is picked while A's form is up.
  const b = s.select(2n);
  check("picking B drops A's data and verdict at once", [s.current, s.verdict, s.ballot().gate, s.ballot().ticket], [null, null, "loading", null]);
  check("A's form, submitted before B has loaded, is refused", changed.test(refusal(() => s.begin(ticketA, 1)) ?? ""), true);
  s.loaded(b, B());
  check("...and after B has loaded, unchecked", changed.test(refusal(() => s.begin(ticketA, 1)) ?? ""), true);
  check("no cast was admitted", s.casting, false);
  // A's slow check ends now.
  check("A's check, ending late, is not kept", [s.checked(a, green), s.verdict, s.ballot().gate], [false, null, "checking"]);
  check("A's data, arriving late, is not kept", [s.loaded(a, A()), s.current.manifest.id.toString()], [false, "2"]);
  s.checked(b, green);
  check("...and after B's own check: A's ticket is still not B's", changed.test(refusal(() => s.begin(ticketA, 1)) ?? ""), true);
  const ticketB = s.ballot().ticket;
  check("B's ticket is B's", [String(ticketB.electionId), ticketB.manifestHash, ticketB.options], ["2", "computed-2", ["Reject", "Adopt", "Abstain"]]);
  const order = s.begin(ticketB, 1);
  check("a cast on B's ticket carries B's id, hash and the option at that number",
    [String(order.electionId), order.manifestHash, order.choice, order.option], ["2", "computed-2", 1, "Adopt"]);
  check("while it is on its way no other election can be picked", [s.casting, s.select(1n), s.holds(b)], [true, null, true]);
  check("...and no second cast starts", /already on its way/.test(refusal(() => s.begin(ticketB, 0)) ?? ""), true);
  s.end();
  check("once it has ended one can", s.select(1n) !== null, true);

  // A ticket copied by hand is held to what is on screen.
  s = newSelection(me);
  let t = s.select(2n);
  s.loaded(t, B());
  s.checked(t, green);
  const real = s.ballot().ticket;
  for (const [label, forged] of [
    ["another election's id", { ...real, electionId: 1n }],
    ["another manifest hash", { ...real, manifestHash: "computed-1" }],
    ["a shorter option list", { ...real, options: ["Reject", "Adopt"] }],
    ["the options in another order", { ...real, options: ["Adopt", "Reject", "Abstain"] }],
    ["another pick's token", { ...real, token: real.token + 1 }],
  ]) {
    check(`a ticket with ${label} is refused`, changed.test(refusal(() => s.begin(forged, 0)) ?? ""), true);
  }
  check("no ticket at all is refused", changed.test(refusal(() => s.begin(null, 0)) ?? ""), true);
  for (const choice of [-1, 3, 1.5, NaN]) {
    check(`option number ${choice} is refused`, refusal(() => s.begin(real, choice)), "Pick one of the options shown.");
  }
  check("none of those started a cast", s.casting, false);

  // The verdict decides, per pick.
  const under = (data, verdict) => {
    const sel = newSelection(me);
    const token = sel.select(data.view.id);
    sel.loaded(token, data);
    sel.checked(token, verdict);
    return { sel, token };
  };
  let u = under(A(), red);
  check("RED: the options are shown, and no ticket", [u.sel.ballot().gate, u.sel.ballot().options, u.sel.ballot().ticket], ["blocked", ["Yes", "No"], null]);
  check("...and RED cannot be acknowledged away", [u.sel.acknowledge(u.token, true), u.sel.ballot().ticket], [false, null]);
  u = under(A(), yellow);
  check("YELLOW: no ticket until acknowledged", [u.sel.ballot().gate, u.sel.ballot().ticket], ["acknowledge", null]);
  check("...an acknowledgement under another pick's token is not kept", [u.sel.acknowledge(u.token + 1, true), u.sel.ballot().ticket], [false, null]);
  check("...acknowledged: a ticket", [u.sel.acknowledge(u.token, true), u.sel.ballot().gate, u.sel.ballot().ticket !== null], [true, "none", true]);
  const acked = u.sel.ballot().ticket;
  const next = u.sel.select(2n);
  u.sel.loaded(next, B());
  u.sel.checked(next, yellow);
  check("...and the acknowledgement does not carry to the next election", [u.sel.ballot().gate, u.sel.ballot().ticket], ["acknowledge", null]);
  check("...nor does the ticket it enabled", changed.test(refusal(() => u.sel.begin(acked, 0)) ?? ""), true);

  u = under(election(1n, ["Yes", "No"], { Closed: null }), green);
  check("a closed election: its phase, no ticket", [u.sel.ballot().gate, u.sel.ballot().phase, u.sel.ballot().ticket], ["phase", "Closed", null]);
  u = under({ ...A(), manifest: null, board: undefined }, green);
  check("a draft with no manifest: no options, no ticket", [u.sel.ballot().gate, u.sel.ballot().options, u.sel.ballot().ticket], ["unopened", null, null]);
  u = under({ ...A(), log: [{ voter: me }] }, green);
  check("a voter already in the log: no ticket", [u.sel.ballot().gate, u.sel.ballot().ticket], ["none", null]);
  u = under({ ...A(), board: undefined }, green);
  check("no recomputed manifest hash: no ticket", u.sel.ballot().ticket, null);
  // The options are the manifest's, whatever the view says (ballotText).
  u = under({ ...A(), view: { id: 1n, phase: { Open: null }, options: ["No", "Yes"] } }, green);
  check("the ticket's options are the manifest's", u.sel.ballot().ticket.options, ["Yes", "No"]);

  // And the page keeps no election of its own beside the selection's.
  const app = readFileSync(new URL("../site/app.js", import.meta.url), "utf8");
  check("app.js holds no current election, verdict or acknowledgement of its own",
    /state\.(current|verdict|acknowledged|loadSeq)\b/.test(app), false);
  const onCast = app.slice(app.indexOf("async function onCast("), app.indexOf("function renderBoard("));
  check("onCast is found", onCast.length > 0 && app.indexOf("function renderBoard(") > 0, true);
  check("onCast signs and sends what the ticket admitted", [
    /state\.sel\.begin\(ticket, /.test(onCast),
    /order\.manifestHash/.test(onCast), /\["nat64", order\.electionId\]/.test(onCast), /\["nat32", order\.choice\]/.test(onCast),
  ], [true, true, true, true]);
  check("...and reads the selection for nothing else", onCast.match(/state\.sel\.\w+/g).sort().filter((m, i, all) => all.indexOf(m) === i),
    ["state.sel.begin", "state.sel.end", "state.sel.holds"]);
  const select = app.slice(app.indexOf("async function selectElection("), app.indexOf("async function loadElection("));
  check("selectElection empties the screen before its first await",
    select.indexOf("renderSelecting();") > 0 && select.indexOf("renderSelecting();") < select.indexOf("await "), true);
  check("...and draws a verdict only if the selection kept it",
    /if \(!state\.sel\.checked\(token, verdict\)\) return;\n\s*renderVerdict\(verdict\);\n\s*renderBallot\(\);/.test(select), true);
});

group("verdict rules", () => {
  // ic-git's two canisters and their governors, as config.js names them:
  // ic-git itself (the authority, the poll canister's controller) and the
  // git canister that serves the page. The governors run one module.
  const IC_GIT = "umobs-yiaaa-aaaab-agyrq-cai";
  const SITE = "34koz-jyaaa-aaaab-ahejq-cai";
  const GOVERNOR = { id: "kdnwp-tqaaa-aaaab-ahhaa-cai", module: "e".repeat(64) };
  const SITE_GOVERNOR = { id: "b53er-iyaaa-aaaab-ahg7q-cai", module: "e".repeat(64) };
  const pin = {
    repo: "ic-vote",
    commit: "a".repeat(40),
    bundle_sha256: "b".repeat(64),
    site_canister: SITE,
    module_sha256: "c".repeat(64),
    poll_module_sha256: "7".repeat(64),
    registry_chain_id: 11155111,
    registry_address: "0x0000000000000000000000000000000000000001",
  };
  const HOST = "jbylq-daaaa-aaaab-ahhla-cai";
  // A certified state as ic-git's core reports one it accepted.
  const certified = (moduleHash, controllers, extra = {}) =>
    ({ certified: true, moduleHash, controllers, stale: false, checks: [], ...extra });
  // One it refused: nothing read, the failing check named.
  const refused = (id, label, detail) =>
    ({ certified: false, moduleHash: null, controllers: null, stale: false, checks: [{ id: "C1", ok: true, label: "read", detail: "" }, { id, ok: false, label, detail }] });
  const healthy = {
    pin,
    served: { sha256: "b".repeat(64), commitHeader: "a".repeat(40) },
    registryRecord: { commit: "a".repeat(40), bundleHash: "b".repeat(64), updatedAt: 1n },
    site: certified("c".repeat(64), [SITE_GOVERNOR.id]),
    icGit: certified("5".repeat(64), [GOVERNOR.id]),
    poll: certified("7".repeat(64), [IC_GIT]),
    governor: certified(GOVERNOR.module, []),
    siteGovernor: certified(SITE_GOVERNOR.module, []),
    appRecord: { commit: "a".repeat(40), bundleHash: "7".repeat(64), updatedAt: 1n },
    canisterRecord: { commit: "d".repeat(40), bundleHash: "5".repeat(64), updatedAt: 1n },
    gitRecord: { commit: "f".repeat(40), bundleHash: "c".repeat(64), updatedAt: 1n },
    // The site host the page came from, as the core's readSiteHost reports one.
    siteHost: {
      canister: HOST, siteHost: true, repo: "ic-vote", commit: "a".repeat(40), moduleHash: "2".repeat(64),
      controllers: [SITE], stale: false, checks: [{ id: "H1", ok: true }, { id: "H2", ok: true }],
    },
    hostRecord: { commit: "f".repeat(40), bundleHash: "2".repeat(64), updatedAt: 1n },
    anchors: {
      icGit: IC_GIT,
      site: SITE,
      host: HOST,
      registries: { 11155111: { address: pin.registry_address, rpc: "" } },
      governor: GOVERNOR,
      siteGovernor: SITE_GOVERNOR,
    },
  };
  const detailOf = (verdict, id) => verdict.checks.find((k) => k.id === id)?.detail ?? "";

  check("fully verified is GREEN", computeVerdict(healthy).verdict, GREEN);
  check("GREEN allows the ballot", computeVerdict(healthy).ballot, "allowed");

  check("served bytes differ -> RED",
    computeVerdict({ ...healthy, served: { sha256: "f".repeat(64) } }).verdict, RED);
  check("RED blocks the ballot",
    computeVerdict({ ...healthy, served: { sha256: "f".repeat(64) } }).ballot, "blocked");

  check("registry disagrees with the pin -> RED",
    computeVerdict({
      ...healthy,
      registryRecord: { commit: "9".repeat(40), bundleHash: "b".repeat(64), updatedAt: 1n },
    }).verdict, RED);

  // The pin alone: everything else, record included, agrees with the new
  // module, so only the election's pin can be what fails.
  check("live module hash != pinned -> RED",
    computeVerdict({
      ...healthy,
      site: certified("9".repeat(64), [SITE_GOVERNOR.id]),
      gitRecord: { commit: "f".repeat(40), bundleHash: "9".repeat(64), updatedAt: 1n },
    }).verdict, RED);

  // The gap the review found: the poll canister -- the one that counts the
  // ballots -- was never observed at all, so upgrading it produced no change
  // in any verdict a voter sees.
  const pollUpgraded = {
    ...healthy,
    poll: certified("8".repeat(64), [IC_GIT]),
    appRecord: { commit: "a".repeat(40), bundleHash: "8".repeat(64), updatedAt: 1n },
  };
  check("poll canister upgraded away from its pin -> RED", computeVerdict(pollUpgraded).verdict, RED);
  check("poll canister upgrade blocks the ballot", computeVerdict(pollUpgraded).ballot, "blocked");

  check("poll canister's state unreadable cannot reach GREEN",
    computeVerdict({ ...healthy, poll: { error: "unreachable" } }).verdict, YELLOW);

  // The load-bearing ones: a certificate the core refused -- a signature that
  // does not verify, a key not delegated by the root key -- must never
  // produce GREEN, no matter how healthy everything else is, and must not be
  // read: the verdict says which check refused it, not what the tree held.
  const badSig = refused("C3", "the certificate is signed by that key", "signature does not verify");
  check("a refused serving-canister certificate cannot reach GREEN",
    computeVerdict({ ...healthy, site: badSig }).verdict, YELLOW);
  check("the refusal names the failing check",
    detailOf(computeVerdict({ ...healthy, site: badSig }), "site-read").includes("signature does not verify"), true);
  check("a refused poll-canister certificate cannot reach GREEN",
    computeVerdict({ ...healthy, poll: refused("C2", "the signing key is delegated by the NNS root key", "not signed by the NNS root key") }).verdict, YELLOW);
  check("a stale certificate cannot reach GREEN",
    computeVerdict({ ...healthy, site: certified("c".repeat(64), [SITE_GOVERNOR.id], { stale: true }) }).verdict, YELLOW);
  check("a stale certificate still compares: a mismatch in it is RED",
    computeVerdict({ ...healthy, site: certified("9".repeat(64), [SITE_GOVERNOR.id], { stale: true }) }).verdict, RED);

  // The two pins must not be interchangeable: a site hash accepted in the poll
  // slot would let one canister vouch for the other.
  check("site and poll pins are not interchangeable",
    computeVerdict({
      ...healthy,
      poll: certified("c".repeat(64), [IC_GIT]),
      appRecord: { commit: "a".repeat(40), bundleHash: "c".repeat(64), updatedAt: 1n },
    }).verdict, RED);

  // --- governance: what vouches for the pinned values ---------------------

  // Which canisters are ic-git's comes from the bundle, not the pin. A pin
  // that names another serving canister is RED on its own; and the
  // governance checks are made against the bundle's canisters, so a poll
  // controlled by the pin's impostor -- running ic-git's module, under a
  // pinned governor -- is RED too, not GREEN.
  const OTHER = "aaaaa-aa";
  const impostor = computeVerdict({
    ...healthy,
    pin: { ...pin, site_canister: OTHER },
    poll: certified("7".repeat(64), [OTHER]),
  });
  check("a pin naming another serving canister -> RED", impostor.verdict, RED);
  check("the verdict names both canisters",
    detailOf(impostor, "site-id").includes(OTHER) && detailOf(impostor, "site-id").includes(SITE), true);
  check("a poll controlled by the pin's canister is not governed by ic-git",
    impostor.checks.find((k) => k.id === "poll-governed")?.state, BAD);
  check("no serving canister in config.js is a configuration error, not a pass",
    computeVerdict({ ...healthy, anchors: { ...healthy.anchors, site: undefined } }).verdict, RED);
  check("no ic-git canister in config.js is a configuration error, not a pass",
    computeVerdict({ ...healthy, anchors: { ...healthy.anchors, icGit: undefined } }).verdict, RED);

  // ic-git's split (ic-git docs/CANISTER_SPLIT.md): the page is served by the
  // git canister, and ic-git itself is the poll canister's controller. An
  // election pinned before it names ic-git as the serving canister, and its
  // pinned module is ic-git's of that day: the page refuses it rather than
  // reading one canister as the other.
  const preSplit = computeVerdict({ ...healthy, pin: { ...pin, site_canister: IC_GIT } });
  check("an election pinned before the split (ic-git as the serving canister) -> RED", preSplit.verdict, RED);
  check("the verdict names the canister that served the page",
    detailOf(preSplit, "site-id").includes(IC_GIT) && detailOf(preSplit, "site-id").includes(SITE), true);
  // The git canister holds no keys and controls nothing; a poll canister it
  // controls is not governed by ic-git, whatever the git canister runs.
  const pollByGit = computeVerdict({ ...healthy, poll: certified("7".repeat(64), [SITE]) });
  check("a poll canister controlled by the git canister -> RED", pollByGit.verdict, RED);
  check("the verdict names the git canister as the poll's controller",
    detailOf(pollByGit, "poll-governed").includes("the git canister"), true);

  // Likewise the registry: the pin names a chain and a contract, and the
  // contract must be the one the bundle pins for that chain. Records that
  // agree with the pin prove nothing if the pin chose where they were read.
  const otherRegistry = computeVerdict({ ...healthy, pin: { ...pin, registry_address: "0x0000000000000000000000000000000000000002" } });
  check("a pin naming another registry contract -> RED", otherRegistry.verdict, RED);
  check("the verdict names both contracts",
    detailOf(otherRegistry, "registry-id").includes("0x0000000000000000000000000000000000000002") && detailOf(otherRegistry, "registry-id").includes(pin.registry_address), true);
  check("a pin naming a chain with no configured registry -> RED",
    computeVerdict({ ...healthy, pin: { ...pin, registry_chain_id: 100 } }).verdict, RED);
  check("the registry address compares case-insensitively",
    computeVerdict({ ...healthy, pin: { ...pin, registry_address: pin.registry_address.toUpperCase().replace(/^0X/, "0x") } }).verdict, GREEN);
  check("no registries in config.js is a configuration error, not a pass",
    computeVerdict({ ...healthy, anchors: { ...healthy.anchors, registries: {} } }).verdict, RED);

  const notGoverned = computeVerdict({ ...healthy, poll: certified("7".repeat(64), ["aaaaa-aa", IC_GIT]) });
  check("poll canister with a controller besides ic-git -> RED", notGoverned.verdict, RED);
  check("the verdict says who can change the code that counts",
    detailOf(notGoverned, "poll-governed").includes("without a vote"), true);
  check("an ungoverned poll canister is not judged by a record it has no claim to",
    notGoverned.checks.some((k) => k.id === "poll-record"), false);

  check("governed poll canister with no app record -> RED",
    computeVerdict({ ...healthy, appRecord: null }).verdict, RED);
  check("governed poll canister running a module the record does not approve -> RED",
    computeVerdict({ ...healthy, appRecord: { commit: "a".repeat(40), bundleHash: "6".repeat(64), updatedAt: 1n } }).verdict, RED);
  check("app record unreadable -> YELLOW",
    computeVerdict({ ...healthy, appRecord: { error: "RPC down" } }).verdict, YELLOW);

  // Each of ic-git's canisters under its own governor. The same rules for
  // both, run once for each, and the two governors are not interchangeable.
  for (const [label, key, own, other] of [
    ["serving canister", "site", SITE_GOVERNOR, GOVERNOR],
    ["ic-git", "icGit", GOVERNOR, SITE_GOVERNOR],
  ]) {
    const mod = healthy[key].moduleHash;
    check(`${label} not controlled by its pinned governor -> RED`,
      computeVerdict({ ...healthy, [key]: certified(mod, ["aaaaa-aa"]) }).verdict, RED);
    check(`${label} held by its governor and someone else -> RED`,
      computeVerdict({ ...healthy, [key]: certified(mod, ["aaaaa-aa", own.id]) }).verdict, RED);
    check(`${label} held by nobody is not its governor -> RED`,
      computeVerdict({ ...healthy, [key]: certified(mod, []) }).verdict, RED);
    check(`${label} held by the other canister's governor -> RED`,
      computeVerdict({ ...healthy, [key]: certified(mod, [other.id]) }).verdict, RED);
  }
  check("ic-git's state unreadable cannot reach GREEN",
    computeVerdict({ ...healthy, icGit: { error: "unreachable" } }).verdict, YELLOW);
  check("a refused ic-git certificate cannot reach GREEN",
    computeVerdict({ ...healthy, icGit: badSig }).verdict, YELLOW);

  for (const [label, key, anchor] of [
    ["ic-git's governor", "governor", "governor"],
    ["the git canister's governor", "siteGovernor", "siteGovernor"],
  ]) {
    check(`${label} has a controller -> RED`,
      computeVerdict({ ...healthy, [key]: certified(GOVERNOR.module, ["aaaaa-aa"]) }).verdict, RED);
    check(`${label} runs another module -> RED`,
      computeVerdict({ ...healthy, [key]: certified("f".repeat(64), []) }).verdict, RED);
    check(`${label} unreadable -> YELLOW`,
      computeVerdict({ ...healthy, [key]: { error: "unreachable" } }).verdict, YELLOW);
    check(`${label}'s certificate refused -> YELLOW`,
      computeVerdict({ ...healthy, [key]: badSig }).verdict, YELLOW);
    check(`${label} not pinned is a configuration error, not a pass`,
      computeVerdict({ ...healthy, anchors: { ...healthy.anchors, [anchor]: undefined } }).verdict, RED);
  }
  check("no anchors at all is a configuration error, not a pass",
    computeVerdict({ ...healthy, anchors: {} }).verdict, RED);

  // Under its governor every module each canister runs was voted; the record
  // is corroboration, so its absence or lag warns rather than blocks, as in
  // ic-git's own rule.
  for (const [key, name] of [["canisterRecord", "ic-git#canister"], ["gitRecord", "ic-git#git"]]) {
    check(`${name} record absent -> YELLOW`,
      computeVerdict({ ...healthy, [key]: null }).verdict, YELLOW);
    check(`${name} record naming another module -> YELLOW`,
      computeVerdict({ ...healthy, [key]: { commit: "d".repeat(40), bundleHash: "9".repeat(64), updatedAt: 1n } }).verdict, YELLOW);
    check(`${name} record unreadable -> YELLOW`,
      computeVerdict({ ...healthy, [key]: { error: "RPC down" } }).verdict, YELLOW);
  }
  // Each canister is held to its own record: swapped, neither matches.
  check("the two canisters' records are not interchangeable",
    computeVerdict({ ...healthy, canisterRecord: healthy.gitRecord, gitRecord: healthy.canisterRecord }).verdict, YELLOW);

  // The site host the page came from: held to being the git canister's, for
  // this repo at the pinned commit, on every load.
  const host = (change) => computeVerdict({ ...healthy, siteHost: { ...healthy.siteHost, ...change } });
  const stateOf = (verdict, id) => verdict.checks.find((k) => k.id === id)?.state;
  const hostIds = (verdict) => verdict.checks.filter((k) => k.id.startsWith("host-")).map((k) => k.id);
  check("a site host is checked three ways", hostIds(computeVerdict(healthy)), ["host-governed", "host-site", "host-record"]);
  for (const [whose, controllers] of [["a person", ["aaaaa-aa"]], ["a person beside the git canister", ["aaaaa-aa", SITE]], ["the git canister beside a person", [SITE, "aaaaa-aa"]], ["nobody", []], ["ic-git", [IC_GIT]]]) {
    const v = host({ siteHost: false, controllers, repo: null, commit: null });
    check(`a host controlled by ${whose} -> RED`, [v.verdict, v.ballot, stateOf(v, "host-governed")], [RED, "blocked", BAD]);
  }
  check("a host serving another repo -> RED", stateOf(host({ repo: "someone-else" }), "host-site"), BAD);
  check("a host serving another commit -> RED", [host({ commit: "9".repeat(40) }).verdict, stateOf(host({ commit: "9".repeat(40) }), "host-site")], [RED, BAD]);
  check("a host whose state was not certified -> YELLOW",
    host({ siteHost: false, controllers: null, checks: [{ id: "H1", ok: false, detail: "its state could not be certified" }] }).verdict, YELLOW);
  const mute = host({ siteHost: false, repo: null, commit: null, checks: [{ id: "H1", ok: true }, { id: "H2", ok: false, detail: "its answer carries no certificate" }] });
  check("a host whose answer was refused -> YELLOW, saying why", [mute.verdict, detailOf(mute, "host-site")], [YELLOW, "its answer carries no certificate"]);
  check("a stale host certificate -> YELLOW", host({ stale: true }).verdict, YELLOW);
  check("a host read that failed -> YELLOW", computeVerdict({ ...healthy, siteHost: { error: "unreachable" } }).verdict, YELLOW);
  check("a host not read at all -> YELLOW, never skipped", computeVerdict({ ...healthy, siteHost: null }).verdict, YELLOW);
  check("a host with no git canister to hold it to cannot pass",
    stateOf(computeVerdict({ ...healthy, anchors: { ...healthy.anchors, site: undefined } }), "host-governed"), BAD);
  for (const [what, hostRecord] of [["absent", null], ["naming another module", { commit: "f".repeat(40), bundleHash: "9".repeat(64), updatedAt: 1n }], ["unreadable", { error: "RPC down" }]]) {
    check(`ic-git#site-host record ${what} -> YELLOW`, computeVerdict({ ...healthy, hostRecord }).verdict, YELLOW);
  }
  check("which canister served the page left unsaid is an error, not a pass",
    computeVerdict({ ...healthy, anchors: { ...healthy.anchors, host: undefined } }).verdict, RED);
  // A page the git canister itself serves (a custom domain) has no host.
  const direct = computeVerdict({ ...healthy, siteHost: null, hostRecord: null, anchors: { ...healthy.anchors, host: null } });
  check("served by the git canister itself: no host to check, GREEN", [direct.verdict, hostIds(direct)], [GREEN, []]);

  // ic-git's module is read and judged, not pinned: a voted upgrade of it
  // during the window, with its record, changes nothing the election froze
  // (the poll canister and the served page are each pinned on their own).
  check("a voted, recorded upgrade of ic-git stays GREEN",
    computeVerdict({
      ...healthy,
      icGit: certified("4".repeat(64), [GOVERNOR.id]),
      canisterRecord: { commit: "d".repeat(40), bundleHash: "4".repeat(64), updatedAt: 1n },
    }).verdict, GREEN);

  check("YELLOW requires acknowledgement",
    computeVerdict({ ...healthy, canisterRecord: null }).ballot, "requires-acknowledgement");

  // Change detection may only lower. A malicious upgrade is RED from the
  // checks; the clamp must not lift it to YELLOW.
  const upgraded = computeVerdict({
    ...healthy,
    site: certified("9".repeat(64), [SITE_GOVERNOR.id]),
    gitRecord: { commit: "f".repeat(40), bundleHash: "9".repeat(64), updatedAt: 1n },
    lastSeenModuleHash: "c".repeat(64),
  });
  check("change detection does not raise RED to YELLOW", upgraded.verdict, RED);
  check("change detection is reported", upgraded.warnings.length > 0, true);

  const benignChange = computeVerdict({ ...healthy, lastSeenModuleHash: "1".repeat(64) });
  check("a benign change clamps GREEN to YELLOW", benignChange.verdict, YELLOW);

  check("an election with no pin -> RED", computeVerdict({ ...healthy, pin: null }).verdict, RED);

  // The trust anchors and the code that applies them must agree: config.js
  // pins ic-git's two canisters and their governors, and so does the
  // vendored core. A re-sync that brings a successor governor, or moves a
  // canister, must bring a new pin here too.
  check("config.js pins ic-git's governor as ic-git's core does",
    config.governor, Verifier.DEFAULTS.governor);
  check("config.js pins the git canister's governor as ic-git's core does",
    config.siteGovernor, Verifier.DEFAULTS.gitGovernor);
  check("config.js names ic-git as ic-git's core does",
    config.icGitCanisterId, Verifier.DEFAULTS.canister);
  check("config.js serves from the git canister ic-git's core pins",
    config.siteCanisterId, Verifier.DEFAULTS.git);
  check("config.js pins the registry ic-git's core pins, on the same chain",
    config.registries[Verifier.DEFAULTS.chainId]?.address, Verifier.DEFAULTS.registry);
});

// --- config.js ------------------------------------------------------------

// Run fn with the browser globals pageURL reads set to a page at `href` whose
// document.baseURI is `baseURI` (undefined: a document without one).
function withPage(href, baseURI, fn) {
  const saved = { document: Object.getOwnPropertyDescriptor(globalThis, "document"), location: Object.getOwnPropertyDescriptor(globalThis, "location") };
  const set = (k, v) => Object.defineProperty(globalThis, k, { value: v, configurable: true, writable: true });
  try {
    set("location", { href });
    set("document", baseURI === undefined ? {} : { baseURI });
    return fn();
  } finally {
    for (const [k, d] of Object.entries(saved)) {
      if (d) Object.defineProperty(globalThis, k, d); else delete globalThis[k];
    }
  }
}

group("page host (config.js)", () => {
  check("served from an icp0.io gateway: mainnet", hostFor("https://34koz-jyaaa-aaaab-ahejq-cai.raw.icp0.io/site/ic-vote/"), "https://icp-api.io");
  check("a local gateway: the replica", hostFor("http://34koz.raw.localhost:4943/site/ic-vote/"), "http://127.0.0.1:4943");
  check("a lookalike host is not icp0.io's", hostFor("https://icp0.io.evil.example/"), "http://127.0.0.1:4943");
  check("no URL: the replica", hostFor(null), "http://127.0.0.1:4943");
  check("not a URL: the replica", hostFor(""), "http://127.0.0.1:4943");
  check("a name merely ending in icp0.io is not icp0.io's", hostFor("https://evilicp0.io/"), "http://127.0.0.1:4943");
  // Under ic-git's loader the page runs on the loader's origin with <base> at
  // the served URL: the base, not location, says where it came from.
  withPage("file:///Users/someone/loader.html?repo=ic-vote", "https://34koz-jyaaa-aaaab-ahejq-cai.raw.icp0.io/site/ic-vote/", () => {
    check("pageURL prefers document.baseURI to location", pageURL(), "https://34koz-jyaaa-aaaab-ahejq-cai.raw.icp0.io/site/ic-vote/");
    check("...so the loaded page talks to mainnet", hostFor(pageURL()), "https://icp-api.io");
  });
  withPage("file:///Users/someone/loader.html?repo=ic-vote", undefined, () => {
    check("without a baseURI, location", pageURL(), "file:///Users/someone/loader.html?repo=ic-vote");
  });
});

// The page's home is one of two kinds (config.js HOME): a custom domain at
// which the git canister serves the site, or a site host, `<id>.icp0.io`,
// itself at a gateway host. HOME is whichever this bundle names; every rule
// runs under both kinds, the other made up, so that moving HOME from one to
// the other changes a constant and nothing that was not tested.
const OTHER_HOME = siteHostOf(HOME) ? "https://vote.example.org" : "https://bkyz2-fmaaa-aaaaa-qaaaq-cai.icp0.io";
const HOMES = [HOME, OTHER_HOME];
const SHARED = [
  "https://34koz-jyaaa-aaaab-ahejq-cai.raw.icp0.io/site/ic-vote/",
  "https://34koz-jyaaa-aaaab-ahejq-cai.icp0.io/site/ic-vote/",
  "https://x--34koz-jyaaa-aaaab-ahejq-cai.icp0.io/site/ic-vote/",
  "https://34koz-jyaaa-aaaab-ahejq-cai.ic0.app/site/ic-vote/",
  "https://34koz-jyaaa-aaaab-ahejq-cai.icp1.io/site/ic-vote/",
  "https://34koz-jyaaa-aaaab-ahejq-cai.icp.net/site/ic-vote/",
  "https://icp0.io/",
];

for (const home of HOMES) {
  const id = siteHostOf(home);
  group(`the page's own origin, ${home}: ${id ? "a site host" : "a custom domain"}${home === HOME ? " (HOME)" : ""}`, () => {
    const u = new URL(home);
    check("an origin, exactly", u.origin, home);
    check("...over https", u.protocol, "https:");
    check("served from it: mainnet", hostFor(`${home}/`, home), "https://icp-api.io");
    check("any path there: mainnet", hostFor(`${home}/index.html?x=1#y`, home), "https://icp-api.io");
    check("the page runs there", movedTo(`${home}/`, home), null);
    check("...at any path", movedTo(`${home}/index.html?x=1#y`, home), null);
    // At the git canister's shared host every site ic-git serves shares the
    // origin: the page there says where it lives and touches nothing.
    for (const g of SHARED) check(`at the shared host, sent home: ${g}`, movedTo(g, home), `${home}/`);
    for (const stay of ["http://34koz.raw.localhost:4943/site/ic-vote/", "http://localhost:8080/", "http://127.0.0.1:4943/",
      "file:///Users/someone/loader.html", "", null]) {
      check(`this machine, or no address, runs: ${stay}`, movedTo(stay, home), null);
    }
    // Anywhere else too, gateway or not: a former home serves this page until
    // its domain is dropped, and would otherwise look for a replica on the
    // voter's own machine.
    for (const other of ["https://former.example.org/", "https://evilicp0.io/", "https://icp0.io.evil.example/", "https://localhost.evil.example/"]) {
      check(`neither home nor this machine, sent home: ${other}`, movedTo(other, home), `${home}/`);
    }
    // Matched by origin: a name that merely starts or ends like home's is
    // someone else's, and the page there is sent home as from any other.
    const host = u.host;
    const near = [`https://${host}.evil.example/`, `https://x.${host}/`, `https://evil${host}/`, `http://${host}/`, `https://${host}:8443/`];
    for (const other of near) {
      check(`not home: ${other}`, [movedTo(other, home), servingHost(other, home)], [`${home}/`, null]);
    }
    check("...and not mainnet's, off the gateway", hostFor(near[0], home), "http://127.0.0.1:4943");
    if (id) {
      // A site host is served under every gateway name, raw or not, with or
      // without a prefix: each an origin other than home, so sent there.
      for (const other of [`https://${id}.raw.icp0.io/`, `https://${id}.ic0.app/`, `https://${id}.icp1.io/`, `https://${id}.icp.net/`, `https://x--${id}.icp0.io/`]) {
        check(`another name of the site host, sent home: ${other}`, movedTo(other, home), `${home}/`);
      }
      check("siteHostOf names the canister", id, u.hostname.slice(0, -".icp0.io".length));
    } else {
      check("siteHostOf: a domain is not a site host", id, null);
    }
    check("the canister to hold to being a site host", [servingHost(`${home}/`, home), servingHost(`${home}/index.html?x=1`, home)], [id, id]);
    // Under the loader the base decides: ic-git's loader fetches the page at
    // the git canister's /site/ URL, a gateway host, so what it runs is the
    // notice.
    withPage("file:///Users/someone/loader.html?repo=ic-vote", "https://34koz-jyaaa-aaaab-ahejq-cai.raw.icp0.io/site/ic-vote/", () => {
      check("under the loader, a page based at /site/ic-vote/ is sent home", movedTo(pageURL(), home), `${home}/`);
    });
    withPage("file:///Users/someone/loader.html?repo=ic-vote", `${home}/`, () => {
      check("under the loader, a page based at home runs", movedTo(pageURL(), home), null);
      check("...against mainnet", hostFor(pageURL(), home), "https://icp-api.io");
    });
  });
}

group("what is a site host's origin (config.js siteHostOf)", () => {
  const id = "bkyz2-fmaaa-aaaaa-qaaaq-cai";
  check("https://<id>.icp0.io", siteHostOf(`https://${id}.icp0.io`), id);
  check("HOME by default", siteHostOf(), siteHostOf(HOME));
  for (const not of [`https://${id}.icp0.io/`, `https://${id}.icp0.io/site/`, `http://${id}.icp0.io`, `https://${id}.icp0.io:8443`,
    `https://${id}.raw.icp0.io`, `https://x--${id}.icp0.io`, `https://x.${id}.icp0.io`, `https://${id}.ic0.app`, `https://${id}.icp1.io`,
    `https://${id}.icp0.io.evil.example`, "https://www.icp0.io", "https://icp0.io", "https://bkyz2-fmaaa.icp0.io", "https://vote.jesse.glass",
    `https://${id.toUpperCase()}.ICP0.IO`, "", null]) {
    check(`not one: ${not}`, siteHostOf(not), null);
  }
});

group("which canister served the page (config.js servingHost)", () => {
  const id = "bkyz2-fmaaa-aaaaa-qaaaq-cai";
  check("HOME is the site host ic-git made for ic-vote", siteHostOf(HOME), "jbylq-daaaa-aaaab-ahhla-cai");
  check("at HOME: its canister", servingHost(`${HOME}/`), siteHostOf(HOME));
  check("at a local gateway: the one it names", servingHost(`http://${id}.localhost:4951/?host=x`), id);
  check("...raw too", servingHost(`http://${id}.raw.localhost:4951/`), id);
  check("the git canister itself is not its own site host", servingHost(`http://${config.siteCanisterId}.localhost:4943/site/ic-vote/`), null);
  for (const none of ["http://localhost:8080/", "http://127.0.0.1:4943/", `http://${id}.localhost.evil.example/`, `https://${id}.icp0.io/`, "file:///x.html", "", null]) {
    check(`no canister named: ${none}`, servingHost(none), null);
  }
  withPage("file:///Users/someone/loader.html?repo=ic-vote", `${HOME}/`, () => {
    check("under a verifier's <base>, the served URL decides", servingHost(), siteHostOf(HOME));
  });
});

await group("reading a site host (provenance.js siteHostState)", async () => {
  // What is asked, and what a refusal comes back as; a real host's answer is
  // read by tools/site-host-local.sh, against a replica.
  const id = siteHostOf(HOME);
  const asked = [];
  const r = await siteHostState("https://icp-api.io", id, {
    git: config.siteCanisterId,
    fetch: async (u) => { asked.push(String(u)); return new Response("no", { status: 503 }); },
  });
  check("the canister the page came from is the one asked", asked.every((u) => u.includes(id)) && asked.length > 0, true);
  check("no certificate: not a site host, and no controllers to judge", [r.siteHost, r.controllers], [false, null]);
  // The copy asks for the module's record (H0, core 1.5.0): one from before
  // it took any module the git canister controlled for a site host.
  check("the vendored core is one that holds a site host to its recorded module", /it runs the site host module the registry records/.test(readFileSync(new URL("../site/lib/ic-git-core.js", import.meta.url), "utf8")), true);
  let refused = null;
  try { await siteHostState("https://icp-api.io", id, {}); } catch (e) { refused = e.message; }
  check("no git canister named is refused, not defaulted", refused, "no git canister to read the site host against");
});

await group("the vendored core knows where an answer's bytes end (core 1.8.0)", async () => {
  // A floor under the copy, as the H0 check above is: a core before 1.8.0
  // read an answer cut short, or one with bytes after it, as something.
  const id = config.pollCanisterId || "umobs-yiaaa-aaaab-agyrq-cai";
  const whole = cbor.encode({ certificate: new Uint8Array([0xa0]) });
  const answer = (bytes) => async () => new Response(bytes, { status: 200 });
  const c1 = async (bytes) => {
    const r = await canisterState("https://icp-api.io", id, { fetch: answer(bytes) });
    return [r.certified, r.checks.find((c) => c.id === "C1")?.detail ?? ""];
  };
  const [okAfter, after] = await c1(concat(whole, new Uint8Array([0])));
  check("bytes after the answer: not certified", okAfter, false);
  check("...and refused for that", /1 bytes follow the value/.test(after), true);
  // The codecs here that the core also holds, held to the core's through
  // the one thing it shows of them: the read_state request it writes, read
  // back with this tree's CBOR and compared with this tree's principal.
  let sent = null;
  await canisterState("https://icp-api.io", id, { fetch: async (u, init) => { sent = init.body; return new Response("no", { status: 503 }); } });
  const paths = cbor.decode(sent).get("content").get("paths");
  check("the core's request reads back here, and names the canister as principal.js does",
    paths.map((p) => p.map(toHex)),
    ["module_hash", "controllers"].map((leaf) => [toHex(utf8("canister")), toHex(principalToBytes(id)), toHex(utf8(leaf))]));
  const [okShort, short] = await c1(whole.subarray(0, whole.length - 1));
  check("an answer cut short: not certified", okShort, false);
  check("...and refused for that", /truncated/.test(short), true);
});

await group("reading a registry record (provenance.js registryRecord)", async () => {
  // An endpoint that answers eth_chainId with `chain` and eth_call with
  // `ret`, in place of the global fetch for one read.
  const asked = [];
  const read = async (rpcUrl, ret, chain, chainId = 11155111) => {
    const real = globalThis.fetch;
    globalThis.fetch = async (_u, init) => {
      const { method } = JSON.parse(init.body);
      asked.push(method);
      return new Response(JSON.stringify({ jsonrpc: "2.0", id: 1, result: method === "eth_chainId" ? chain : ret }), { status: 200 });
    };
    try { return await registryRecord(rpcUrl, "0x" + "1".repeat(40), "ic-vote#site", chainId); } catch (e) { return e.message; } finally { globalThis.fetch = real; }
  };
  const word = (h, left) => (left ? h.padEnd(64, "0") : h.padStart(64, "0"));
  const good = "0x" + word("AB".repeat(20), true) + "CD".repeat(32) + word("5f", false);
  const sepolia = "0xaa36a7";
  const r = await read("https://rpc.one.example", good, sepolia);
  check("a record: commit, hash and time, lower-cased", [r.commit, r.bundleHash, String(r.updatedAt)], ["ab".repeat(20), "cd".repeat(32), "95"]);
  await read("https://rpc.one.example", good, sepolia);
  check("the chain is asked once per endpoint", asked.filter((m) => m === "eth_chainId").length, 1);
  check("never written: null", await read("https://rpc.one.example", "0x" + "0".repeat(192), sepolia), null);
  check("an endpoint on another chain is not read", await read("https://rpc.two.example", good, "0x1"), "the RPC endpoint is on chain 1, not 11155111");
  check("a chain id that is not hex is no chain's", await read("https://rpc.three.example", good, "11155111"), "the RPC endpoint is on chain NaN, not 11155111");
  const not = "registry get() did not return three ABI words";
  check("no contract (0x) is not a record", await read("https://rpc.one.example", "0x", sepolia), not);
  check("a word more is refused", await read("https://rpc.one.example", good + "0".repeat(64), sepolia), not);
  check("no 0x is refused", await read("https://rpc.one.example", good.slice(2), sepolia), not);
  check("not hex is refused", await read("https://rpc.one.example", "0x" + "zz".repeat(96), sepolia), not);
  check("a bytes20 that overflows its word is refused",
    await read("https://rpc.one.example", "0x" + "ab".repeat(21).padEnd(64, "0") + "cd".repeat(32) + word("5f", false), sepolia),
    "registry get() returned a commit that overflows bytes20");
  check("a uint64 that overflows its word is refused",
    await read("https://rpc.one.example", "0x" + word("ab".repeat(20), true) + "cd".repeat(32) + word("1" + "0".repeat(16), false), sepolia),
    "registry get() returned a time that overflows uint64");
});

group("the page does not call unauthenticated answers checked", () => {
  // The receipt and the board come from answers whose certificates nothing
  // verifies (docs/V0_STATUS.md, "Stubbed"). Until something does, the text
  // beside each must say so; these fail when the wording is dropped, and
  // are to be replaced by the check itself when the page makes it.
  const page = readFileSync(new URL("../site/index.html", import.meta.url), "utf8").replace(/\s+/g, " ");
  const app = readFileSync(new URL("../site/app.js", import.meta.url), "utf8");
  const receipt = page.slice(page.indexOf('id="receipt"'), page.indexOf('id="board-block"'));
  check("the receipt says the IC's signature on it is not checked",
    /does <strong>not<\/strong> check the IC's signature on that answer/.test(receipt), true);
  const board = page.slice(page.indexOf('id="board-block"'));
  check("the board says the log is not checked against a certificate",
    /does not check it against the IC's certificate/.test(board), true);
  check("the Merkle root is labelled as compared with nothing",
    app.includes('"Merkle root from witness (not checked against a certificate)"'), true);
});

group("development overrides only on a local page (config.js)", () => {
  for (const u of ["http://localhost:8080/", "http://34koz.raw.localhost:4943/site/ic-vote/", "http://127.0.0.1:4943/", "http://127.0.0.2:8080/", "http://[::1]:4943/"]) {
    check(`local: ${u}`, isLocal(u), true);
  }
  for (const u of ["https://34koz-jyaaa-aaaab-ahejq-cai.raw.icp0.io/site/ic-vote/", "https://localhost.evil.example/", "https://127.0.0.1.evil.example/", "file:///Users/someone/loader.html", "", null]) {
    check(`not local: ${u}`, isLocal(u), false);
  }
  const q = "?canister=aaaaa-aa&host=https://evil.example";
  const deployed = configFromURL("https://34koz-jyaaa-aaaab-ahejq-cai.raw.icp0.io/site/ic-vote/" + q);
  check("a deployed page ignores ?canister=", deployed.pollCanisterId, config.pollCanisterId);
  check("a deployed page ignores ?host=", deployed.host, config.host);
  const local = configFromURL("http://34koz.raw.localhost:4943/site/ic-vote/" + q);
  check("a local page takes ?canister=", local.pollCanisterId, "aaaaa-aa");
  check("a local page takes ?host=", local.host, "https://evil.example");
  // Under a verifier's <base> the served URL decides, and is where the
  // parameters are read, even when the verifier itself was opened from
  // localhost.
  withPage("http://localhost:8080/loader.html" + q, "https://34koz-jyaaa-aaaab-ahejq-cai.raw.icp0.io/site/ic-vote/", () => {
    check("under the loader, a deployed page ignores the loader's ?canister=", configFromURL().pollCanisterId, config.pollCanisterId);
  });
  withPage("http://localhost:8080/loader.html", "http://34koz.raw.localhost:4943/site/ic-vote/" + q, () => {
    check("under the loader, a local page takes the served URL's ?canister=", configFromURL().pollCanisterId, "aaaaa-aa");
    check("...and its ?host=", configFromURL().host, "https://evil.example");
  });
  withPage("http://localhost:8080/loader.html" + q, "http://34koz.raw.localhost:4943/site/ic-vote/", () => {
    check("under the loader, the loader's own ?canister= is not read", configFromURL().pollCanisterId, config.pollCanisterId);
  });
  // Nothing but canister and host moves: with neither given, a local page's
  // config is exactly the file's, whatever else the link carries.
  check("the trust anchors are never overridable",
    configFromURL("http://localhost/?K=0&verifiers=0xabc&trusted=x&rpc=x"), config);
  check("no URL: the file's config", configFromURL(null), config);
});

// --- the module graph -----------------------------------------------------
//
// app.js is the one file here with no unit tests: it is all DOM wiring, and a
// DOM shim faithful enough to test it would be a bigger thing to trust than
// the file itself. What CAN be checked without a browser is that it parses and
// that every symbol it imports actually exists -- which is where a rename or a
// typo would otherwise sit undetected until a voter loaded the page.

await group("site module graph", async () => {
  const siteDir = new URL("../site/", import.meta.url);
  const files = [];
  for (const entry of readdirSync(siteDir, { recursive: true })) {
    if (String(entry).endsWith(".js")) files.push(String(entry));
  }
  check("every site .js file is discoverable", files.length > 0, true);

  for (const file of files.sort()) {
    const path = fileURLToPath(new URL(file, siteDir));
    let syntaxError = null;
    try {
      execFileSync(process.execPath, ["--check", path], { stdio: "pipe" });
    } catch (e) {
      syntaxError = String(e.stderr ?? e.message).split("\n")[1] ?? "syntax error";
    }
    check(`${file} parses`, syntaxError, null);
  }

  // Resolve every named import against the module it names.
  let unresolved = [];
  for (const file of files.sort()) {
    const source = readFileSync(fileURLToPath(new URL(file, siteDir)), "utf8");
    const importRe = /import\s+(?:\*\s+as\s+\w+|\{([^}]*)\})\s+from\s+["']([^"']+)["']/g;
    for (const [, names, spec] of source.matchAll(importRe)) {
      if (!spec.startsWith(".")) continue;
      const target = new URL(spec, new URL(file, siteDir));
      const mod = await import(target.href);
      for (const raw of (names ?? "").split(",").map((s) => s.trim()).filter(Boolean)) {
        const name = raw.split(/\s+as\s+/)[0].trim();
        if (!(name in mod)) unresolved.push(`${file} imports '${name}' from ${spec}, which does not export it`);
      }
    }
  }
  check("every named import resolves", unresolved, []);
});

await group("staged site (tools/stage-site.mjs)", async () => {
  // Staging links the module graph into one app.js, because the integrity
  // hash index.html carries for a script does not reach the modules that
  // script imports. Stage into a scratch directory and check what came out:
  // one script, pinned by the hash of its bytes, that evaluates, and in
  // which every source module's exports survived the link unchanged; and
  // the stylesheet inlined into the page instead of served beside it.
  const siteDir = new URL("../site/", import.meta.url);
  const sources = readdirSync(siteDir, { recursive: true }).map(String).filter((f) => f.endsWith(".js")).sort();
  const out = mkdtempSync(join(tmpdir(), "ic-vote-stage-"));
  try {
    let stderr = "";
    try {
      execFileSync(process.execPath, [
        fileURLToPath(new URL("./stage-site.mjs", import.meta.url)),
        "--src", fileURLToPath(siteDir), "--out", out, "--poll-canister", "aaaaa-aa",
      ], { stdio: "pipe" });
    } catch (e) {
      stderr = String(e.stderr ?? e.message);
    }
    check("stage-site.mjs succeeds", stderr, "");
    if (stderr) return;

    const staged = readdirSync(out, { recursive: true }).map(String).sort();
    check("the staged tree carries exactly one script", staged.filter((f) => /\.m?js$/.test(f)), ["app.js"]);

    const html = readFileSync(join(out, "index.html"), "utf8");
    const tags = [...html.matchAll(/<(?:script|link)\b[^>]*\s(?:src|href)="[^"]*"[^>]*>/g)].map((m) => m[0]);
    check("index.html loads one file and pins it",
      tags.map((t) => /\sintegrity="sha384-[A-Za-z0-9+/]+={0,2}"/.test(t)), [true]);
    // The stylesheet is inlined rather than pinned as a file, so that a
    // verifier can pin it by the hash of the inline text.
    const styles = [...html.matchAll(/<style\b[^>]*>([\s\S]*?)<\/style\s*>/gi)];
    check("index.html carries exactly one inline <style>", [html.match(/<style\b/gi)?.length, styles.length], [1, 1]);
    const css = readFileSync(new URL("style.css", siteDir), "utf8");
    check("the inline <style> holds style.css", styles[0]?.[1], `\n${css}`);
    check("style.css is not in the staged tree", staged.includes("style.css"), false);
    // noble's license asks for its notice in every copy, the served one too.
    check("the third-party notice is served with the page", staged.includes("THIRD-PARTY-NOTICES.txt"), true);
    const linked = readFileSync(join(out, "app.js"));
    check("the pin on app.js is the sha384 of the linked file",
      /src="\.\/app\.js" integrity="sha384-([^"]+)"/.exec(html)?.[1],
      createHash("sha384").update(linked).digest("base64"));

    // The page's Content-Security-Policy, which its site host serves from
    // _headers: one rule for every path, the one script by the hash the
    // page pins it with and the one style by the hash of its text, and the
    // hosts config.js names. No 'self' for scripts: a script added to the
    // page in transit is often served from the page's own origin.
    const stage = (dir, ...more) => {
      try {
        execFileSync(process.execPath, [
          fileURLToPath(new URL("./stage-site.mjs", import.meta.url)),
          "--src", fileURLToPath(siteDir), "--out", dir, "--poll-canister", "aaaaa-aa", ...more,
        ], { stdio: "pipe" });
        return "";
      } catch (e) {
        return String(e.stderr ?? e.message);
      }
    };
    const policyOf = (dir) => {
      const lines = readFileSync(join(dir, "_headers"), "utf8").split("\n").filter((l) => l && !l.startsWith("#"));
      return { rule: lines[0], rest: lines.length - 2, policy: /^  Content-Security-Policy: (.*)$/.exec(lines[1] ?? "")?.[1] ?? "" };
    };
    const directives = (policy) => Object.fromEntries(policy.split("; ").map((d) => [d.split(" ")[0], d.split(" ").slice(1)]));
    const served = policyOf(out);
    check("_headers is one rule, for every path, with the one header", [served.rule, served.rest, served.policy !== ""], ["/*", 0, true]);
    check("the policy is what a site host accepts: printable ASCII, within its length",
      /^[\x20-\x7e]{1,4096}$/.test(served.policy), true);
    const d = directives(served.policy);
    const rpcs = Object.values(config.registries).map((r) => new URL(r.rpc).origin);
    check("the policy's directives", Object.keys(d),
      ["default-src", "script-src", "style-src", "connect-src", "base-uri", "form-action", "frame-ancestors"]);
    check("everything not named is refused", [d["default-src"], d["base-uri"], d["form-action"], d["frame-ancestors"]],
      [["'none'"], ["'none'"], ["'none'"], ["'none'"]]);
    check("the one script, by the hash index.html pins it with, and no other source",
      d["script-src"], [`'sha384-${createHash("sha384").update(linked).digest("base64")}'`]);
    check("the one inline style, by the hash of its text",
      d["style-src"], [`'sha256-${createHash("sha256").update(styles[0]?.[1] ?? "").digest("base64")}'`]);
    check("the page talks to itself, the IC's API and the registry's RPC, and nowhere else",
      d["connect-src"], ["'self'", hostFor(HOME), ...rpcs]);
    check("no source in the policy is a wildcard or unsafe-*", /\*|unsafe/.test(served.policy), false);
    const local = mkdtempSync(join(tmpdir(), "ic-vote-stage-local-"));
    try {
      check("--local-api stages", stage(local, "--local-api", "http://127.0.0.1:4951"), "");
      check("  ...and adds that replica to the hosts, and changes nothing else",
        policyOf(local).policy, served.policy.replace("; base-uri", " http://127.0.0.1:4951; base-uri"));
      for (const origin of ["https://example.com", "http://127.0.0.1:4951/x", "http://127.0.0.1:4951 https://example.com", "*"]) {
        check(`--local-api ${origin} is refused: not an origin on this machine`,
          /--local-api is an origin on this machine/.test(stage(local, "--local-api", origin)), true);
      }
    } finally {
      rmSync(local, { recursive: true, force: true });
    }

    // Evaluate the linked file with the browser surface stubbed out, and
    // capture its module registry. `absorb` accepts any property, call or
    // assignment; it is not a thenable, so awaiting it does not hang.
    const absorb = new Proxy(function () {}, {
      get: (_t, k) => (k === "then" ? undefined : k === Symbol.toPrimitive ? () => "" : absorb),
      set: () => true,
      apply: () => absorb,
      construct: () => absorb,
    });
    const stubs = { document: absorb, window: absorb, localStorage: absorb, fetch: () => Promise.reject(new Error("offline test")) };
    const saved = {};
    for (const [k, v] of Object.entries(stubs)) {
      saved[k] = Object.getOwnPropertyDescriptor(globalThis, k);
      Object.defineProperty(globalThis, k, { value: v, configurable: true, writable: true });
    }
    // boot() runs at the end of app.js and fails against the stubs, which is
    // fine; only its rejections must not take the test process down.
    const swallow = () => {};
    process.on("unhandledRejection", swallow);
    const registry = new Map();
    globalThis.__icVoteLinked = registry;
    let evalError = null;
    try {
      const script = linked.toString().split("const __modules = new Map();");
      check("the linked file declares its module registry once", script.length, 2);
      runInThisContext(script.join("const __modules = globalThis.__icVoteLinked;"), { filename: "linked-app.js" });
      await new Promise((r) => setTimeout(r, 50));
    } catch (e) {
      evalError = e.message;
    } finally {
      process.off("unhandledRejection", swallow);
      delete globalThis.__icVoteLinked;
      for (const [k, d] of Object.entries(saved)) {
        if (d) Object.defineProperty(globalThis, k, d); else delete globalThis[k];
      }
    }
    check("the linked app.js evaluates", evalError, null);
    check("every source module was linked, and nothing else", [...registry.keys()].sort(), sources);
    for (const key of sources) {
      if (!registry.has(key)) continue;
      // app.js is the entry: importing the source would run boot() here.
      const want = key === "app.js" ? [] : Object.keys(await import(new URL(key, siteDir).href)).sort();
      check(`${key} exports the same names linked as it does as a module`, Object.keys(registry.get(key)).sort(), want);
    }

    // Boot the linked page as a browser at `baseURI` would, with a DOM that
    // records what is shown, and a localStorage and fetch that record every
    // touch (and refuse it, as a sandboxed page's storage does). Anywhere but
    // home the page must show where it lives and touch neither. At home it
    // must go on to storage, which shows the recorders see what they should. `home` is HOME, or the other kind of home (see
    // OTHER_HOME), put in the linked file's one HOME line in its place.
    const homeLine = `const HOME = ${JSON.stringify(HOME)};`;
    check("the linked file states HOME on one line", linked.toString().split(homeLine).length, 2);
    const bootAt = async (baseURI, home = HOME) => {
      const touched = [];
      const nodes = new Map();
      const node = (tag) => {
        const n = {
          tag, kids: [], classes: new Set(),
          classList: { add: (c) => n.classes.add(c), remove: (c) => n.classes.delete(c), contains: (c) => n.classes.has(c) },
          append: (...k) => n.kids.push(...k),
          replaceChildren: (...k) => { n.kids = k; },
          addEventListener: () => {},
        };
        return n;
      };
      const page = {
        baseURI,
        createElement: node,
        getElementById: (id) => {
          if (!nodes.has(id)) {
            const n = node("section");
            // As index.html has them: every panel but the verdict starts hidden.
            if (id !== "verdict-panel") n.classes.add("hidden");
            nodes.set(id, n);
          }
          return nodes.get(id);
        },
      };
      const refuse = new Proxy({}, { get: (_t, k) => { touched.push(`localStorage.${String(k)}`); throw new Error("storage is not available"); } });
      const browser = {
        document: page, window: absorb, localStorage: refuse,
        fetch: (u) => { touched.push(`fetch ${u}`); return Promise.reject(new Error("offline test")); },
      };
      const kept = {};
      for (const [k, v] of Object.entries(browser)) {
        kept[k] = Object.getOwnPropertyDescriptor(globalThis, k);
        Object.defineProperty(globalThis, k, { value: v, configurable: true, writable: true });
      }
      process.on("unhandledRejection", swallow);
      globalThis.__icVoteLinked = new Map();
      try {
        // In a block: the evaluation above declared the file's top-level
        // names in this context already.
        const body = linked.toString().split("const __modules = new Map();").join("const __modules = globalThis.__icVoteLinked;")
          .split(homeLine).join(`const HOME = ${JSON.stringify(home)};`);
        runInThisContext(`{\n${body}\n}`, { filename: "linked-app.js" });
        await new Promise((r) => setTimeout(r, 50));
      } finally {
        process.off("unhandledRejection", swallow);
        delete globalThis.__icVoteLinked;
        for (const [k, d] of Object.entries(kept)) {
          if (d) Object.defineProperty(globalThis, k, d); else delete globalThis[k];
        }
      }
      return { nodes, touched };
    };
    for (const home of HOMES) {
      const id = siteHostOf(home);
      const away = ["https://34koz-jyaaa-aaaab-ahejq-cai.raw.icp0.io/site/ic-vote/", "https://former.example.org/", ...(id ? [`https://${id}.raw.icp0.io/`] : [])];
      for (const at of away) {
        const moved = await bootAt(at, home);
        check(`home ${home}, at ${at}: the page touches no storage and fetches nothing`, moved.touched, []);
        check("...shows where it lives", moved.nodes.get("moved")?.classes.has("hidden"), false);
        check("...linking home", moved.nodes.get("moved-detail")?.kids.find((k) => k?.tag === "a")?.href, `${home}/`);
        check("...and no verdict", moved.nodes.get("verdict-panel")?.classes.has("hidden"), true);
      }
      const there = await bootAt(`${home}/`, home);
      check(`at home ${home} the page goes on to its stored key`, there.touched.includes("localStorage.getItem"), true);
      check("...and shows no notice", there.nodes.get("moved")?.classes.has("hidden") ?? true, true);
    }
  } finally {
    rmSync(out, { recursive: true, force: true });
  }
});

// --- live replica ---------------------------------------------------------

const liveIdx = process.argv.indexOf("--live");
if (liveIdx >= 0) {
  const canisterId = process.argv[liveIdx + 1];
  const hostIdx = process.argv.indexOf("--host");
  const host = hostIdx >= 0 ? process.argv[hostIdx + 1] : "http://127.0.0.1:4943";
  await live(canisterId, host);
} else {
  console.log("\n(skipping live-replica tests; pass --live <poll-canister-id> to run them)");
}

async function live(canisterId, host) {
  console.log(`\nlive replica ${host} canister ${canisterId}`);

  // This file documents itself as runnable standalone (`--live <id>`), but the
  // administrative calls below need ADMIN_IDENTITY to exist -- and it is
  // tools/demo-election.sh, not this file, that creates it. Standalone runs
  // therefore used to die inside the agent test with a raw execFileSync stack
  // trace that reads like a decoder bug. Create it here if it is missing, so
  // the file's own documented usage works.
  try {
    execFileSync("dfx", ["identity", "get-principal", "--identity", ADMIN_IDENTITY], {
      stdio: "ignore",
    });
  } catch {
    console.log(`  (creating missing throwaway identity '${ADMIN_IDENTITY}')`);
    execFileSync("dfx", ["identity", "new", "--storage-mode", "plaintext", ADMIN_IDENTITY], {
      stdio: "ignore",
    });
  }

  const agent = new Agent({ host, canisterId });

  const elections = await allElections((from, limit) =>
    agent.query("list_elections_page", [["nat64", from], ["nat32", limit]]));
  check("list_elections_page returns at least one election", elections.length > 0, true);
  const whole = await agent.query("list_elections");
  check("...the ones list_elections returns", elections.map((e) => String(e.id)), whole.map((e) => String(e.id)));
  const one = await agent.query("list_elections_page", [["nat64", 0n], ["nat32", 1]]);
  check("a page of one names the next, or none", [one.elections.length, one.next === null], [1, elections.length === 1]);

  const id = elections[0].id;
  const manifest = unwrap(await agent.query("get_manifest", [["nat64", id]]));
  const head = unwrap(await agent.query("certified_head", [["nat64", id]]));
  const roll = unwrap(await agent.query("get_roll", [["nat64", id], ["nat64", 0n], ["nat64", 10000n]]));
  const log = unwrap(await agent.query("get_log", [["nat64", id], ["nat64", 0n], ["nat64", 1000n]]));
  const tally = unwrap(await agent.query("get_tally", [["nat64", id]]));

  // The decoder is only trustworthy if the values it produces are the ones
  // the canister meant; recomputing the hashes from them is that check.
  // A field the canister returns but candid.js has no name for decodes to
  // `_<hash>_`. That is by design -- better a visibly broken field than a
  // silently dropped one -- but it must never survive into a release: adding
  // `poll_module_sha256` to the Pin without registering its name here made
  // every manifest hash in the browser wrong while the CLI verifier, which
  // reads dfx's JSON, still agreed with the canister.
  const unnamed = [];
  const scan = (value, path) => {
    if (Array.isArray(value)) return value.forEach((v, i) => scan(v, `${path}[${i}]`));
    if (value && typeof value === "object" && !(value instanceof Uint8Array)) {
      for (const [k, v] of Object.entries(value)) {
        if (/^_\d+_$/.test(k)) unnamed.push(`${path}.${k}`);
        scan(v, `${path}.${k}`);
      }
    }
  };
  const stages = unwrap(await agent.query("get_approvals", [["nat64", id]]));
  scan(manifest, "manifest");
  scan(head, "certified_head");
  scan(elections, "list_elections_page");
  scan(one, "list_elections_page (a page)");
  scan(stages, "get_approvals");
  check("every decoded field has a registered name", unnamed, []);

  const board = await eh.recomputeBoard({
    manifest: { ...manifest, id: manifest.id },
    roll,
    log: log.map((b) => ({ ...b, seq: b.seq, choice: b.choice, at: b.at })),
    canisterId,
  });
  check("no structural problems in the board", board.problems, []);
  check("recomputed manifest hash matches", board.manifestHash, manifest.manifest_hash);
  check("recomputed log head matches", board.logHead, head.log_head);
  check("recomputed tally matches the canister's", board.counts.map(Number), tally.counts.map(Number));
  check("recomputed tally hash matches", board.tallyHash, tally.tally_hash);

  // The trustee record, decoded by the same hand-written agent and counted
  // against the RECOMPUTED tally hash and the manifest's own policy, the way
  // the CLI verifier's check H does. demo-election.sh names one trustee with
  // threshold one and has them attest the count before closing.
  const closing = stages.find((a) => "Close" in a.stage);
  check("the trustee record for the close exists", closing !== undefined, true);
  check("trustee approvals are on the recomputed tally hash", closing?.subject, board.tallyHash);
  const trusteeSet = new Set(manifest.trustees);
  check("every trustee ballot is from a manifest trustee",
    (closing?.ballots ?? []).every((b) => trusteeSet.has(b.trustee)), true);
  const attested = (closing?.ballots ?? []).filter((b) => b.approve).length;
  check("the count is attested by at least the manifest's threshold",
    attested >= manifest.threshold, true);

  // Certificate: structural verification end to end.
  const cert = parseCertificate(head.certificate);
  const leaf = eh.merkleLeaf(id, manifest.manifest_hash, head.log_head, head.ballot_count);
  const root = eh.merkleRecompute(leaf, head.witness);
  const certified = certifiedData(cert, principalToBytes(canisterId));
  check("certified_data matches the recomputed Merkle root", toHex(certified), root);
  check("hash tree reconstructs", hashTree(cert.tree).length, 32);

  // The path the page takes for module hashes and controllers -- ic-git's
  // vendored core verifying a state certificate end to end: delegation, BLS
  // signature, freshness, tree -- on bytes this replica signed. The replica's
  // own root key stands in for the pinned mainnet key here, as it does on a
  // locally served page (provenance.js, localRootKey); the pinned key must
  // refuse the same certificate, or the pin is not doing anything.
  const rootKey = await localRootKey(host);
  const st = await canisterState(host, canisterId, { rootKey });
  check("certified read of the poll canister verifies against the replica's root key", st.certified, true);
  check("certified module hash is 64 hex", /^[0-9a-f]{64}$/.test(st.moduleHash ?? ""), true);
  check("certified controllers is a list", Array.isArray(st.controllers) && st.controllers.length > 0, true);
  const pinnedKey = await canisterState(host, canisterId, {});
  check("the pinned mainnet root key refuses the local replica's certificate", pinnedKey.certified, false);
  check("the refusal is at the key, not later",
    pinnedKey.checks.find((k) => !k.ok)?.id, "C2");

  // An update call, signed by a generated Ed25519 identity. Enrolling it needs
  // an administrative call, which the JS encoder deliberately cannot make, so
  // dfx does that part -- which is also a fair reproduction of how a real
  // organization would enrol a member.
  const identity = await Ed25519Identity.generate();
  const voter = identity.principalText;
  check("self-authenticating principal has the right suffix",
    principalToBytes(voter).slice(-1)[0], 2);

  const newId = dfx(["canister", "call", "--network", "local", "--identity", ADMIN_IDENTITY,
    canisterId, "create_election",
    '(record { title = "agent test"; question = "does the hand-written agent work?"; options = vec { "yes"; "no" } })'])
    .match(/([0-9_]+) : nat64/)[1].replace(/_/g, "");
  dfx(["canister", "call", "--network", "local", "--identity", ADMIN_IDENTITY, canisterId,
    "set_roll", `(${newId}:nat64, vec { principal "${voter}" })`]);
  dfx(["canister", "call", "--network", "local", "--identity", ADMIN_IDENTITY, canisterId,
    "pin_release", `(${newId}:nat64, record {
      repo = "ic-vote"; commit = "${"0".repeat(40)}"; bundle_sha256 = "${"0".repeat(64)}";
      site_canister = "34koz-jyaaa-aaaab-ahejq-cai"; module_sha256 = "${"0".repeat(64)}";
      poll_module_sha256 = "${"0".repeat(64)}";
      registry_chain_id = 11155111:nat64;
      registry_address = "0xa1362DAda583c56a395D305a8C7A458E0B62A209" })`]);
  dfx(["canister", "call", "--network", "local", "--identity", ADMIN_IDENTITY, canisterId,
    "open_election", `(${newId}:nat64)`]);

  // The cast path the page uses: the roll credential signs the ballot over
  // the RECOMPUTED manifest hash, and a fresh single-use transport identity
  // signs only the envelope (THREAT_MODEL.md 2.7).
  const m2 = unwrap(await agent.query("get_manifest", [["nat64", BigInt(newId)]]));
  const mh2 = eh.manifestHash(m2);
  check("recomputed manifest hash of the fresh election", mh2, m2.manifest_hash);
  const expiry = BigInt(Date.now()) * 1_000_000n + 5n * 60n * 1_000_000_000n;
  const sig = await identity.signMessage(eh.ballotSigMessage(canisterId, mh2, 1, expiry));
  const transport = await Ed25519Identity.generate();
  const submitting = new Agent({ host, canisterId, identity: transport });
  const { value } = await submitting.call("cast", [
    ["nat64", BigInt(newId)], ["nat32", 1], ["blob", identity.der], ["blob", sig], ["nat64", expiry],
  ]);
  const receipt = unwrap(value);
  check("the receipt names the credential's principal, not the transport's", receipt.voter, voter);
  check("the transport principal is a different principal",
    transport.principalText !== voter, true);
  check("the receipt's choice is the one we sent", receipt.choice, 1);

  const after = unwrap(await agent.query("certified_head", [["nat64", BigInt(newId)]]));
  check("the receipt hash is the new log head",
    receipt.entry_hash,
    eh.logAppend(eh.logGenesis(mh2), 0n, identity.der, 1, receipt.at, expiry, sig));
  check("and the canister agrees", after.log_head, receipt.entry_hash);

  // The published log must carry the credential, and the board must verify
  // its signature end to end.
  const freshLog = unwrap(await agent.query("get_log", [["nat64", BigInt(newId)], ["nat64", 0n], ["nat64", 1000n]]));
  const freshRoll = unwrap(await agent.query("get_roll", [["nat64", BigInt(newId)], ["nat64", 0n], ["nat64", 10000n]]));
  const freshBoard = await eh.recomputeBoard({
    manifest: m2, roll: freshRoll, log: freshLog, canisterId,
  });
  check("the fresh board verifies, signature included", freshBoard.problems, []);

  // Casting twice must be refused by the canister, not by the UI -- even from
  // a brand-new transport identity, because the credential is what counts.
  const sig2 = await identity.signMessage(eh.ballotSigMessage(canisterId, mh2, 0, expiry));
  const transport2 = await Ed25519Identity.generate();
  let rejected = false;
  try {
    const second = await new Agent({ host, canisterId, identity: transport2 }).call("cast", [
      ["nat64", BigInt(newId)], ["nat32", 0], ["blob", identity.der], ["blob", sig2], ["nat64", expiry],
    ]);
    rejected = "Err" in second.value && "AlreadyVoted" in second.value.Err;
  } catch {
    rejected = true;
  }
  check("a second ballot from the same credential is refused", rejected, true);

  // An expired signature must be refused: this is the replay bound that
  // replaced the ingress envelope's expiry (THREAT_MODEL.md 2.7). The
  // freshness check runs before eligibility, so an un-enrolled key suffices.
  const voter2 = await Ed25519Identity.generate();
  const staleExpiry = BigInt(Date.now()) * 1_000_000n - 1_000_000_000n;
  const staleSig = await voter2.signMessage(eh.ballotSigMessage(canisterId, mh2, 0, staleExpiry));
  let expired = false;
  try {
    const res = await new Agent({ host, canisterId, identity: await Ed25519Identity.generate() }).call("cast", [
      ["nat64", BigInt(newId)], ["nat32", 0], ["blob", voter2.der], ["blob", staleSig], ["nat64", staleExpiry],
    ]);
    expired = "Err" in res.value && "SignatureExpired" in res.value.Err;
  } catch {
    expired = true;
  }
  check("an expired ballot signature is refused", expired, true);
}

function unwrap(result) {
  if (result && typeof result === "object" && "Ok" in result) return result.Ok;
  throw new Error(`canister returned an error: ${JSON.stringify(result, bigintSafe)}`);
}

const bigintSafe = (_k, v) => (typeof v === "bigint" ? String(v) : v);

function dfx(args) {
  return execFileSync("dfx", args, { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });
}

console.log(`\n${passed} passed, ${failed} failed`);
process.exit(failed === 0 ? 0 : 1);
