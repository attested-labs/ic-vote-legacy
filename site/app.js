// The voter-facing app.
//
// Order of operations is the security property, not a UI preference: the
// provenance verdict is computed and rendered BEFORE the ballot exists in the
// DOM, and the ballot's enabled state is derived from that verdict rather than
// set alongside it. A layout where the ballot is present and later disabled
// has a window in which it is present and enabled.
//
// The same holds between elections. Which one is on screen, its verdict and
// the form that verdict enables are kept by lib/selection.js, behind one
// token: picking an election empties the verdict panel and the ballot at
// once, only the check of the election picked last draws them again, and a
// cast is admitted only on the ticket its form was drawn with. Nothing here
// reads "the current election" after an await and takes it for the one it
// started with.

import { configFromURL, isLocal, movedTo, pageURL, servingHost } from "./config.js";
import { Agent, Ed25519Identity } from "./lib/agent.js";
import { toHex, fromHex } from "./lib/sha256.js";
import * as prov from "./lib/provenance.js";
import * as eh from "./lib/election-hash.js";
import { allElections, computeVerdict, firstView, GREEN, YELLOW, RED } from "./lib/verifier.js";
import { newSelection } from "./lib/selection.js";

const $ = (id) => document.getElementById(id);
const el = (tag, props = {}, children = []) => {
  const node = Object.assign(document.createElement(tag), props);
  for (const c of [].concat(children)) node.append(c);
  return node;
};

const LAST_MODULE_HASH_KEY = "ic-vote.last-module-hash";
const IDENTITY_KEY = "ic-vote.identity.pkcs8";

const state = {
  config: null,
  agent: null,
  identity: null,
  identityWarning: null,
  elections: [],
  // The election on screen, its verdict and its ballot (lib/selection.js).
  sel: null,
  // The election list's buttons, held still while a ballot is on its way.
  listButtons: [],
};

// --- boot -----------------------------------------------------------------

async function boot() {
  // First, before anything reads or writes the browser's storage: anywhere
  // but HOME and this machine that storage is shared with every site ic-git
  // serves (or, sandboxed, throws), or is not the storage at HOME, so the
  // page there keeps no key and checks nothing. It says where it lives
  // instead (config.js, HOME).
  const home = movedTo(pageURL());
  if (home) {
    showMoved(home);
    return;
  }

  state.config = configFromURL();
  if (!state.config.pollCanisterId) {
    $("setup").classList.remove("hidden");
    $("setup-detail").textContent =
      "No poll canister configured. Set pollCanisterId in config.js, or append " +
      "?canister=<id>&host=<replica> to a page served locally (the parameters " +
      "are ignored anywhere else).";
    renderVerdict({ verdict: RED, checks: [], warnings: [], ballot: "blocked" },
      "No canister configured, so there is nothing to verify.");
    return;
  }

  state.agent = new Agent({ host: state.config.host, canisterId: state.config.pollCanisterId });
  state.identity = await loadOrCreateIdentity();
  state.sel = newSelection(state.identity.principalText);

  try {
    state.elections = await allElections((from, limit) =>
      state.agent.query("list_elections_page", [["nat64", from], ["nat32", limit]]));
  } catch (e) {
    renderVerdict({ verdict: RED, checks: [], warnings: [], ballot: "blocked" },
      `Could not reach the poll canister: ${e.message}`);
    return;
  }
  renderElectionList();

  const first = firstView(state.elections);
  if (first.select !== undefined) await selectElection(first.select);
  else renderVerdict(first.verdict, first.summary);
}

// A link, not a redirect: the voter sees where they are being sent, and a
// page that navigates on its own is one more thing to explain.
function showMoved(home) {
  $("verdict-panel").classList.add("hidden");
  $("moved").classList.remove("hidden");
  $("moved-detail").replaceChildren(
    "The ballot page is at ",
    el("a", { href: home, textContent: home }),
    ". It keeps your voting key at that address and no other, so here it " +
      "keeps none and checks nothing. Open the link, and bookmark it."
  );
}

// --- identity -------------------------------------------------------------

async function loadOrCreateIdentity() {
  const stored = localStorage.getItem(IDENTITY_KEY);
  if (stored) {
    try {
      return await Ed25519Identity.fromPkcs8(fromHex(stored));
    } catch (e) {
      // The stored key is the voter's enrolment credential, possibly the only
      // copy. An earlier version deleted it here and minted a fresh identity,
      // which turned ANY load failure -- including a browser that cannot
      // export Ed25519 JWKs today but could tomorrow -- into permanent, silent
      // disenfranchisement. So: leave storage untouched, run this session on
      // a throwaway in-memory identity, and say so next to the principal.
      state.identityWarning =
        `The stored voting credential could not be loaded on this browser (${e.message}). ` +
        `It has NOT been deleted. This session is using a temporary identity that is ` +
        `not on any roll; try another browser before re-enrolling.`;
      return await Ed25519Identity.generate();
    }
  }
  const identity = await Ed25519Identity.generate();
  localStorage.setItem(IDENTITY_KEY, toHex(await identity.exportPkcs8()));
  return identity;
}

// --- election loading -----------------------------------------------------

async function selectElection(id) {
  // Everything below awaits, and the voter can click another election while
  // any of it is in flight. The pick is made, and the screen emptied of the
  // election before it, in this one step before the first await; from here
  // each result is offered to the selection under this pick's token, and one
  // that arrives after a later pick is refused there and draws nothing.
  const token = state.sel.select(id);
  // A ballot is on its way: its receipt, or its refusal, belongs on the
  // ballot it was cast from (the list's buttons are disabled meanwhile).
  if (token === null) return;
  renderSelecting();
  try {
    const current = await loadElection(id);
    if (!state.sel.loaded(token, current)) return;
    renderElection(current);
    renderBoard(current);
    renderBallot();

    const verdict = await verifyProvenance(current);
    if (!state.sel.checked(token, verdict)) return;
    renderVerdict(verdict);
    renderBallot();
  } catch (e) {
    if (!state.sel.holds(token)) return;
    // No verdict was reached, so the selection holds none and enables no
    // ballot; say why instead of leaving the page at CHECKING.
    renderVerdict({ verdict: RED, checks: [], warnings: [], ballot: "blocked" },
      `This election could not be loaded: ${e.message}. Nothing has been verified.`);
    showGate("There is no ballot, because this election could not be loaded.");
  }
}

async function loadElection(id) {
  const anon = new Agent({ host: state.config.host, canisterId: state.config.pollCanisterId });
  const view = unwrap(await anon.query("get_election", [["nat64", id]]));
  const head = unwrap(await anon.query("certified_head", [["nat64", id]]));
  const roll = await pageAll(anon, "get_roll", id, 10000n);
  const log = await pageAll(anon, "get_log", id, 1000n);
  // The trustee record: who has attested the manifest and the count.
  const approvals = unwrap(await anon.query("get_approvals", [["nat64", id]]));
  let manifest = null;
  try {
    manifest = unwrap(await anon.query("get_manifest", [["nat64", id]]));
  } catch {
    // A draft without a roll and a pin has no manifest yet, even a
    // provisional one.
  }

  const current = { view, manifest, roll, log, head, approvals };
  // Recompute the board before verifying provenance: the two are independent,
  // and a voter should see a recomputed tally even on a page that fails its
  // own provenance check. Failing provenance means "do not trust this page to
  // take your vote", not "hide the public record".
  //
  // Only once the election has actually opened, though. `get_manifest` now
  // answers in Draft too, with the hash `open_election` WOULD freeze -- that
  // is what trustees approve -- but nothing is committed yet: the canister's
  // log head is still zero while a board recomputed from a draft manifest
  // chains from its genesis, and the certified leaf still carries zeros. A
  // board built on that shows a "recomputed head" and a Merkle root that
  // disagree with every published value, with no problem to explain why.
  if (manifest && view.manifest_hash) {
    current.board = await eh.recomputeBoard({
      manifest,
      roll,
      log,
      canisterId: state.config.pollCanisterId,
    });
  }
  return current;
}

async function pageAll(agent, method, id, pageSize) {
  const out = [];
  for (let offset = 0n; ; offset += pageSize) {
    const page = unwrap(
      await agent.query(method, [["nat64", id], ["nat64", offset], ["nat64", pageSize]])
    );
    out.push(...page);
    if (BigInt(page.length) < pageSize) return out;
  }
}

function unwrap(result) {
  if (result && typeof result === "object" && "Ok" in result) return result.Ok;
  const err = result?.Err ?? result;
  throw new Error(describeError(err));
}

function describeError(err) {
  if (!err || typeof err !== "object") return String(err);
  const [key, value] = Object.entries(err)[0] ?? ["Unknown", null];
  switch (key) {
    case "NotEligible":
      return "You are not on this election's roll.";
    case "AlreadyVoted":
      return "This identity has already cast a ballot in this election.";
    case "WrongPhase":
      return `The election is ${value.actual}, not ${value.expected}.`;
    case "AnonymousCaller":
      return "An anonymous identity cannot perform this action.";
    case "InvalidSignature":
      return "The ballot's signature did not verify. If this page's provenance is GREEN, report it: it means the election this page verified is not the one the canister is running.";
    case "SignatureExpired":
      return "This ballot's signature expired before it reached the canister. Nothing was cast; try again.";
    case "InvalidChoice":
      return "That option does not exist on this ballot.";
    case "InvalidInput":
      return value;
    default:
      return key;
  }
}

// --- provenance -----------------------------------------------------------

/// The verdict on this page for the election `current`, whose pin it is
/// checked against. Returned, not drawn: whether it is still the election
/// on screen is the selection's to say (selectElection).
async function verifyProvenance(current) {
  const pin = current.manifest?.pin ?? null;
  const cfg = state.config;

  // The registry: the site record, the build ic-git installed in the poll
  // canister, and the builds ic-git's two canisters run. ic-git namespaces its records;
  // the bare repo name would be the deploy-artifact record, whose hash is of
  // contract bytecode and would never match a page. The contract read is the
  // one config.js pins for the pin's chain, never the pin's own address; the
  // verdict checks that the two agree.
  const registry = pin ? cfg.registries[Number(pin.registry_chain_id)] : null;
  const record = (key) =>
    attempt(async () => {
      if (!registry) throw new Error(`no registry configured for chain ${pin.registry_chain_id}`);
      return prov.registryRecord(registry.rpc, registry.address, key, Number(pin.registry_chain_id));
    });

  // The canisters, on the IC's word: the one serving this page (ic-git's git
  // canister), the one that counts the ballots, ic-git itself, which controls
  // the second, and the governor of each of ic-git's two. All of them,
  // because the first two have different controllers and different powers,
  // and the rest are what make those controllers mean anything. On a local replica
  // the certificates are signed by the replica's own key, which is read from
  // it; that proves nothing about the replica, as config.js says of every
  // local override, but it runs the same verification path end to end. Off
  // this machine the key is the one ic-git's core pins.
  const reads = {};
  if (isLocal(pageURL())) {
    const key = await attempt(() => prov.localRootKey(cfg.host));
    if (typeof key === "string") reads.rootKey = key;
  }
  const canister = (id) => attempt(() => prov.canisterState(cfg.host, id, reads));
  // The site host this page came from, held to being one: null only where
  // the git canister itself served it.
  const host = servingHost(pageURL());

  const [served, registryRecord, appRecord, canisterRecord, gitRecord, hostRecord, site, icGit, poll, governor, siteGovernor, siteHost] = await Promise.all([
    attempt(() => prov.servedBundle(new URL("./index.html", pageURL()).href)),
    pin ? record(`${pin.repo}#site`) : null,
    pin ? record(`${pin.repo}#app`) : null,
    pin ? record("ic-git#canister") : null,
    pin ? record("ic-git#git") : null,
    pin && host ? record("ic-git#site-host") : null,
    pin ? canister(cfg.siteCanisterId) : null,
    pin ? canister(cfg.icGitCanisterId) : null,
    pin ? canister(cfg.pollCanisterId) : null,
    pin ? canister(cfg.governor.id) : null,
    pin ? canister(cfg.siteGovernor.id) : null,
    pin && host ? attempt(() => prov.siteHostState(cfg.host, host, { ...reads, git: cfg.siteCanisterId, registry: registry && { ...registry, chainId: Number(pin.registry_chain_id) } })) : null,
  ]);

  const verdict = computeVerdict({
    pin,
    served,
    registryRecord,
    appRecord,
    canisterRecord,
    gitRecord,
    hostRecord,
    site,
    icGit,
    poll,
    governor,
    siteGovernor,
    siteHost,
    anchors: {
      icGit: cfg.icGitCanisterId,
      site: cfg.siteCanisterId,
      host,
      registries: cfg.registries,
      governor: cfg.governor,
      siteGovernor: cfg.siteGovernor,
    },
    lastSeenModuleHash: localStorage.getItem(LAST_MODULE_HASH_KEY),
  });

  // Cache AFTER computing, so this load's own read cannot suppress the change
  // warning it should have raised. Only a certified hash is worth remembering.
  if (site?.certified && site.moduleHash) localStorage.setItem(LAST_MODULE_HASH_KEY, site.moduleHash);

  return verdict;
}

/// Runs a reader and turns a throw into `{ error }` rather than letting it
/// abort the verdict. A check that could not run must reach the verdict as
/// UNKNOWN; an exception that skips the whole computation would leave the
/// page with no verdict at all, which reads as "fine" to a voter.
async function attempt(fn) {
  try {
    return await fn();
  } catch (e) {
    return { error: e.message };
  }
}

// --- rendering ------------------------------------------------------------

/// An election was picked, this instant: nothing of the one before it stays
/// on screen to be read, or pressed, as the new one's. The verdict panel is
/// back to CHECKING, the ballot is gone, and so are the facts and the board,
/// until the new election's own arrive.
function renderSelecting() {
  const badge = $("verdict-badge");
  badge.className = "badge pending";
  badge.textContent = "CHECKING";
  $("verdict-summary").textContent = "Checking this page against the release this election pins...";
  $("verdict-checks").replaceChildren();
  $("verdict-warnings").replaceChildren();

  $("election").classList.remove("hidden");
  $("election-title").textContent = "Loading the election...";
  $("election-question").textContent = "";
  $("election-facts").replaceChildren();
  $("identity-status").textContent = "";
  clearBoard("");
  renderBallot();
}

function showGate(text) {
  $("ballot-gate").replaceChildren(el("div", { className: "blocked", textContent: text }));
}

function clearBoard(text) {
  $("board").replaceChildren(...(text ? [el("div", { className: "caveat", textContent: text })] : []));
  const button = $("export");
  button.disabled = true;
  button.onclick = null;
}

function setListDisabled(disabled) {
  for (const b of state.listButtons) b.disabled = disabled;
}

function renderVerdict(verdict, overrideSummary) {
  const badge = $("verdict-badge");
  badge.className = `badge ${verdict.verdict}`;
  badge.textContent = verdict.verdict;

  $("verdict-summary").textContent =
    overrideSummary ??
    {
      [GREEN]: "This page is the reviewed page. Everything checked, checked out.",
      [YELLOW]: "Some checks could not be completed. Read them before voting.",
      [RED]: "This page failed a provenance check. Do not vote on it.",
    }[verdict.verdict];

  const list = $("verdict-checks");
  list.replaceChildren(
    ...verdict.checks.map((c) =>
      el("li", {}, [
        // ASCII markers rather than check/cross glyphs: the whole bundle is
        // ASCII by policy (tools/check.sh asserts it), so its sha256 cannot
        // shift on an encoding difference between what a reviewer reads and
        // what the canister serves.
        el("span", {
          className: `state ${c.state}`,
          textContent: { OK: "OK", UNKNOWN: "??", BAD: "!!" }[c.state],
        }),
        el("span", {}, [c.label, el("span", { className: "detail", textContent: c.detail ?? "" })]),
      ])
    )
  );

  $("verdict-warnings").replaceChildren(
    ...verdict.warnings.map((w) => el("div", { className: "warning", textContent: w }))
  );
}

function renderElectionList() {
  if (state.elections.length <= 1) return;
  $("elections").classList.remove("hidden");
  state.listButtons = state.elections.map((e) =>
    el("button", {
      type: "button",
      onclick: () => selectElection(e.id),
    }, [
      el("div", { textContent: e.title }),
      el("div", {
        className: "meta",
        textContent: `${phaseName(e.phase)} - ${e.ballot_count}/${e.roll_size} voted`,
      }),
    ])
  );
  $("election-list").replaceChildren(...state.listButtons.map((b) => el("li", {}, [b])));
}

const phaseName = (phase) => Object.keys(phase)[0];

function renderElection(current) {
  const { view, manifest, head } = current;
  $("election").classList.remove("hidden");
  // The manifest's text, which the hash covers (election-hash.js, ballotText).
  const shown = eh.ballotText(view, manifest);
  $("election-title").textContent = shown.title;
  $("election-question").textContent = shown.question;

  const facts = [
    ["Phase", phaseName(view.phase)],
    ["Eligible", String(view.roll_size)],
    ["Ballots cast", String(view.ballot_count)],
    ["Log head", head.log_head],
  ];
  if (manifest) {
    facts.push(
      ["Manifest hash", manifest.manifest_hash],
      ["Pinned release", `${manifest.pin.repo} @ ${manifest.pin.commit}`],
      ["Pinned bundle", manifest.pin.bundle_sha256],
      ["Pinned module", manifest.pin.module_sha256],
      [
        "Trustees",
        manifest.threshold === 0
          ? "none required; the administrator opens and closes alone"
          : `${manifest.threshold} of ${manifest.trustees.length} must approve the opening and the count`,
      ]
    );
  }
  $("election-facts").replaceChildren(
    ...facts.flatMap(([k, v]) => [el("dt", { textContent: k }), el("dd", { textContent: v })])
  );

  $("identity-principal").textContent = state.identity.principalText;
  const onRoll = current.roll.includes(state.identity.principalText);
  const voted = current.log.some((b) => b.voter === state.identity.principalText);
  const status = voted
    ? "You have already voted in this election."
    : onRoll
      ? "You are on this election's roll."
      : "You are not on this election's roll, so this canister will refuse your ballot.";
  $("identity-status").textContent = state.identityWarning
    ? `${state.identityWarning} ${status}`
    : status;
}

/// Draws the ballot the selection allows now, and nothing it does not: no
/// option exists in the DOM until the check of the election on screen has
/// ended, and the form is enabled only when the selection issued a ticket.
/// The ticket goes to onCast with the form it was drawn beside.
function renderBallot() {
  const form = $("ballot");
  const gate = $("ballot-gate");
  const b = state.sel.ballot();

  if (b.gate === "loading" || b.gate === "checking") {
    showGate("The ballot appears once this page has been checked against this election.");
  } else if (b.gate === "unopened") {
    showGate("This election has not opened yet.");
  } else if (b.gate === "phase") {
    showGate(`Voting is ${b.phase}.`);
  } else if (b.gate === "blocked") {
    // THREAT_MODEL.md 4: a RED verdict during an open voting window is an
    // incident, not a warning banner.
    showGate(
      "The ballot is disabled because this page failed a provenance check. " +
      "This is not a warning to click past: report it to the election administrator."
    );
  } else if (b.gate === "acknowledge") {
    // For the pick this box was drawn under, and no other.
    const box = el("input", {
      type: "checkbox",
      onchange: (e) => {
        if (state.sel.acknowledge(b.token, e.target.checked)) renderBallot();
      },
    });
    gate.replaceChildren(
      el("div", { className: "acknowledge" }, [
        el("label", {}, [
          box,
          el("span", {
            textContent:
              "Some provenance checks above could not be completed. I have read them and " +
              "accept that this page's integrity is not fully established.",
          }),
        ]),
      ])
    );
  } else {
    gate.replaceChildren();
  }

  if (!b.options) {
    form.replaceChildren();
    form.onsubmit = (event) => event.preventDefault();
    return;
  }

  const votable = b.ticket !== null;
  const fieldset = el("fieldset", { disabled: !votable });
  // The options in the manifest's order: the choice is signed as a number
  // against the manifest's hash, so the text beside each number must be the
  // manifest's (election-hash.js, ballotText).
  b.options.forEach((option, i) => {
    fieldset.append(
      el("label", {}, [
        el("input", { type: "radio", name: "choice", value: String(i) }),
        el("span", { textContent: option }),
      ])
    );
  });
  const submit = el("button", { type: "submit", textContent: "Cast ballot", disabled: !votable });
  form.replaceChildren(fieldset, submit);
  form.onsubmit = (event) => onCast(event, b.ticket);
}

async function onCast(event, ticket) {
  event.preventDefault();
  const chosen = event.target.querySelector('input[name="choice"]:checked');
  if (!chosen) return;
  const button = event.target.querySelector('button[type="submit"]');
  // The one place a cast is admitted: on the ticket this form was drawn
  // with, if it is still the form on screen. Everything signed and sent
  // below comes from `order`; the selection is not read again.
  let order;
  try {
    order = state.sel.begin(ticket, Number(chosen.value));
  } catch (e) {
    showGate(e.message);
    return;
  }
  button.disabled = true;
  button.textContent = "Casting...";
  setListDisabled(true);
  let failure = null;
  try {
    // Five minutes, matching the ingress-envelope lifetime this signature
    // replaced: a harvested ballot signature must die about as fast as the
    // captured envelope would have (THREAT_MODEL.md 2.7). The canister
    // refuses anything past its expiry or minted with a longer TTL.
    const sigExpiresAt = BigInt(Date.now()) * 1_000_000n + 5n * 60n * 1_000_000_000n;
    // The credential signature covers the manifest hash THIS CLIENT computed
    // (board.manifestHash, carried by the ticket), not the canister's copy:
    // the voter signs the election they verified, so a canister lying about
    // the manifest cannot collect a signature that endorses the lie.
    const message = eh.ballotSigMessage(
      state.config.pollCanisterId,
      order.manifestHash,
      order.choice,
      sigExpiresAt
    );
    const sig = await state.identity.signMessage(message);
    // The transport identity is generated for this one message and dropped.
    // The roll identity signs the ballot's contents; nothing about the
    // envelope may link back to it (THREAT_MODEL.md 2.7). Network and timing
    // metadata still can, and that residual is the gateway's to see -- not
    // something this page can remove.
    const transport = await Ed25519Identity.generate();
    const submitting = new Agent({
      host: state.config.host,
      canisterId: state.config.pollCanisterId,
      identity: transport,
    });
    const { value } = await submitting.call("cast", [
      ["nat64", order.electionId],
      ["nat32", order.choice],
      ["blob", state.identity.der],
      ["blob", sig],
      ["nat64", sigExpiresAt],
    ]);
    // The reply as agent.js read it out of a read_state certificate whose
    // signature nothing checked: what the gateway relayed. The text beside
    // the receipt (index.html) says so.
    const receipt = unwrap(value);
    const lines = [
      `election   ${receipt.election_id}`,
      `voter      ${receipt.voter}`,
      `choice     ${order.options[receipt.choice]} (#${receipt.choice})`,
      `sequence   ${receipt.seq}`,
      `entry hash ${receipt.entry_hash}`,
    ];
    if (String(receipt.election_id) !== String(order.electionId) || Number(receipt.choice) !== order.choice) {
      lines.unshift(
        `This receipt is not for the ballot this page sent (election ${order.electionId}, ` +
        `option #${order.choice}). Report it to the election administrator.`
      );
    }
    $("receipt").classList.remove("hidden");
    $("receipt-body").textContent = lines.join("\n");
  } catch (e) {
    failure = e.message;
  } finally {
    state.sel.end();
    setListDisabled(false);
  }
  if (failure === null) {
    await selectElection(order.electionId);
  } else if (state.sel.holds(order.token)) {
    // No election can have been picked while the ballot was on its way, so
    // this is the form it was cast from.
    button.textContent = "Cast ballot";
    button.disabled = false;
    showGate(failure);
  }
}

function renderBoard(current) {
  const { board, manifest, head } = current;
  if (!board) {
    clearBoard("There is no board until the election opens.");
    return;
  }
  const rows = manifest.options.map((option, i) =>
    el("tr", {}, [
      el("td", { textContent: option }),
      el("td", { className: "count", textContent: String(board.counts[i]) }),
    ])
  );
  const problems = board.problems.length
    ? [el("div", { className: "blocked", textContent: `Board does not verify: ${board.problems[0]}` })]
    : [];

  // The certified head is a separate claim from the recomputed board: the
  // board says "these ballots produce this head", the certificate says "the
  // canister's state commits to this head". Both, or neither is worth much.
  // The page has only the first: it computes the root this election's leaf
  // and witness give and shows it, and does not open head.certificate, whose
  // certified_data the root must equal and whose signature must hold
  // (check G; docs/V0_STATUS.md, "Stubbed"). The label says so.
  const leaf = eh.merkleLeaf(manifest.id, board.manifestHash, board.logHead, head.ballot_count);
  const root = eh.merkleRecompute(leaf, head.witness);

  // Trustee attestation of the count, counted from the published ballots
  // against OUR tally hash and the manifest's own trustee list -- the
  // canister's `approvals`/`reached` summary is not consulted, for the same
  // reason get_tally is not.
  const closing = (current.approvals ?? []).find((a) => "Close" in a.stage) ?? null;
  const attested = eh.trusteesAttesting(closing, manifest, board.tallyHash);
  const trusteeLine = manifest.threshold === 0
    ? "not required by the manifest"
    : `${attested} of ${manifest.threshold} required (${manifest.trustees.length} named)`;

  $("board").replaceChildren(
    ...problems,
    el("table", {}, [el("tbody", {}, rows)]),
    el("dl", { className: "facts" }, [
      el("dt", { textContent: "Recomputed head" }), el("dd", { textContent: board.logHead }),
      el("dt", { textContent: "Recomputed tally hash" }), el("dd", { textContent: board.tallyHash }),
      el("dt", { textContent: "Trustees attesting this count" }), el("dd", { textContent: trusteeLine }),
      el("dt", { textContent: "Merkle root from witness (not checked against a certificate)" }), el("dd", { textContent: root }),
    ])
  );

  // The bulletin of the election this board was drawn for, whatever is on
  // screen when the button is pressed.
  $("export").disabled = false;
  $("export").onclick = () => {
    const bulletin = {
      canister: state.config.pollCanisterId,
      election: current.view,
      manifest,
      roll: current.roll,
      log: current.log,
      certified_head: head,
      approvals: closing,
    };
    // Uint8Array fields (the IC certificate) must become hex: JSON.stringify
    // would otherwise render them as {"0":217,"1":...}, which the CLI
    // verifier's optBlob rejects -- turning every browser-exported bulletin
    // into a false RED at check G. optBlob accepts hex strings.
    const json = JSON.stringify(
      bulletin,
      (_k, v) =>
        typeof v === "bigint" ? String(v) : v instanceof Uint8Array ? toHex(v) : v,
      2
    );
    const url = URL.createObjectURL(new Blob([json], { type: "application/json" }));
    const a = el("a", { href: url, download: `ic-vote-election-${manifest.id}.json` });
    a.click();
    URL.revokeObjectURL(url);
  };
}

boot().catch((e) => {
  renderVerdict({ verdict: RED, checks: [], warnings: [], ballot: "blocked" },
    `The page failed to start: ${e.message}. Nothing has been verified.`);
});
