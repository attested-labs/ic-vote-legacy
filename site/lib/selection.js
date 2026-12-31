// Which election is on screen, and the one ballot form it may enable.
//
// The page shows one election at a time and checks its own provenance per
// election, against the release that election pins. Loading and checking
// both take seconds, and the voter can pick another election at any point
// in them. Everything that must not survive such a pick lives here, behind
// one token, so that it cannot: picking an election drops the loaded data,
// the verdict and the acknowledgement of the one before it in the same
// step, and nothing but the completed check of the election picked last
// can put a verdict back. A ballot form is enabled by a ticket, which
// exists only then, and names the election and the option list it was drawn
// from; a cast is admitted only on a ticket that still matches what is on
// screen. app.js draws from this and keeps no copy of its own.
//
// No DOM and no network here: tools/test-site-lib.mjs runs it as it is.

import { ballotText } from "./election-hash.js";

const CHANGED =
  "The election on screen changed before this ballot was sent. Nothing was " +
  "cast. Choose again on the ballot shown now.";

/// `me` is the voter's principal, as text: what the roll and the log name.
export function newSelection(me) {
  let seq = 0;
  let picked = null;
  let current = null; // { view, manifest, roll, log, head, approvals, board? }
  let verdict = null;
  let acknowledged = false;
  let casting = false;

  const holds = (token) => token === seq && seq !== 0;

  // The ballot as it may be drawn now: the pick it is of, which notice
  // stands above it, the options (none until the check has ended), and the
  // ticket when a ballot may be cast.
  const ballot = () => {
    if (!current) return { token: seq, gate: "loading", options: null, ticket: null };
    if (!verdict) return { token: seq, gate: "checking", options: null, ticket: null };
    const { view, manifest, board, log } = current;
    if (!view || !manifest) return { token: seq, gate: "unopened", options: null, ticket: null };

    const shown = ballotText(view, manifest);
    const open = "Open" in view.phase;
    const gate = !open
      ? "phase"
      : verdict.ballot === "blocked"
        ? "blocked"
        : verdict.ballot === "requires-acknowledgement" && !acknowledged
          ? "acknowledge"
          : "none";
    const voted = log.some((b) => b.voter === me);
    const allowed =
      verdict.ballot === "allowed" ||
      (verdict.ballot === "requires-acknowledgement" && acknowledged);
    // The board is where the manifest hash this client computed is; an
    // open election has one (app.js, loadElection).
    const votable = open && !voted && allowed && Boolean(board?.manifestHash);
    const options = Object.freeze([...shown.options]);
    const ticket = votable
      ? Object.freeze({ token: seq, electionId: shown.id, manifestHash: board.manifestHash, options })
      : null;
    return { token: seq, gate, phase: Object.keys(view.phase)[0], options, ticket };
  };

  const sameTicket = (a, b) =>
    a.token === b.token &&
    String(a.electionId) === String(b.electionId) &&
    a.manifestHash === b.manifestHash &&
    a.options.length === b.options.length &&
    a.options.every((o, i) => o === b.options[i]);

  return {
    /// Pick election `id`. Returns the token every later step of this pick
    /// must present, or null while a ballot is on its way: the receipt, or
    /// the refusal, belongs on the ballot it was cast from.
    select(id) {
      if (casting) return null;
      picked = id;
      current = null;
      verdict = null;
      acknowledged = false;
      seq += 1;
      return seq;
    },

    /// Is `token` the pick on screen?
    holds,

    /// The picked election's data has arrived. False, and nothing kept,
    /// when another has been picked since.
    loaded(token, data) {
      if (!holds(token) || current) return false;
      current = data;
      return true;
    },

    /// The check of the picked election has ended. False, and nothing
    /// kept, when another has been picked since or its data never came.
    checked(token, result) {
      if (!holds(token) || !current || verdict) return false;
      verdict = result;
      return true;
    },

    /// The voter ticks, or unticks, the box a YELLOW verdict asks for.
    acknowledge(token, yes) {
      if (!holds(token) || verdict?.ballot !== "requires-acknowledgement") return false;
      acknowledged = yes === true;
      return true;
    },

    get id() { return picked; },
    get current() { return current; },
    get verdict() { return verdict; },
    get casting() { return casting; },

    ballot,

    /// Admit one cast on `ticket`, the one the submitted form was drawn
    /// with, for option number `choice`. Returns what to sign and send;
    /// the caller reads the election from nowhere else. Throws, with a
    /// message for the voter, when the form is not the one on screen.
    begin(ticket, choice) {
      if (casting) throw new Error("A ballot is already on its way. Wait for it.");
      if (!ticket || !holds(ticket.token)) throw new Error(CHANGED);
      const now = ballot().ticket;
      if (!now || !sameTicket(now, ticket)) throw new Error(CHANGED);
      if (!Number.isInteger(choice) || choice < 0 || choice >= now.options.length) {
        throw new Error("Pick one of the options shown.");
      }
      casting = true;
      return Object.freeze({
        token: now.token,
        electionId: now.electionId,
        manifestHash: now.manifestHash,
        choice,
        option: now.options[choice],
        options: now.options,
      });
    },

    /// The cast has ended, either way.
    end() {
      casting = false;
    },
  };
}
