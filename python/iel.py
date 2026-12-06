"""Inferential Erotetic Logic: question evocation and erotetic implication.

This module decides the two central semantic relations of propositional IEL and
returns, for each, a structured *certificate* recording why the verdict holds or
fails.  The verdicts are exact: each relation is reduced to finitely many
entailment checks against the classical decision engine in :mod:`erotetic.sat`,
and those reductions are provably equivalent to the textbook definitions (see
``README.md`` and the proofs cited there).

Definitions (Wiśniewski).  Let ``X`` be a set of declarative formulas, and let
``Q``, ``Q1`` be questions with direct-answer sets ``dQ``, ``dQ1``.

Question evocation ``E(X, Q)``:

  (E1)  X ⊨mc dQ                      -- X guarantees some direct answer is true
  (E2)  for every A ∈ dQ:  X ⊭ A      -- but X settles no particular answer

Erotetic implication ``Im(Q, X, Q1)``:

  (I1)  for every A ∈ dQ:   X ∪ {A} ⊨mc dQ1
        -- every answer to Q (with X) guarantees Q1 is sound  [transmits soundness]
  (I2)  for every B ∈ dQ1:  there is a non-empty proper subset Y ⊊ dQ
                            with X ∪ {B} ⊨mc Y
        -- every answer to Q1 (with X) narrows Q's answer space  [open-minded /
           cognitively useful]

*Regular* erotetic implication strengthens (I2) so that each B singles out one
answer:  for every B ∈ dQ1 there is an A ∈ dQ with X ∪ {B} ⊨ A.  Regular EI is
transitive, which is why proof-theoretic treatments (Millson 2019) target it.

*Strong* erotetic implication adds to full EI the requirement that ``X`` does not
already settle any proper part of ``Q`` (Wiśniewski; Millson 2019, future work):

  (I3)  X mc-entails no non-empty proper subset of dQ.

Wiśniewski states this as "X ⊭ Y for any Y associated with a direct answer to Q1";
since X ⊨mc Y implies X ∪ {B} ⊨mc Y for every B, that is equivalent to (I3), and
to Millson's "add all non-empty proper subsets of dQ to a defeater set".  By the
characterisation below (with Z = X) it reduces to: X ⊭mc (dQ \\ {A}) for all A.
Intuitively, strong EI insists that all of Q's narrowing is owed to answering Q1,
not to information X already carries.  The regular and strong strengthenings are
orthogonal and may be combined.

The general (I2) quantifies existentially over the exponentially many subsets of
``dQ``.  We avoid that blow-up with the following equivalence, which we prove and
use directly (``Z`` abbreviates ``X ∪ {B}``):

    there is a non-empty proper Y ⊊ dQ with Z ⊨mc Y
        iff   there is an A ∈ dQ with Z ⊨mc (dQ \\ {A}).

(⇐) take Y = dQ\\{A}: it is proper and, since |dQ| ≥ 2, non-empty.
(⇒) pick any A ∈ dQ \\ Y (non-empty because Y is proper); then Y ⊆ dQ\\{A}, and
    multiple-conclusion entailment is monotone in its conclusion set, so
    Z ⊨mc dQ\\{A}.

So (I2) for a given B needs only |dQ| entailment checks.  A concrete minimal
witness subset Y is then recovered by greedy deletion.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, Iterable, List, Optional, Tuple, Union

from .formula import Formula
from .parser import parse
from .question import Question
from .sat import Entailment, entails, mc_entails


def _context(declaratives: Iterable[Union[Formula, str]]) -> Tuple[Formula, ...]:
    return tuple(parse(d) if isinstance(d, str) else d for d in declaratives)


# ==========================================================================
# Question evocation
# ==========================================================================
@dataclass(frozen=True)
class EvocationResult:
    """Certificate for a question-evocation check ``E(X, Q)``."""

    holds: bool
    context: Tuple[Formula, ...]
    question: Question
    soundness: Entailment                 # (E1)  X ⊨mc dQ
    answer_checks: Dict[Formula, Entailment]  # per A: result of "X ⊨ A?"

    @property
    def defeaters(self) -> List[Formula]:
        """Direct answers ``A`` that ``X`` already entails (these defeat E2)."""
        return [a for a, e in self.answer_checks.items() if e.holds]

    def __bool__(self) -> bool:
        return self.holds

    def explain(self) -> str:
        lines = []
        verdict = "evokes" if self.holds else "does NOT evoke"
        lines.append(f"X = {_fmt_context(self.context)}")
        lines.append(f"Q = {self.question.body()}")
        lines.append(f"Verdict: X {verdict} Q.")
        # (E1)
        if self.soundness.holds:
            lines.append("  [E1] ✓ X ⊨mc dQ — X guarantees some direct answer holds.")
        else:
            cm = _fmt_model(self.soundness.countermodel)
            lines.append(
                "  [E1] ✗ X ⊭mc dQ — X does not guarantee any answer; "
                f"countermodel {cm} satisfies X but no direct answer."
            )
        # (E2)
        defeaters = self.defeaters
        if not defeaters:
            lines.append("  [E2] ✓ X entails no single direct answer — Q is left open.")
        else:
            for a in defeaters:
                lines.append(
                    f"  [E2] ✗ X ⊨ {a} — that answer is already settled "
                    "(an answer to Q would add nothing)."
                )
        return "\n".join(lines)


def evokes(
    context: Iterable[Union[Formula, str]],
    question: Question,
) -> EvocationResult:
    """Decide whether the declaratives ``context`` evoke ``question``."""
    X = _context(context)
    soundness = mc_entails(X, question.answers)
    answer_checks = {a: entails(X, a) for a in question.answers}
    holds = soundness.holds and not any(e.holds for e in answer_checks.values())
    return EvocationResult(holds, X, question, soundness, answer_checks)


# ==========================================================================
# Erotetic implication
# ==========================================================================
@dataclass(frozen=True)
class BackwardWitness:
    """Why a direct answer ``B`` to the implied question narrows ``Q`` (or not)."""

    answer: Formula
    holds: bool
    # For full EI: a minimal non-empty proper Y ⊊ dQ with X ∪ {B} ⊨mc Y.
    # For regular EI: the singleton {A} with X ∪ {B} ⊨ A.
    narrows_to: Optional[Tuple[Formula, ...]] = None
    reason: str = ""


@dataclass(frozen=True)
class StrongCondition:
    """The extra defeater clause of *strong* erotetic implication.

    Strong EI requires, on top of full EI, that ``X`` does not already
    mc-entail any non-empty proper subset of ``dQ`` — i.e. that ``X`` does not
    settle part of ``Q`` on its own, so all of ``Q``'s narrowing is owed to the
    answers of ``Q1``.  By the ``dQ\\{A}`` characterisation this is decided by
    the ``|dQ|`` checks ``X ⊨mc dQ\\{A}``; any that holds is a defeater.
    """

    holds: bool
    # A ∈ dQ -> result of "X ⊨mc dQ\{A}?"; .holds == True means a defeater.
    omitted_checks: Dict[Formula, Entailment]
    # Minimal proper subsets of dQ that X already mc-entails (the defeaters).
    defeaters: Tuple[Tuple[Formula, ...], ...]


@dataclass(frozen=True)
class ImplicationResult:
    """Certificate for an erotetic-implication check ``Im(Q, X, Q1)``."""

    holds: bool
    regular: bool
    context: Tuple[Formula, ...]
    asking: Question        # Q  (the implying question)
    implied: Question       # Q1 (the implied / auxiliary question)
    forward: Dict[Formula, Entailment]       # per A ∈ dQ:  X ∪ {A} ⊨mc dQ1
    backward: Dict[Formula, BackwardWitness]  # per B ∈ dQ1
    strong: bool = False                       # whether the strong clause was checked
    strong_check: Optional[StrongCondition] = None

    def __bool__(self) -> bool:
        return self.holds

    def explain(self) -> str:
        lines = []
        kind = "erotetic implication"
        if self.regular:
            kind = "regular " + kind
        if self.strong:
            kind = "strong " + kind
        verdict = "holds" if self.holds else "FAILS"
        lines.append(f"X  = {_fmt_context(self.context)}")
        lines.append(f"Q  = {self.asking.body()}")
        lines.append(f"Q1 = {self.implied.body()}")
        lines.append(f"Verdict: {kind} Im(Q, X, Q1) {verdict}.")
        lines.append("  [I1] forward — each answer to Q (with X) makes Q1 sound:")
        for a, e in self.forward.items():
            if e.holds:
                lines.append(f"        ✓ X ∪ {{{a}}} ⊨mc dQ1")
            else:
                cm = _fmt_model(e.countermodel)
                lines.append(
                    f"        ✗ X ∪ {{{a}}} ⊭mc dQ1 — countermodel {cm} "
                    "leaves every answer to Q1 false."
                )
        lines.append("  [I2] backward — each answer to Q1 (with X) narrows Q:")
        for b, w in self.backward.items():
            if w.holds:
                tgt = ", ".join(str(f) for f in (w.narrows_to or ()))
                lines.append(f"        ✓ {b}: {w.reason} (→ {{{tgt}}})")
            else:
                lines.append(f"        ✗ {b}: {w.reason}")
        if self.strong and self.strong_check is not None:
            lines.append(
                "  [I3] strong — X settles no proper part of Q on its own:"
            )
            if self.strong_check.holds:
                lines.append(
                    "        ✓ X mc-entails no non-empty proper subset of dQ "
                    "(all narrowing is owed to Q1)."
                )
            else:
                for subset in self.strong_check.defeaters:
                    body = ", ".join(str(f) for f in subset)
                    lines.append(
                        f"        ✗ X ⊨mc {{{body}}} — X already narrows Q to that "
                        "proper subset, so the implication is not strong."
                    )
        return "\n".join(lines)


def _minimal_mc_subset(
    premises: Tuple[Formula, ...], answers: Tuple[Formula, ...]
) -> Tuple[Formula, ...]:
    """An inclusion-minimal non-empty ``Y ⊆ answers`` with ``premises ⊨mc Y``.

    Precondition: ``premises ⊨mc answers`` (otherwise no subset is entailed and
    the full set is returned).  Found by greedy deletion; this yields a proper
    subset whenever any proper subset is entailed (see the module docstring).
    """
    current: List[Formula] = list(answers)
    for a in answers:
        if len(current) > 1 and a in current:
            candidate = [f for f in current if f != a]
            if mc_entails(premises, candidate).holds:
                current = candidate
    return tuple(current)


def _backward_witness(
    X: Tuple[Formula, ...],
    answer_b: Formula,
    asking: Question,
    regular: bool,
) -> BackwardWitness:
    Z = X + (answer_b,)
    dQ = asking.answers

    if regular:
        # Strengthened (I2): X ∪ {B} single-conclusion entails some A ∈ dQ.
        for a in dQ:
            if entails(Z, a).holds:
                return BackwardWitness(
                    answer_b, True, (a,), f"X ∪ {{{answer_b}}} ⊨ {a}"
                )
        return BackwardWitness(
            answer_b, False, None,
            f"X ∪ {{{answer_b}}} entails no single direct answer to Q",
        )

    # General (I2) via the dQ\{A} characterisation proved in the module docstring.
    if not mc_entails(Z, dQ).holds:
        return BackwardWitness(
            answer_b, False, None,
            f"X ∪ {{{answer_b}}} does not even guarantee a direct answer to Q",
        )
    witness = _minimal_mc_subset(Z, dQ)
    if len(witness) < len(dQ):
        return BackwardWitness(
            answer_b, True, witness,
            f"X ∪ {{{answer_b}}} ⊨mc a proper subset of dQ",
        )
    return BackwardWitness(
        answer_b, False, None,
        f"X ∪ {{{answer_b}}} keeps every direct answer to Q open (no narrowing)",
    )


def _strong_condition(X: Tuple[Formula, ...], asking: Question) -> StrongCondition:
    """Decide the strong-EI clause: X mc-entails no non-empty proper subset of dQ.

    Equivalent (``|dQ| ≥ 2``) to ``X ⊭mc dQ\\{A}`` for every ``A ∈ dQ``.
    """
    dQ = asking.answers
    omitted_checks: Dict[Formula, Entailment] = {}
    defeaters: List[Tuple[Formula, ...]] = []
    seen = set()
    for a in dQ:
        rest = tuple(f for f in dQ if f != a)
        check = mc_entails(X, rest)
        omitted_checks[a] = check
        if check.holds:  # X already mc-entails this proper subset -> defeater
            minimal = _minimal_mc_subset(X, rest)
            if minimal not in seen:
                seen.add(minimal)
                defeaters.append(minimal)
    return StrongCondition(not defeaters, omitted_checks, tuple(defeaters))


def erotetically_implies(
    asking: Question,
    context: Iterable[Union[Formula, str]],
    implied: Question,
    *,
    regular: bool = False,
    strong: bool = False,
) -> ImplicationResult:
    """Decide whether ``asking`` erotetically implies ``implied`` given ``context``.

    ``regular=True`` decides the stronger, transitive *regular* relation (the
    backward clause singles out one answer of ``Q``).  ``strong=True`` adds the
    *strong* clause: ``X`` must not already settle any proper part of ``Q``.  The
    two flags are independent and may be combined.
    """
    X = _context(context)
    forward = {a: mc_entails(X + (a,), implied.answers) for a in asking.answers}
    backward = {
        b: _backward_witness(X, b, asking, regular) for b in implied.answers
    }
    strong_check = _strong_condition(X, asking) if strong else None
    holds = (
        all(e.holds for e in forward.values())
        and all(w.holds for w in backward.values())
        and (strong_check is None or strong_check.holds)
    )
    return ImplicationResult(
        holds, regular, X, asking, implied, forward, backward, strong, strong_check
    )


def purely_implies(
    asking: Question,
    implied: Question,
    *,
    regular: bool = False,
    strong: bool = False,
) -> ImplicationResult:
    """Pure erotetic implication: ``Im(Q, Q1) := Im(Q, ∅, Q1)``."""
    return erotetically_implies(asking, (), implied, regular=regular, strong=strong)


def strongly_implies(
    asking: Question,
    context: Iterable[Union[Formula, str]],
    implied: Question,
    *,
    regular: bool = False,
) -> ImplicationResult:
    """Convenience for ``erotetically_implies(..., strong=True)``."""
    return erotetically_implies(asking, context, implied, regular=regular, strong=True)


def _fmt_model(model: Optional[Dict[str, bool]]) -> str:
    if not model:
        return "{}"
    return "{" + ", ".join(f"{k}={'T' if v else 'F'}" for k, v in sorted(model.items())) + "}"


def _fmt_context(context: Tuple[Formula, ...]) -> str:
    if not context:
        return "∅"
    return "{" + ", ".join(str(c) for c in context) + "}"
