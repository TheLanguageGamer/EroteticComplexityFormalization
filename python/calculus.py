"""A cut-free sequent calculus for strong erotetic implication.

Millson (2019) gave a cut-free calculus ``LK?`` for erotetic evocation and
*regular* erotetic implication, and noted that *strong* erotetic implication
"would require substantial modifications" because the rule must account for all
non-empty proper subsets of the implying question's direct answers.  This module
builds such a calculus and a proof-search procedure that returns fully checkable
derivations.

Two layers
----------
**Declarative base ``G``** — a standard cut-free, multiple-conclusion classical
propositional sequent calculus (G3cp-style, with set-based sequents so the
structural rules are absorbed and every logical rule is invertible).  A sequent
``Γ ⇒ Δ`` is derivable in ``G`` iff ``⋀Γ ⊨ ⋁Δ``, i.e. iff ``Γ ⊨mc Δ``.  Because
the rules are invertible, proof search is backtrack-free and terminating, and a
failed search yields a countermodel (a refuting valuation).

**Erotetic rule ``(⇒ˢ)``** for strong EI.  Writing ``dQ = {A1,…,An}`` and
``dQ1 = {B1,…,Bm}``::

      (I1)  for each Ai ∈ dQ        G ⊢  X, Ai ⇒ B1,…,Bm
      (I2)  for each Bj ∈ dQ1       G ⊢  X, Bj ⇒ dQ\\{A}      for some A ∈ dQ
      (I3)  for each Ai ∈ dQ        G ⊬  X ⇒ dQ\\{Ai}
    ─────────────────────────────────────────────────────────────── (⇒ˢ)
                          X ; Q  ⇒ˢ  Q1

(I1) and (I2) are genuine ``G``-subderivations.  (I3) is the strong defeater
clause; each underivability ``G ⊬ X ⇒ dQ\\{Ai}`` is *certified by a countermodel*
of that sequent, so the negative condition is positively checkable (a model that
satisfies ``X`` and falsifies every member of ``dQ\\{Ai}`` proves underivability
by soundness of ``G``).  Dropping (I3) gives plain erotetic implication; using
singleton succedents ``X, Bj ⇒ A`` in (I2) gives the regular variants.

Metatheory (see ``README.md``)
------------------------------
* **Soundness & completeness.**  ``X ; Q ⇒ˢ Q1`` is derivable iff strong EI holds
  semantically.  Both directions reduce to soundness and completeness of ``G``
  for ``⊨mc`` together with the ``dQ\\{A}`` subset characterisation.
* **Cut.**  The only cut is the declarative cut of ``G``; it is admissible
  (``G`` is cut-free complete, and cut preserves validity).  There is *no*
  erotetic cut: strong EI is **not transitive** (a witness is shipped in the
  tests), so no sound transitivity rule exists — the formal counterpart of
  Millson's remark that strong EI resists the regular-EI treatment.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, FrozenSet, List, Optional, Tuple, Union

from .formula import (
    And,
    Const,
    Formula,
    Iff,
    Implies,
    Model,
    Not,
    Or,
    Var,
)
from .parser import parse
from .question import Question

# --------------------------------------------------------------------------
# Sequents
# --------------------------------------------------------------------------
@dataclass(frozen=True)
class Sequent:
    """A two-sided sequent ``Γ ⇒ Δ`` with set-based cedents."""

    antecedent: FrozenSet[Formula]
    succedent: FrozenSet[Formula]

    @staticmethod
    def of(antecedent, succedent) -> "Sequent":
        return Sequent(frozenset(antecedent), frozenset(succedent))

    def atoms(self) -> FrozenSet[str]:
        result: FrozenSet[str] = frozenset()
        for f in self.antecedent | self.succedent:
            result |= f.atoms()
        return result

    def __str__(self) -> str:
        left = ", ".join(sorted(str(f) for f in self.antecedent))
        right = ", ".join(sorted(str(f) for f in self.succedent))
        return f"{left} ⇒ {right}"


def _is_atomic(f: Formula) -> bool:
    return isinstance(f, (Var, Const))


# --------------------------------------------------------------------------
# Derivations and refutations
# --------------------------------------------------------------------------
@dataclass(frozen=True)
class Derivation:
    """A derivation tree node in ``G`` (or a ``Cut`` node)."""

    rule: str
    conclusion: Sequent
    principal: Optional[Formula]
    premises: Tuple["Derivation", ...] = ()

    def render(self, indent: int = 0) -> str:
        pad = "  " * indent
        head = f"{pad}{self.conclusion}    ({self.rule})"
        lines = [head]
        for p in self.premises:
            lines.append(p.render(indent + 1))
        return "\n".join(lines)


@dataclass(frozen=True)
class Refutation:
    """A failed proof search, carrying a refuting valuation of the goal."""

    countermodel: Model


ProofResult = Union[Derivation, Refutation]


# --------------------------------------------------------------------------
# The rules of G: given a sequent, a rule name, and the principal formula,
# compute the premise sequents.  This single function is the source of truth
# used by both the prover and the independent checker.
# --------------------------------------------------------------------------
def _without(s: FrozenSet[Formula], f: Formula) -> FrozenSet[Formula]:
    return s - {f}


def _with(s: FrozenSet[Formula], *fs: Formula) -> FrozenSet[Formula]:
    return s | set(fs)


def _rule_premises(
    seq: Sequent, rule: str, principal: Optional[Formula]
) -> Optional[List[Sequent]]:
    """Premises of ``rule`` applied to ``principal`` in ``seq`` (None if invalid)."""
    a, s = seq.antecedent, seq.succedent

    # Axioms have no premises; their side conditions are checked separately.
    if rule in ("Id", "L⊥", "R⊤"):
        return []

    # Vacuous constants.
    if rule == "L⊤" and Const(True) in a:
        return [Sequent(_without(a, Const(True)), s)]
    if rule == "R⊥" and Const(False) in s:
        return [Sequent(a, _without(s, Const(False)))]

    # Left rules (principal in the antecedent).
    if principal in a:
        if rule == "L¬" and isinstance(principal, Not):
            return [Sequent(_without(a, principal), _with(s, principal.sub))]
        if rule == "L∧" and isinstance(principal, And):
            return [Sequent(_with(_without(a, principal), principal.left, principal.right), s)]
        if rule == "L∨" and isinstance(principal, Or):
            base = _without(a, principal)
            return [Sequent(_with(base, principal.left), s),
                    Sequent(_with(base, principal.right), s)]
        if rule == "L→" and isinstance(principal, Implies):
            base = _without(a, principal)
            return [Sequent(base, _with(s, principal.left)),
                    Sequent(_with(base, principal.right), s)]
        if rule == "L↔" and isinstance(principal, Iff):
            base = _without(a, principal)
            return [Sequent(_with(base, principal.left, principal.right), s),
                    Sequent(base, _with(s, principal.left, principal.right))]

    # Right rules (principal in the succedent).
    if principal in s:
        if rule == "R¬" and isinstance(principal, Not):
            return [Sequent(_with(a, principal.sub), _without(s, principal))]
        if rule == "R∧" and isinstance(principal, And):
            base = _without(s, principal)
            return [Sequent(a, _with(base, principal.left)),
                    Sequent(a, _with(base, principal.right))]
        if rule == "R∨" and isinstance(principal, Or):
            return [Sequent(a, _with(_without(s, principal), principal.left, principal.right))]
        if rule == "R→" and isinstance(principal, Implies):
            return [Sequent(_with(a, principal.left), _with(_without(s, principal), principal.right))]
        if rule == "R↔" and isinstance(principal, Iff):
            base = _without(s, principal)
            return [Sequent(_with(a, principal.left), _with(base, principal.right)),
                    Sequent(_with(a, principal.right), _with(base, principal.left))]

    return None


def _axiom(seq: Sequent) -> Optional[str]:
    if Const(False) in seq.antecedent:
        return "L⊥"
    if Const(True) in seq.succedent:
        return "R⊤"
    if seq.antecedent & seq.succedent:
        return "Id"
    return None


_LEFT_RULE = {Not: "L¬", And: "L∧", Or: "L∨", Implies: "L→", Iff: "L↔"}
_RIGHT_RULE = {Not: "R¬", And: "R∧", Or: "R∨", Implies: "R→", Iff: "R↔"}


def _choose(seq: Sequent) -> Optional[Tuple[str, Formula]]:
    """Pick a (rule, principal) to decompose, or None if the sequent is atomic."""
    if Const(True) in seq.antecedent:
        return ("L⊤", Const(True))
    if Const(False) in seq.succedent:
        return ("R⊥", Const(False))
    # Prefer the succedent, then the antecedent; deterministic by string order.
    for f in sorted(seq.succedent, key=str):
        if not _is_atomic(f):
            return (_RIGHT_RULE[type(f)], f)
    for f in sorted(seq.antecedent, key=str):
        if not _is_atomic(f):
            return (_LEFT_RULE[type(f)], f)
    return None


def _leaf_countermodel(seq: Sequent, goal_atoms: FrozenSet[str]) -> Model:
    """For an atomic, non-axiom sequent: atoms left True, atoms right False."""
    model: Model = {}
    for f in seq.antecedent:
        if isinstance(f, Var):
            model[f.name] = True
    for f in seq.succedent:
        if isinstance(f, Var):
            model[f.name] = False
    for name in goal_atoms:        # complete to a total model of the goal
        model.setdefault(name, False)
    return model


# --------------------------------------------------------------------------
# Proof search in G (cut-free, terminating, backtrack-free).
# --------------------------------------------------------------------------
def _prove(seq: Sequent, goal_atoms: FrozenSet[str]) -> ProofResult:
    ax = _axiom(seq)
    if ax is not None:
        return Derivation(ax, seq, None, ())
    choice = _choose(seq)
    if choice is None:                       # atomic and not an axiom: refute
        return Refutation(_leaf_countermodel(seq, goal_atoms))
    rule, principal = choice
    premises = _rule_premises(seq, rule, principal)
    assert premises is not None
    subproofs: List[Derivation] = []
    for prem in premises:
        result = _prove(prem, goal_atoms)
        if isinstance(result, Refutation):
            # invertible rule: a countermodel of a premise refutes the conclusion
            return result
        subproofs.append(result)
    return Derivation(rule, seq, principal, tuple(subproofs))


def prove(seq: Sequent) -> ProofResult:
    """Cut-free proof search in ``G``: a :class:`Derivation` or a :class:`Refutation`."""
    return _prove(seq, seq.atoms())


def is_provable(seq: Sequent) -> bool:
    return isinstance(prove(seq), Derivation)


def find_countermodel(seq: Sequent) -> Optional[Model]:
    """A refuting valuation if ``seq`` is underivable, else ``None``."""
    result = prove(seq)
    return result.countermodel if isinstance(result, Refutation) else None


# --------------------------------------------------------------------------
# Independent proof checker for G.
# --------------------------------------------------------------------------
def check(derivation: Derivation) -> bool:
    """Verify a ``G`` derivation (or ``Cut`` node) from the rules alone."""
    rule, seq = derivation.rule, derivation.conclusion

    if rule in ("Id", "L⊥", "R⊤"):
        return derivation.premises == () and _axiom(seq) == rule

    if rule == "Cut":
        # From Γ⇒Δ,A and A,Γ'⇒Δ' infer (Γ∪Γ') ⇒ (Δ∪Δ').
        if len(derivation.premises) != 2 or derivation.principal is None:
            return False
        p1, p2 = derivation.premises
        a = derivation.principal
        ok = (
            a in p1.conclusion.succedent
            and a in p2.conclusion.antecedent
            and seq.antecedent == p1.conclusion.antecedent | (p2.conclusion.antecedent - {a})
            and seq.succedent == (p1.conclusion.succedent - {a}) | p2.conclusion.succedent
        )
        return ok and all(check(p) for p in derivation.premises)

    expected = _rule_premises(seq, rule, derivation.principal)
    if expected is None:
        return False
    if [p.conclusion for p in derivation.premises] != expected:
        return False
    return all(check(p) for p in derivation.premises)


def cut(left: Derivation, right: Derivation, formula: Formula) -> Derivation:
    """Form a ``Cut`` node on ``formula`` (used to demonstrate cut admissibility)."""
    seq = Sequent(
        left.conclusion.antecedent | (right.conclusion.antecedent - {formula}),
        (left.conclusion.succedent - {formula}) | right.conclusion.succedent,
    )
    return Derivation("Cut", seq, formula, (left, right))


# ==========================================================================
# The erotetic layer
# ==========================================================================
@dataclass(frozen=True)
class EroteticSequent:
    """A strong-EI sequent ``X ; Q ⇒ˢ Q1`` (flags select the variant)."""

    context: Tuple[Formula, ...]
    asking: Question
    implied: Question
    regular: bool = False
    strong: bool = True

    def turnstile(self) -> str:
        return "⇒" + ("ʳ" if self.regular else "") + ("ˢ" if self.strong else "")

    def __str__(self) -> str:
        ctx = ", ".join(str(c) for c in self.context) or "∅"
        return f"{ctx} ; {self.asking.body()}  {self.turnstile()}  {self.implied.body()}"


@dataclass(frozen=True)
class EroteticDerivation:
    """A checkable derivation of an erotetic sequent by the ``(⇒ˢ)`` rule."""

    conclusion: EroteticSequent
    forward: Dict[Formula, Derivation]                 # I1: A -> proof of X,A ⇒ dQ1
    backward: Dict[Formula, Tuple[Formula, Derivation]]  # I2: B -> (A, proof of X,B ⇒ dQ\{A})
    defeaters: Dict[Formula, Model]                    # I3: A -> countermodel of X ⇒ dQ\{A}

    def render(self) -> str:
        es = self.conclusion
        lines = [f"⊢ {es}", f"  by ({es.turnstile()})"]
        lines.append("  [I1] forward subderivations  (X, A ⇒ dQ1):")
        for a, d in self.forward.items():
            lines.append(f"    · A = {a}")
            lines.append(d.render(3))
        lines.append("  [I2] backward subderivations  (X, B ⇒ dQ\\{A}):")
        for b, (a, d) in self.backward.items():
            lines.append(f"    · B = {b}   narrows past A = {a}")
            lines.append(d.render(3))
        if es.strong:
            lines.append("  [I3] strong defeater certificates  (countermodel of X ⇒ dQ\\{A}):")
            for a, model in self.defeaters.items():
                cm = "{" + ", ".join(f"{k}={'T' if v else 'F'}" for k, v in sorted(model.items())) + "}"
                lines.append(f"    · X ⊬ (dQ minus {a}) — witnessed by {cm}")
        return "\n".join(lines)


def _dseq(context, extra, succedent) -> Sequent:
    return Sequent(frozenset(context) | ({extra} if extra is not None else set()),
                   frozenset(succedent))


def prove_implication(
    asking: Question,
    context,
    implied: Question,
    *,
    regular: bool = False,
    strong: bool = False,
) -> Optional[EroteticDerivation]:
    """Search for a derivation of the erotetic sequent; ``None`` if underivable.

    ``regular`` uses singleton succedents in the backward clause; ``strong`` adds
    the defeater clause (I3).  Use :func:`erotetic.iel.strongly_implies` to
    diagnose *why* a non-derivable sequent fails.
    """
    X = tuple(parse(c) if isinstance(c, str) else c for c in context)
    dQ, dQ1 = asking.answers, implied.answers

    # (I1) forward: X, A ⇒ dQ1  for every A ∈ dQ.
    forward: Dict[Formula, Derivation] = {}
    for a in dQ:
        result = prove(_dseq(X, a, dQ1))
        if isinstance(result, Refutation):
            return None
        forward[a] = result

    # (I2) backward: for every B ∈ dQ1, some A with X, B ⇒ dQ\{A}  (singleton if regular).
    backward: Dict[Formula, Tuple[Formula, Derivation]] = {}
    for b in dQ1:
        witness: Optional[Tuple[Formula, Derivation]] = None
        for a in dQ:
            target = (a,) if regular else tuple(f for f in dQ if f != a)
            result = prove(_dseq(X, b, target))
            if isinstance(result, Derivation):
                witness = (a, result)
                break
        if witness is None:
            return None
        backward[b] = witness

    # (I3) strong: X ⇒ dQ\{A} underivable for every A, certified by a countermodel.
    defeaters: Dict[Formula, Model] = {}
    if strong:
        for a in dQ:
            rest = tuple(f for f in dQ if f != a)
            result = prove(_dseq(X, None, rest))
            if isinstance(result, Derivation):      # X already settles a proper part of Q
                return None
            defeaters[a] = result.countermodel

    conclusion = EroteticSequent(X, asking, implied, regular=regular, strong=strong)
    return EroteticDerivation(conclusion, forward, backward, defeaters)


def prove_strong_implication(
    asking: Question, context, implied: Question, *, regular: bool = False
) -> Optional[EroteticDerivation]:
    """Convenience: :func:`prove_implication` with ``strong=True``."""
    return prove_implication(asking, context, implied, regular=regular, strong=True)


def check_implication_derivation(derivation: EroteticDerivation) -> bool:
    """Independently verify an erotetic derivation against the ``(⇒ˢ)`` rule."""
    es = derivation.conclusion
    X = frozenset(es.context)
    dQ, dQ1 = es.asking.answers, es.implied.answers

    # (I1) forward
    if set(derivation.forward) != set(dQ):
        return False
    for a, d in derivation.forward.items():
        if not check(d) or d.conclusion != Sequent(X | {a}, frozenset(dQ1)):
            return False

    # (I2) backward
    if set(derivation.backward) != set(dQ1):
        return False
    for b, (a, d) in derivation.backward.items():
        if a not in dQ or not check(d):
            return False
        target = frozenset((a,)) if es.regular else frozenset(f for f in dQ if f != a)
        if d.conclusion != Sequent(X | {b}, target):
            return False

    # (I3) strong defeater certificates
    if es.strong:
        if set(derivation.defeaters) != set(dQ):
            return False
        for a, model in derivation.defeaters.items():
            rest = [f for f in dQ if f != a]
            # The model must satisfy all of X and falsify every member of dQ\{A}.
            if not all(f.evaluate(model) for f in es.context):
                return False
            if any(f.evaluate(model) for f in rest):
                return False
    elif derivation.defeaters:
        return False

    return True
