"""Complexity of the erotetic relations: polynomial-time reductions.

The decision problems (inputs are propositional formulas; questions are given by
their finite answer sets):

    EVOCATION       given X, Q          decide E(X, Q)
    EI / REG-EI     given Q, X, Q1      decide Im(Q, X, Q1) / regular Im
    STRONG-EI       given Q, X, Q1      decide strong Im(Q, X, Q1)

**Membership.**  Writing ``⊨mc`` for multiple-conclusion entailment, every clause
is a validity check (coNP) or a satisfiability check (NP):

* ``Im`` and regular ``Im`` are conjunctions of validity checks only (I1, I2), so
  they lie in **coNP**.
* ``E`` adds the *openness* clause E2 (``∀A: X ⊭ A`` — a satisfiability check, NP),
  and strong ``Im`` adds the *defeater* clause I3 (``∀A: X ⊭mc dQ∖{A}`` — NP), so
  both are an NP clause intersected with a coNP part and lie in **DP**
  (``DP = {L₁ ∩ L₂ : L₁ ∈ NP, L₂ ∈ coNP}``).

**Hardness** is witnessed by the reductions in this module, each verified against
the semantic oracle in ``tests/test_complexity.py``:

* :func:`reduce_validity_to_ei` reduces TAUT (coNP-complete) to ``Im`` and regular
  ``Im`` — they are **coNP-complete**.
* :func:`reduce_sat_unsat_to_evocation` and :func:`reduce_sat_unsat_to_strong_ei`
  reduce SAT-UNSAT (DP-complete) to ``E`` and strong ``Im`` — they are
  **DP-complete**.

So the defeasibility of evocation and strong EI is exactly what lifts them from
coNP to DP; the non-defeasible relations EI and regular EI stay in coNP.
"""

from __future__ import annotations

from typing import Dict, List, Tuple

from .formula import And, Const, Formula, Not, Or, Var
from .question import Question


def _fresh(used: set, base: str) -> str:
    name = base
    i = 0
    while name in used:
        i += 1
        name = f"{base}{i}"
    return name


def _rename_apart(formula: Formula, avoid: set) -> Formula:
    """Rename every variable of ``formula`` to a fresh name not in ``avoid``.

    Preserves satisfiability/validity (renaming is a bijection on variables), and
    makes the result variable-disjoint from ``avoid``.
    """
    mapping: Dict[str, str] = {}
    used = set(avoid)
    for name in sorted(formula.atoms()):
        new = _fresh(used, name + "'")
        used.add(new)
        mapping[name] = new

    def go(f: Formula) -> Formula:
        if isinstance(f, Var):
            return Var(mapping[f.name])
        if isinstance(f, Const):
            return f
        if isinstance(f, Not):
            return Not(go(f.sub))
        if isinstance(f, And):
            return And(go(f.left), go(f.right))
        if isinstance(f, Or):
            return Or(go(f.left), go(f.right))
        # Implies / Iff
        return type(f)(go(f.left), go(f.right))

    return go(formula)


# --------------------------------------------------------------------------
# coNP-hardness of (full and regular) erotetic implication: reduce TAUT.
# --------------------------------------------------------------------------
def reduce_validity_to_ei(phi: Formula) -> Tuple[Question, List[Formula], Question]:
    """Map ``φ`` to an instance with ``Im(Q, ∅, Q1) ⟺ φ`` valid (regular too).

    Construction (``a``, ``b`` fresh): ``Q = ?{a, b}``, ``X = ∅``,
    ``Q1 = ?{a, b ∧ φ}``.  The backward clause holds outright (``a ⊨ a`` and
    ``b∧φ ⊨ b``); the forward clause for the answer ``b`` is exactly
    ``b ⊨mc {a, b∧φ}``, i.e. ``b → (a ∨ (b∧φ))`` is valid, which holds iff ``φ``
    is valid.  Since ``X = ∅`` the same instance witnesses hardness for the pure
    relations.
    """
    used = set(phi.atoms())
    a = Var(_fresh(used, "a"))
    b = Var(_fresh(used | {a.name}, "b"))
    Q = Question([a, b])
    Q1 = Question([a, And(b, phi)])
    return Q, [], Q1


# --------------------------------------------------------------------------
# DP-hardness of evocation: reduce SAT-UNSAT.
# --------------------------------------------------------------------------
def reduce_sat_unsat_to_evocation(
    phi: Formula, psi: Formula
) -> Tuple[List[Formula], Question]:
    """Map ``(φ, ψ)`` to ``(X, Q)`` with ``E(X, Q) ⟺ (φ sat ∧ ψ unsat)``.

    Construction (``d``, ``e`` fresh): ``Q = ?{d, e}`` and
    ``X = {d∨e∨ψ, d∨¬e∨φ, e∨¬d∨φ}``.  Then the soundness clause E1 amounts to
    ``ψ`` unsat (set ``d, e`` false: the three formulas collapse to ``ψ``), while
    the openness clause E2 amounts to ``φ sat ∨ ψ sat``.  Their conjunction is
    ``φ sat ∧ ψ unsat``.
    """
    used = set(phi.atoms()) | set(psi.atoms())
    d = Var(_fresh(used, "d"))
    e = Var(_fresh(used | {d.name}, "e"))
    X = [
        Or(Or(d, e), psi),
        Or(Or(d, Not(e)), phi),
        Or(Or(e, Not(d)), phi),
    ]
    return X, Question([d, e])


# --------------------------------------------------------------------------
# DP-hardness of strong erotetic implication: reduce SAT-UNSAT.
# --------------------------------------------------------------------------
def reduce_sat_unsat_to_strong_ei(
    phi: Formula, psi: Formula
) -> Tuple[Question, List[Formula], Question]:
    """Map ``(φ, ψ)`` to an instance with ``strong Im(Q, X, Q1) ⟺ (φ sat ∧ ψ unsat)``.

    ``ψ`` is first renamed variable-apart from ``φ`` (preserving its
    satisfiability).  Construction (``d``, ``e`` fresh): ``Q = ?{d, e}``,
    ``X = {φ}``, ``Q1 = ?{d, e, φ ∧ ψ'}``.  The defeater clause I3 is
    ``φ ⊭ d ∧ φ ⊭ e``, i.e. ``φ`` sat; the backward clause I2 forces ``φ ∧ ψ'``
    to entail a single answer of ``Q``, i.e. ``φ ∧ ψ'`` unsat; with disjoint
    variables that is ``φ unsat ∨ ψ unsat``.  Conjoined with ``φ`` sat this is
    ``φ sat ∧ ψ unsat``.
    """
    psi_apart = _rename_apart(psi, set(phi.atoms()))
    used = set(phi.atoms()) | set(psi_apart.atoms())
    d = Var(_fresh(used, "d"))
    e = Var(_fresh(used | {d.name}, "e"))
    Q = Question([d, e])
    Q1 = Question([d, e, And(phi, psi_apart)])
    return Q, [phi], Q1
