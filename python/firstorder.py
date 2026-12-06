"""First-order evocation over a fixed finite domain, by grounding.

The decision problems of :mod:`erotetic.complexity` are *propositional*.  Their
first-order lift is studied in §6.4 of ``docs/complexity-and-metatheory.md``:
full first-order evocation and strong EI are **d.r.e.-complete** (so not r.e.,
sharpening Cordes 2021, yet — correcting the natural conjecture — not
``Π⁰₂``-complete), while the monotone relations ``Im``/``Imʳ`` are
``Σ⁰₁``-complete.  Over a *decidable* fragment the same Boolean structure makes
evocation decidable (Theorem 6.10).

This module realizes the simplest decidable case — the **finite-domain**
fragment, the base instance of Theorem 6.10.  Consequence over all structures
with a *fixed finite* domain ``D`` is decided by **grounding**: a quantifier is
expanded to a finite conjunction/disjunction over ``D`` and each ground atom
``P(c₁,…,cₙ)`` becomes a propositional variable, after which the §7 propositional
oracle decides the relation.  Because grounding is a polynomial-shaped reduction
*to* propositional logic, finite-domain evocation is itself **DP-complete** — the
propositional level of the §6.4 table.

Only relational first-order logic (predicates and constants, no function
symbols) is handled; that suffices for the finite-model semantics and keeps
grounding a straightforward substitution.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, FrozenSet, Iterable, List, Optional, Sequence, Tuple, Union

from .formula import Formula, Implies, Not, Var, conj, disj
from .formula import And as PAnd
from .formula import Or as POr
from .iel import EvocationResult, ImplicationResult, erotetically_implies, evokes
from .question import Question

# --------------------------------------------------------------------------
# Terms: a variable (to be bound by a quantifier) or a constant (a domain
# element).  Both wrap a name; they differ in how grounding treats them.
# --------------------------------------------------------------------------


@dataclass(frozen=True)
class FOVar:
    """A first-order (individual) variable."""

    name: str


@dataclass(frozen=True)
class FOConst:
    """A constant symbol; under a finite-domain semantics, a domain element."""

    name: str


Term = Union[FOVar, FOConst]


# --------------------------------------------------------------------------
# Relational first-order formulas.
# --------------------------------------------------------------------------


class FOFormula:
    """Base class for relational first-order formulas."""

    __slots__ = ()


@dataclass(frozen=True)
class Pred(FOFormula):
    """An atomic formula ``name(t₁,…,tₙ)``; ``args`` empty gives a 0-ary atom."""

    name: str
    args: Tuple[Term, ...] = ()


@dataclass(frozen=True)
class FONot(FOFormula):
    sub: FOFormula


@dataclass(frozen=True)
class FOAnd(FOFormula):
    left: FOFormula
    right: FOFormula


@dataclass(frozen=True)
class FOOr(FOFormula):
    left: FOFormula
    right: FOFormula


@dataclass(frozen=True)
class FOImplies(FOFormula):
    left: FOFormula
    right: FOFormula


@dataclass(frozen=True)
class Forall(FOFormula):
    var: str
    body: FOFormula


@dataclass(frozen=True)
class Exists(FOFormula):
    var: str
    body: FOFormula


def pred(name: str, *args: Term) -> Pred:
    """Construct an atom ``name(args)``."""
    return Pred(name, tuple(args))


def _atom_name(name: str, resolved: Sequence[str]) -> str:
    """Canonical propositional-variable name for a ground atom."""
    if not resolved:
        return name
    return f"{name}({','.join(resolved)})"


def free_vars(formula: FOFormula) -> FrozenSet[str]:
    """The free (individual) variables of ``formula``."""
    if isinstance(formula, Pred):
        return frozenset(t.name for t in formula.args if isinstance(t, FOVar))
    if isinstance(formula, FONot):
        return free_vars(formula.sub)
    if isinstance(formula, (FOAnd, FOOr, FOImplies)):
        return free_vars(formula.left) | free_vars(formula.right)
    if isinstance(formula, (Forall, Exists)):
        return free_vars(formula.body) - {formula.var}
    raise TypeError(f"not a first-order formula: {formula!r}")


# --------------------------------------------------------------------------
# Grounding: FO formula + finite domain -> propositional formula.
# --------------------------------------------------------------------------


def ground(
    formula: FOFormula,
    domain: Sequence[str],
    env: Optional[Dict[str, str]] = None,
) -> Formula:
    """Ground ``formula`` over the finite ``domain`` into a propositional formula.

    ``env`` maps the in-scope individual variables to domain elements.  A
    universal (existential) quantifier becomes the conjunction (disjunction) of
    its body over every element of ``domain``; each ground atom becomes a
    propositional variable named canonically (``P(c1,c2)``, or ``P`` if 0-ary).
    """
    env = env or {}
    if isinstance(formula, Pred):
        resolved: List[str] = []
        for t in formula.args:
            if isinstance(t, FOConst):
                resolved.append(t.name)
            elif t.name in env:
                resolved.append(env[t.name])
            else:
                raise ValueError(
                    f"unbound variable {t.name!r} in atom {formula!r}; "
                    "ground a sentence or bind every variable"
                )
        return Var(_atom_name(formula.name, resolved))
    if isinstance(formula, FONot):
        return Not(ground(formula.sub, domain, env))
    if isinstance(formula, FOAnd):
        return PAnd(ground(formula.left, domain, env), ground(formula.right, domain, env))
    if isinstance(formula, FOOr):
        return POr(ground(formula.left, domain, env), ground(formula.right, domain, env))
    if isinstance(formula, FOImplies):
        return Implies(
            ground(formula.left, domain, env), ground(formula.right, domain, env)
        )
    if isinstance(formula, (Forall, Exists)):
        parts = [
            ground(formula.body, domain, {**env, formula.var: c}) for c in domain
        ]
        return conj(parts) if isinstance(formula, Forall) else disj(parts)
    raise TypeError(f"not a first-order formula: {formula!r}")


def ground_sentence(formula: FOFormula, domain: Sequence[str]) -> Formula:
    """Ground a *sentence* (no free variables) over ``domain``."""
    missing = free_vars(formula)
    if missing:
        raise ValueError(f"not a sentence: free variables {sorted(missing)}")
    if not domain:
        raise ValueError("the domain must be non-empty")
    return ground(formula, domain)


# --------------------------------------------------------------------------
# Finite-domain erotetic relations (the base case of Theorem 6.10).
# --------------------------------------------------------------------------


def fo_evokes(
    context: Iterable[FOFormula],
    answers: Sequence[FOFormula],
    domain: Sequence[str],
) -> EvocationResult:
    """Decide evocation of ``?{answers}`` by ``context`` over a finite ``domain``.

    Every premise and answer is grounded over ``domain``; the result is the
    propositional evocation of the grounded instance — i.e. evocation in the
    semantics "consequence over all structures with domain ``domain``".
    """
    gx = [ground_sentence(f, domain) for f in context]
    gq = Question([ground_sentence(a, domain) for a in answers])
    return evokes(gx, gq)


def fo_erotetically_implies(
    asking: Sequence[FOFormula],
    context: Iterable[FOFormula],
    implied: Sequence[FOFormula],
    domain: Sequence[str],
    *,
    regular: bool = False,
    strong: bool = False,
) -> ImplicationResult:
    """Decide (regular / strong) erotetic implication over a finite ``domain``."""
    gq = Question([ground_sentence(a, domain) for a in asking])
    gx = [ground_sentence(f, domain) for f in context]
    gq1 = Question([ground_sentence(a, domain) for a in implied])
    return erotetically_implies(gq, gx, gq1, regular=regular, strong=strong)
