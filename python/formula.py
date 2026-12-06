"""Classical propositional formulas.

The declarative fragment of Inferential Erotetic Logic (IEL) is classical
propositional logic.  This module gives an immutable, hashable abstract syntax
tree for propositional formulas together with three-valued (Kleene) evaluation
under a partial assignment, which the SAT engine in :mod:`erotetic.sat` uses for
pruning.

Formulas are frozen dataclasses, so they can be placed in the sets of
declaratives (``X``) and the answer-sets of questions (``dQ``) that the erotetic
relations operate on.

Convenience operator overloads are provided so formulas read naturally in
Python:

    >>> from erotetic.formula import var
    >>> A, B = var("A"), var("B")
    >>> str((A | B) & ~(A & B))
    '(A ∨ B) ∧ ¬(A ∧ B)'
    >>> str(A >> B)
    'A → B'
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, FrozenSet, Optional

Model = Dict[str, bool]
"""A (total or partial) truth assignment: variable name -> truth value."""


class Formula:
    """Base class for propositional formulas.

    Subclasses are frozen dataclasses, hence immutable and hashable.  The
    operator overloads build compound formulas; they never mutate operands.
    """

    __slots__ = ()

    # -- construction sugar ------------------------------------------------
    def __invert__(self) -> "Formula":
        return Not(self)

    def __and__(self, other: "Formula") -> "Formula":
        return And(self, other)

    def __or__(self, other: "Formula") -> "Formula":
        return Or(self, other)

    def __rshift__(self, other: "Formula") -> "Formula":
        """``A >> B`` denotes the material conditional ``A → B``."""
        return Implies(self, other)

    def iff(self, other: "Formula") -> "Formula":
        return Iff(self, other)

    # -- queries -----------------------------------------------------------
    def atoms(self) -> FrozenSet[str]:
        return atoms(self)

    def eval3(self, model: Model) -> Optional[bool]:
        return eval3(self, model)

    def evaluate(self, model: Model) -> bool:
        value = eval3(self, model)
        if value is None:
            missing = sorted(self.atoms() - set(model))
            raise ValueError(
                f"cannot evaluate {self!s}: no truth value for {missing}"
            )
        return value

    def __str__(self) -> str:  # pretty, minimally parenthesised
        return _to_str(self, 0)


@dataclass(frozen=True)
class Var(Formula):
    """A propositional variable (atom)."""

    name: str

    def __post_init__(self) -> None:
        if not self.name:
            raise ValueError("variable name must be non-empty")


@dataclass(frozen=True)
class Const(Formula):
    """A propositional constant: ``True`` is ⊤, ``False`` is ⊥."""

    value: bool


@dataclass(frozen=True)
class Not(Formula):
    sub: Formula


@dataclass(frozen=True)
class And(Formula):
    left: Formula
    right: Formula


@dataclass(frozen=True)
class Or(Formula):
    left: Formula
    right: Formula


@dataclass(frozen=True)
class Implies(Formula):
    left: Formula
    right: Formula


@dataclass(frozen=True)
class Iff(Formula):
    left: Formula
    right: Formula


# Singletons for the constants.
TRUE = Const(True)
FALSE = Const(False)


def var(name: str) -> Var:
    """Construct a propositional variable."""
    return Var(name)


# --------------------------------------------------------------------------
# Atom collection
# --------------------------------------------------------------------------
def atoms(formula: Formula) -> FrozenSet[str]:
    """Return the set of variable names occurring in ``formula``."""
    if isinstance(formula, Var):
        return frozenset((formula.name,))
    if isinstance(formula, Const):
        return frozenset()
    if isinstance(formula, Not):
        return atoms(formula.sub)
    if isinstance(formula, (And, Or, Implies, Iff)):
        return atoms(formula.left) | atoms(formula.right)
    raise TypeError(f"not a formula: {formula!r}")


# --------------------------------------------------------------------------
# Three-valued (Kleene) evaluation under a partial assignment.
#
# Returns True/False when the value is determined by the assigned atoms, and
# None when it is not yet determined.  Used by the DPLL search for pruning;
# total assignments always yield True or False.
# --------------------------------------------------------------------------
def eval3(formula: Formula, model: Model) -> Optional[bool]:
    if isinstance(formula, Var):
        return model.get(formula.name)
    if isinstance(formula, Const):
        return formula.value
    if isinstance(formula, Not):
        v = eval3(formula.sub, model)
        return None if v is None else (not v)
    if isinstance(formula, And):
        a = eval3(formula.left, model)
        if a is False:
            return False
        b = eval3(formula.right, model)
        if b is False:
            return False
        if a is True and b is True:
            return True
        return None
    if isinstance(formula, Or):
        a = eval3(formula.left, model)
        if a is True:
            return True
        b = eval3(formula.right, model)
        if b is True:
            return True
        if a is False and b is False:
            return False
        return None
    if isinstance(formula, Implies):
        a = eval3(formula.left, model)
        if a is False:
            return True
        b = eval3(formula.right, model)
        if b is True:
            return True
        if a is True and b is False:
            return False
        return None
    if isinstance(formula, Iff):
        a = eval3(formula.left, model)
        if a is None:
            return None
        b = eval3(formula.right, model)
        if b is None:
            return None
        return a == b
    raise TypeError(f"not a formula: {formula!r}")


# --------------------------------------------------------------------------
# Pretty-printing with minimal parentheses.
#
# Precedence (higher binds tighter):  ↔ 1 | → 2 | ∨ 3 | ∧ 4 | ¬ 5 | atom 6.
# → is right-associative; ∧, ∨, ↔ are associative.
# --------------------------------------------------------------------------
_PREC = {Iff: 1, Implies: 2, Or: 3, And: 4, Not: 5}


def _prec(formula: Formula) -> int:
    return _PREC.get(type(formula), 6)


def _to_str(formula: Formula, min_prec: int) -> str:
    if isinstance(formula, Var):
        return formula.name
    if isinstance(formula, Const):
        return "⊤" if formula.value else "⊥"
    if isinstance(formula, Not):
        return "¬" + _to_str(formula.sub, 5)

    p = _prec(formula)
    if isinstance(formula, Implies):
        # right-associative: parenthesise a left operand of equal precedence.
        body = _to_str(formula.left, p + 1) + " → " + _to_str(formula.right, p)
        op_text = body
    elif isinstance(formula, And):
        op_text = _to_str(formula.left, p) + " ∧ " + _to_str(formula.right, p)
    elif isinstance(formula, Or):
        op_text = _to_str(formula.left, p) + " ∨ " + _to_str(formula.right, p)
    elif isinstance(formula, Iff):
        op_text = _to_str(formula.left, p) + " ↔ " + _to_str(formula.right, p)
    else:
        raise TypeError(f"not a formula: {formula!r}")

    return f"({op_text})" if p < min_prec else op_text


# --------------------------------------------------------------------------
# Small constructors used throughout the package.
# --------------------------------------------------------------------------
def conj(formulas) -> Formula:
    """Conjunction of an iterable of formulas (⊤ when empty)."""
    formulas = list(formulas)
    if not formulas:
        return TRUE
    result = formulas[0]
    for f in formulas[1:]:
        result = And(result, f)
    return result


def disj(formulas) -> Formula:
    """Disjunction of an iterable of formulas (⊥ when empty)."""
    formulas = list(formulas)
    if not formulas:
        return FALSE
    result = formulas[0]
    for f in formulas[1:]:
        result = Or(result, f)
    return result
