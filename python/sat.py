"""Decision engine for the declarative base logic (classical propositional).

Every erotetic relation in IEL is defined in terms of *multiple-conclusion
entailment* between sets of declarative formulas, so the whole of
:mod:`erotetic.iel` ultimately rests on the satisfiability test implemented
here.

The solver is a small DPLL search that branches on atoms and prunes with the
three-valued evaluation in :mod:`erotetic.formula`.  Realistic erotetic problems
are tiny (a handful of atoms; questions with two to five direct answers), so
this is more than fast enough and keeps the trusted core easy to audit.  When a
formula is satisfiable the solver returns a witnessing model, which is exactly
the *countermodel* reported when an entailment fails.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Iterable, List, Optional

from .formula import Formula, Model, Not, conj, eval3


def satisfiable(formula: Formula) -> Optional[Model]:
    """Return a satisfying total model for ``formula``, or ``None``.

    The returned model assigns a truth value to every atom of ``formula``.
    """
    variables = sorted(formula.atoms())
    return _dpll(formula, variables, {})


def is_satisfiable(formula: Formula) -> bool:
    return satisfiable(formula) is not None


def is_valid(formula: Formula) -> bool:
    """``formula`` is valid iff its negation is unsatisfiable."""
    return satisfiable(Not(formula)) is None


def _dpll(formula: Formula, variables: List[str], assignment: Model) -> Optional[Model]:
    value = eval3(formula, assignment)
    if value is True:
        # Determined true; fill in any still-unassigned atoms arbitrarily.
        model = dict(assignment)
        for name in variables:
            model.setdefault(name, False)
        return model
    if value is False:
        return None

    # Branch on the first unassigned variable.
    branch_var = next(name for name in variables if name not in assignment)
    for choice in (True, False):
        assignment[branch_var] = choice
        result = _dpll(formula, variables, assignment)
        if result is not None:
            return result
    del assignment[branch_var]
    return None


# --------------------------------------------------------------------------
# Entailment relations.
#
# Both return an Entailment record carrying the verdict and, when the verdict
# is negative, a countermodel: a valuation that satisfies all the premises yet
# refutes the conclusion(s).
# --------------------------------------------------------------------------
@dataclass(frozen=True)
class Entailment:
    """The result of an entailment check."""

    holds: bool
    countermodel: Optional[Model] = None

    def __bool__(self) -> bool:
        return self.holds


def entails(premises: Iterable[Formula], conclusion: Formula) -> Entailment:
    """Single-conclusion entailment ``premises ⊨ conclusion``.

    Holds iff every model of all the premises satisfies ``conclusion``;
    equivalently iff ``(⋀ premises) ∧ ¬conclusion`` is unsatisfiable.
    """
    test = conj(list(premises) + [Not(conclusion)])
    model = satisfiable(test)
    return Entailment(model is None, model)


def mc_entails(premises: Iterable[Formula], conclusions: Iterable[Formula]) -> Entailment:
    """Multiple-conclusion entailment ``premises ⊨ conclusions``.

    Holds iff every model of all the premises satisfies *at least one* member of
    ``conclusions``; equivalently iff
    ``(⋀ premises) ∧ ⋀_{C ∈ conclusions} ¬C`` is unsatisfiable.

    With an empty conclusion set this is unsatisfiability of the premises (the
    empty disjunction ⊥ can only be entailed by an inconsistent premise set),
    which is the conventional reading of multiple-conclusion entailment.
    """
    test = conj(list(premises) + [Not(c) for c in conclusions])
    model = satisfiable(test)
    return Entailment(model is None, model)
