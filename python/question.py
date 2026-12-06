"""Questions as objects with a finite set of direct answers.

Following Wiśniewski's propositional setting, a question is not itself a
declarative formula.  It is an erotetic expression individuated by its finite
set of *direct answers* (also called principal possible answers), each of which
is a declarative formula.  A proper question offers a genuine choice, so we
require at least two direct answers; the framework also takes them to be
pairwise distinct.

``dQ`` denotes the set of direct answers of a question ``Q``.  We keep the
answers as an ordered tuple so that diagnostics list them in a stable,
predictable order, while still treating them as a set in the logic.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Iterable, Optional, Tuple, Union

from .formula import Formula, Not
from .parser import parse


def _coerce(answer: Union[Formula, str]) -> Formula:
    return parse(answer) if isinstance(answer, str) else answer


@dataclass(frozen=True)
class Question:
    """A question, individuated by its tuple of direct answers ``dQ``.

    Answers may be given as :class:`~erotetic.formula.Formula` objects or as
    strings, which are parsed.  ``label`` is purely cosmetic, used in output.
    """

    answers: Tuple[Formula, ...]
    label: Optional[str] = None

    def __init__(
        self,
        answers: Iterable[Union[Formula, str]],
        label: Optional[str] = None,
    ) -> None:
        coerced = tuple(_coerce(a) for a in answers)
        if len(coerced) < 2:
            raise ValueError("a question must have at least two direct answers")
        if len(set(coerced)) != len(coerced):
            raise ValueError("direct answers must be pairwise distinct")
        object.__setattr__(self, "answers", coerced)
        object.__setattr__(self, "label", label)

    @property
    def dQ(self) -> Tuple[Formula, ...]:
        """The set of direct answers (as an ordered tuple)."""
        return self.answers

    def body(self) -> str:
        """The label-free rendering ``?{ A ; B ; ... }`` of the question."""
        return "?{ " + " ; ".join(str(a) for a in self.answers) + " }"

    def __str__(self) -> str:
        name = f"{self.label} = " if self.label else ""
        return f"{name}{self.body()}"


def which(*answers: Union[Formula, str], label: Optional[str] = None) -> Question:
    """A "which" question whose direct answers are the given formulas.

    ``which("A", "B", "C")`` is the question ``?{A, B, C}``.
    """
    return Question(answers, label=label)


def whether(formula: Union[Formula, str], label: Optional[str] = None) -> Question:
    """The yes/no question ``?{A, ¬A}`` for the given formula ``A``."""
    a = _coerce(formula)
    return Question((a, Not(a)), label=label)
