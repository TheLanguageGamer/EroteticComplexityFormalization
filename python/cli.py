"""Command-line interface and a tiny script language for IEL problems.

Run a problem file::

    python -m erotetic path/to/problem.ero
    python -m erotetic -            # read the script from stdin

Script language (one directive per line; ``#`` starts a comment):

    assume  <formula>            add a declarative to the context X
    context <formula>            (synonym for assume)
    clear                        reset the context X to ∅
    question <name>: a1 ; a2 ; … declare a question by its direct answers
    whether  <name>: <formula>   declare the yes/no question ?{F, ¬F}

    ? evokes <Q>                            check  E(X, Q)
    ? <Q> implies <Q1>                      check  Im(Q, X, Q1)        (general)
    ? <Q> <flags>-implies <Q1>              check a strengthened relation

where ``<flags>`` is any hyphen-separated combination of ``regular`` (backward
clause singles out one answer), ``strong`` (X settles no proper part of Q), and
``purely`` (use the empty context ∅).  For example ``regular-implies``,
``strong-implies``, ``strong-purely-implies``, ``regular-strong-implies``.

A query may end with ``expect yes`` or ``expect no``.  If the verdict differs
from the expectation the run reports a failure and the process exits non-zero,
so problem files double as regression checks.

An implication query may also end with ``proof``: when the relation holds, the
sequent-calculus derivation is printed beneath the verdict.
"""

from __future__ import annotations

import sys
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple

from .calculus import prove_implication
from .iel import erotetically_implies, evokes
from .parser import ParseError
from .question import Question, whether


class ScriptError(ValueError):
    """A malformed directive in a problem script."""


@dataclass
class _State:
    context: List = field(default_factory=list)
    questions: Dict[str, Question] = field(default_factory=dict)
    failures: int = 0
    queries: int = 0


_EXPECT = {"yes": True, "true": True, "no": False, "false": False}


def _strip_expectation(rest: str) -> Tuple[str, Optional[bool]]:
    words = rest.split()
    if len(words) >= 2 and words[-2].lower() == "expect" and words[-1].lower() in _EXPECT:
        return " ".join(words[:-2]).strip(), _EXPECT[words[-1].lower()]
    return rest.strip(), None


def _strip_keyword(rest: str, keyword: str) -> Tuple[str, bool]:
    """Remove a trailing bare ``keyword`` (e.g. ``proof``); report whether present."""
    words = rest.split()
    if words and words[-1].lower() == keyword:
        return " ".join(words[:-1]).strip(), True
    return rest.strip(), False


_IMPLICATION_FLAGS = {"regular", "strong", "purely"}


def _is_implication(token: str) -> bool:
    """True for tokens like ``implies``, ``regular-strong-purely-implies``."""
    parts = token.split("-")
    return parts[-1] == "implies" and all(p in _IMPLICATION_FLAGS for p in parts[:-1])


def _lookup(state: _State, name: str) -> Question:
    if name not in state.questions:
        raise ScriptError(f"unknown question {name!r}")
    return state.questions[name]


def _run_query(state: _State, rest: str, out) -> None:
    rest, show_proof = _strip_keyword(rest, "proof")
    body, expected = _strip_expectation(rest)
    tokens = body.split()
    derivation = None

    if tokens and tokens[0] == "evokes":
        if len(tokens) != 2:
            raise ScriptError("usage: ? evokes <Q>")
        result = evokes(state.context, _lookup(state, tokens[1]))
        verdict = bool(result)
    elif len(tokens) == 3 and _is_implication(tokens[1]):
        q = _lookup(state, tokens[0])
        q1 = _lookup(state, tokens[2])
        flags = set(tokens[1].split("-")[:-1])   # drop trailing 'implies'
        context = [] if "purely" in flags else state.context
        regular, strong = "regular" in flags, "strong" in flags
        result = erotetically_implies(q, context, q1, regular=regular, strong=strong)
        verdict = bool(result)
        if show_proof and verdict:
            derivation = prove_implication(q, context, q1, regular=regular, strong=strong)
    else:
        raise ScriptError(f"malformed query: {body!r}")

    state.queries += 1
    print(result.explain(), file=out)
    if show_proof:
        if derivation is not None:
            print("  --- derivation ---", file=out)
            print(derivation.render(), file=out)
        elif verdict:
            print("  (no derivation: 'proof' applies to implication queries)", file=out)
    if expected is not None and verdict != expected:
        state.failures += 1
        print(
            f"  >>> FAILED EXPECTATION: expected {'yes' if expected else 'no'}, "
            f"got {'yes' if verdict else 'no'}",
            file=out,
        )
    print(file=out)


def _run_line(state: _State, line: str, out) -> None:
    directive = line.strip()
    if not directive or directive.startswith("#"):
        return
    # strip trailing inline comments (formulas never contain '#')
    directive = directive.split("#", 1)[0].strip()
    if not directive:
        return

    if directive.startswith("?"):
        _run_query(state, directive[1:].strip(), out)
        return

    head, _, tail = directive.partition(" ")
    head = head.lower()

    if head in {"assume", "context"}:
        state.context.append(tail.strip())
    elif head == "clear":
        state.context.clear()
    elif head == "question":
        name, sep, answers = tail.partition(":")
        if not sep:
            raise ScriptError("usage: question <name>: a1 ; a2 ; …")
        parts = [p.strip() for p in answers.split(";") if p.strip()]
        state.questions[name.strip()] = Question(parts, label=name.strip())
    elif head == "whether":
        name, sep, formula = tail.partition(":")
        if not sep:
            raise ScriptError("usage: whether <name>: <formula>")
        state.questions[name.strip()] = whether(formula.strip(), label=name.strip())
    else:
        raise ScriptError(f"unknown directive: {head!r}")


def run_script(text: str, out=sys.stdout) -> int:
    """Execute a problem script; return the number of failed expectations."""
    state = _State()
    for lineno, line in enumerate(text.splitlines(), start=1):
        try:
            _run_line(state, line, out)
        except (ScriptError, ParseError, ValueError) as exc:
            print(f"line {lineno}: error: {exc}", file=out)
            state.failures += 1
    if state.queries:
        summary = f"{state.queries} quer{'y' if state.queries == 1 else 'ies'} run"
        if state.failures:
            summary += f", {state.failures} failure(s)"
        else:
            summary += ", all expectations met"
        print(summary, file=out)
    return state.failures


def main(argv: Optional[List[str]] = None) -> int:
    argv = list(sys.argv[1:] if argv is None else argv)
    if not argv or argv[0] in {"-h", "--help"}:
        print(__doc__)
        return 0
    path = argv[0]
    text = sys.stdin.read() if path == "-" else open(path, "r", encoding="utf-8").read()
    return 1 if run_script(text) else 0


if __name__ == "__main__":
    raise SystemExit(main())
