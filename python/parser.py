"""A small parser for propositional formulas.

The concrete syntax accepts both ASCII and the usual logical symbols, so the
same formula can be written ``A -> ~B`` or ``A → ¬B``.

============  =========================================
connective    accepted tokens
============  =========================================
negation      ``~``  ``!``  ``¬``  ``not``
conjunction   ``&``  ``&&``  ``∧``  ``/\\``  ``and``
disjunction   ``|``  ``||``  ``∨``  ``\\/``  ``or``
conditional   ``->``  ``=>``  ``→``  ``implies``
biconditional ``<->``  ``<=>``  ``↔``  ``iff``
truth         ``True``  ``⊤``  ``top``  ``1``
falsity       ``False``  ``⊥``  ``bot``  ``0``
============  =========================================

Variables are identifiers ``[A-Za-z_][A-Za-z0-9_]*`` that are not keywords.
Precedence, tightest first: ``¬``, ``∧``, ``∨``, ``→``, ``↔``; ``→`` is
right-associative.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import List, Optional, Tuple

from .formula import And, Const, Formula, Iff, Implies, Not, Or, Var


class ParseError(ValueError):
    """Raised when a string cannot be parsed as a formula."""


# Token kinds: NOT AND OR IMP IFF LP RP VAR CONST
@dataclass(frozen=True)
class _Token:
    kind: str
    value: object
    pos: int


_KEYWORDS = {
    "not": ("NOT", None),
    "and": ("AND", None),
    "or": ("OR", None),
    "implies": ("IMP", None),
    "iff": ("IFF", None),
    "true": ("CONST", True),
    "top": ("CONST", True),
    "false": ("CONST", False),
    "bot": ("CONST", False),
}

# Multi/!single-character symbolic operators, longest first so that e.g.
# "<->" is matched before "<" and "->" before "-".
_SYMBOLS: List[Tuple[str, str, Optional[bool]]] = [
    ("<->", "IFF", None),
    ("<=>", "IFF", None),
    ("->", "IMP", None),
    ("=>", "IMP", None),
    ("&&", "AND", None),
    ("||", "OR", None),
    ("/\\", "AND", None),
    ("\\/", "OR", None),
    ("¬", "NOT", None),
    ("∧", "AND", None),
    ("∨", "OR", None),
    ("→", "IMP", None),
    ("↔", "IFF", None),
    ("⊤", "CONST", True),
    ("⊥", "CONST", False),
    ("~", "NOT", None),
    ("!", "NOT", None),
    ("&", "AND", None),
    ("|", "OR", None),
    ("(", "LP", None),
    (")", "RP", None),
    ("1", "CONST", True),
    ("0", "CONST", False),
]


def _tokenize(text: str) -> List[_Token]:
    tokens: List[_Token] = []
    i, n = 0, len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
            continue
        # identifiers / keywords
        if ch.isalpha() or ch == "_":
            j = i + 1
            while j < n and (text[j].isalnum() or text[j] == "_"):
                j += 1
            word = text[i:j]
            kind, value = _KEYWORDS.get(word.lower(), ("VAR", None))
            tokens.append(_Token(kind, word if kind == "VAR" else value, i))
            i = j
            continue
        # symbolic operators
        for sym, kind, value in _SYMBOLS:
            if text.startswith(sym, i):
                tokens.append(_Token(kind, value, i))
                i += len(sym)
                break
        else:
            raise ParseError(f"unexpected character {ch!r} at position {i}")
    return tokens


class _Parser:
    def __init__(self, tokens: List[_Token], text: str) -> None:
        self.tokens = tokens
        self.text = text
        self.i = 0

    def _peek(self) -> Optional[_Token]:
        return self.tokens[self.i] if self.i < len(self.tokens) else None

    def _next(self) -> _Token:
        tok = self.tokens[self.i]
        self.i += 1
        return tok

    def parse(self) -> Formula:
        if not self.tokens:
            raise ParseError("empty formula")
        formula = self._iff()
        if self.i != len(self.tokens):
            tok = self.tokens[self.i]
            raise ParseError(f"unexpected token at position {tok.pos}")
        return formula

    # iff := imp ( '<->' imp )*        (associative)
    def _iff(self) -> Formula:
        node = self._imp()
        while (tok := self._peek()) and tok.kind == "IFF":
            self._next()
            node = Iff(node, self._imp())
        return node

    # imp := or ( '->' imp )?          (right-associative)
    def _imp(self) -> Formula:
        node = self._or()
        if (tok := self._peek()) and tok.kind == "IMP":
            self._next()
            return Implies(node, self._imp())
        return node

    # or := and ( '|' and )*
    def _or(self) -> Formula:
        node = self._and()
        while (tok := self._peek()) and tok.kind == "OR":
            self._next()
            node = Or(node, self._and())
        return node

    # and := not ( '&' not )*
    def _and(self) -> Formula:
        node = self._not()
        while (tok := self._peek()) and tok.kind == "AND":
            self._next()
            node = And(node, self._not())
        return node

    # not := '~' not | atom
    def _not(self) -> Formula:
        tok = self._peek()
        if tok and tok.kind == "NOT":
            self._next()
            return Not(self._not())
        return self._atom()

    # atom := VAR | CONST | '(' iff ')'
    def _atom(self) -> Formula:
        tok = self._peek()
        if tok is None:
            raise ParseError("unexpected end of input")
        if tok.kind == "VAR":
            self._next()
            return Var(tok.value)
        if tok.kind == "CONST":
            self._next()
            return Const(bool(tok.value))
        if tok.kind == "LP":
            self._next()
            node = self._iff()
            close = self._peek()
            if close is None or close.kind != "RP":
                raise ParseError(f"expected ')' at position {tok.pos}")
            self._next()
            return node
        raise ParseError(f"unexpected token at position {tok.pos}")


def parse(text: str) -> Formula:
    """Parse ``text`` into a :class:`~erotetic.formula.Formula`."""
    return _Parser(_tokenize(text), text).parse()
