import random

from erotetic import (
    erotetically_implies,
    evokes,
    is_satisfiable,
    is_valid,
    strongly_implies,
    which,
)
from erotetic.complexity import (
    reduce_sat_unsat_to_evocation,
    reduce_sat_unsat_to_strong_ei,
    reduce_validity_to_ei,
)
from erotetic.formula import var
from erotetic.question import Question
from erotetic.sat import entails

P = [var("p"), var("q")]          # variables for phi
R = [var("r"), var("s")]          # variables for psi (disjoint)


def _rf(rng, pool, depth):
    if depth == 0 or rng.random() < 0.4:
        return rng.choice(pool)
    kind = rng.choice(["~", "&", "|", ">"])
    if kind == "~":
        return ~_rf(rng, pool, depth - 1)
    a, b = _rf(rng, pool, depth - 1), _rf(rng, pool, depth - 1)
    return {"&": a & b, "|": a | b, ">": a >> b}[kind]


# Representative formulas covering valid / satisfiable / unsatisfiable.
_PHI_CORNERS = [P[0], P[0] & ~P[0], P[0] | ~P[0], P[0] & P[1], P[0] >> P[1]]
_PSI_CORNERS = [R[0], R[0] & ~R[0], R[0] | ~R[0], R[0] | R[1]]


def test_validity_reduction_makes_ei_coNP_hard():
    # Im(Q, ∅, Q1)  iff  phi is valid  (both full and regular).
    rng = random.Random(1)
    formulas = _PHI_CORNERS + [_rf(rng, P, rng.choice([1, 2, 3])) for _ in range(250)]
    for phi in formulas:
        Q, X, Q1 = reduce_validity_to_ei(phi)
        target = is_valid(phi)
        assert bool(erotetically_implies(Q, X, Q1)) == target
        assert bool(erotetically_implies(Q, X, Q1, regular=True)) == target


def test_sat_unsat_reduction_makes_evocation_DP_hard():
    # E(X, Q)  iff  (phi sat  and  psi unsat).
    rng = random.Random(2)
    pairs = [(a, b) for a in _PHI_CORNERS for b in _PSI_CORNERS]
    pairs += [(_rf(rng, P, 2), _rf(rng, R, 2)) for _ in range(250)]
    for phi, psi in pairs:
        X, Q = reduce_sat_unsat_to_evocation(phi, psi)
        target = is_satisfiable(phi) and not is_satisfiable(psi)
        assert bool(evokes(X, Q)) == target, (phi, psi)


def test_sat_unsat_reduction_makes_strong_ei_DP_hard():
    # strong Im(Q, X, Q1)  iff  (phi sat  and  psi unsat).
    rng = random.Random(3)
    pairs = [(a, b) for a in _PHI_CORNERS for b in _PSI_CORNERS]
    pairs += [(_rf(rng, P, 2), _rf(rng, R, 2)) for _ in range(250)]
    for phi, psi in pairs:
        Q, X, Q1 = reduce_sat_unsat_to_strong_ei(phi, psi)
        target = is_satisfiable(phi) and not is_satisfiable(psi)
        assert bool(strongly_implies(Q, X, Q1)) == target, (phi, psi)


def test_strong_reduction_total_even_when_inputs_share_variables():
    # The reduction renames psi apart, so overlapping inputs are handled too.
    phi, psi = P[0], P[0] & ~P[0]      # share variable p; psi unsat, phi sat
    Q, X, Q1 = reduce_sat_unsat_to_strong_ei(phi, psi)
    assert bool(strongly_implies(Q, X, Q1)) is True


# ---------------------------------------------------------------------------
# Boundary theorems for small questions.
# ---------------------------------------------------------------------------
def _random_question(rng, pool, binary):
    n = 2 if binary else rng.choice([2, 3])
    answers, seen = [], set()
    for _ in range(25):
        f = _rf(rng, pool, rng.choice([0, 1]))
        if f not in seen:
            seen.add(f)
            answers.append(f)
        if len(answers) == n:
            break
    return Question(answers) if len(answers) >= 2 else which("p", "q")


def test_binary_full_ei_coincides_with_regular():
    rng = random.Random(4)
    atoms = P + R
    for _ in range(3000):
        X = [_rf(rng, atoms, 1) for _ in range(rng.choice([0, 1]))]
        Q = _random_question(rng, atoms, binary=True)
        Q1 = _random_question(rng, atoms, binary=False)
        assert (
            erotetically_implies(Q, X, Q1).holds
            == erotetically_implies(Q, X, Q1, regular=True).holds
        )


def test_binary_strong_ei_is_regular_plus_openness():
    # |dQ| = 2:  strong Im  iff  regular Im  and  X settles neither answer of Q.
    rng = random.Random(5)
    atoms = P + R
    for _ in range(3000):
        X = [_rf(rng, atoms, 1) for _ in range(rng.choice([0, 1]))]
        Q = _random_question(rng, atoms, binary=True)
        Q1 = _random_question(rng, atoms, binary=False)
        open_under_X = all(not entails(X, a).holds for a in Q.answers)
        expected = erotetically_implies(Q, X, Q1, regular=True).holds and open_under_X
        assert strongly_implies(Q, X, Q1).holds == expected
