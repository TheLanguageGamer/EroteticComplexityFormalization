"""First-order evocation over a finite domain, by grounding (docs §6.4)."""

from erotetic.firstorder import (
    Exists,
    FOConst,
    FOOr,
    FOVar,
    Forall,
    fo_erotetically_implies,
    fo_evokes,
    free_vars,
    ground,
    ground_sentence,
    pred,
)
from erotetic.formula import And, Or, Var
from erotetic.iel import strongly_implies
from erotetic.question import Question


def test_grounding_expands_quantifiers_and_names_atoms():
    dom = ["0", "1"]
    # ∀x P(x)  ↦  P(0) ∧ P(1)
    assert ground(Forall("x", pred("P", FOVar("x"))), dom) == And(
        Var("P(0)"), Var("P(1)")
    )
    # ∃x P(x)  ↦  P(0) ∨ P(1)
    assert ground(Exists("x", pred("P", FOVar("x"))), dom) == Or(
        Var("P(0)"), Var("P(1)")
    )
    # binary atom naming, and 0-ary atoms collapse to a propositional variable.
    assert ground(pred("R", FOConst("0"), FOConst("1")), dom) == Var("R(0,1)")
    assert ground(pred("d"), dom) == Var("d")


def test_free_vars_and_sentence_check():
    open_atom = pred("P", FOVar("x"))
    assert free_vars(open_atom) == frozenset({"x"})
    assert free_vars(Forall("x", open_atom)) == frozenset()
    # grounding a non-sentence is rejected.
    try:
        ground_sentence(open_atom, ["0"])
    except ValueError:
        pass
    else:  # pragma: no cover - the call must raise
        raise AssertionError("expected ValueError for a free variable")


def test_finite_domain_evocation_holds():
    # X = ∃x P(x) over {0,1} grounds to P(0)∨P(1), which evokes ?{P(0), P(1)}:
    # E1 holds (someone is P) and E2 holds (neither answer is settled).
    dom = ["0", "1"]
    X = [Exists("x", pred("P", FOVar("x")))]
    answers = [pred("P", FOConst("0")), pred("P", FOConst("1"))]
    assert fo_evokes(X, answers, dom).holds


def test_finite_domain_evocation_fails_when_already_answered():
    # X = P(0) settles the answer P(0); openness (E2) fails, so no evocation.
    dom = ["0", "1"]
    X = [pred("P", FOConst("0"))]
    answers = [pred("P", FOConst("0")), pred("P", FOConst("1"))]
    assert not fo_evokes(X, answers, dom).holds


def test_evocation_is_domain_sensitive():
    # The same instance is evoked over {0,1} but not over {0,1,2}: the new
    # element 2 is an unseen witness for ∃x P(x) that satisfies no listed answer,
    # so soundness (E1) breaks.  Finite-model consequence depends on the domain.
    X = [Exists("x", pred("P", FOVar("x")))]
    answers = [pred("P", FOConst("0")), pred("P", FOConst("1"))]
    assert fo_evokes(X, answers, ["0", "1"]).holds
    assert not fo_evokes(X, answers, ["0", "1", "2"]).holds


def test_quantified_disjunction_evocation():
    # X = ∀x (P(x) ∨ Q(x)) over {0} grounds to P(0)∨Q(0); it evokes ?{P(0),Q(0)}
    # (E1: one disjunct holds; E2: neither is settled), but not ?{P(0), Q(1)},
    # whose disjunction P(0)∨Q(1) is not entailed (E1 fails: take P(0),Q(0),Q(1)
    # all false but, say, only Q(0) true — X holds, neither answer does).
    dom = ["0", "1"]
    X = [Forall("x", FOOr(pred("P", FOVar("x")), pred("Q", FOVar("x"))))]
    assert fo_evokes(
        X, [pred("P", FOConst("0")), pred("Q", FOConst("0"))], dom
    ).holds
    assert not fo_evokes(
        X, [pred("P", FOConst("0")), pred("Q", FOConst("1"))], dom
    ).holds


def test_strong_ei_wrapper_matches_grounding():
    # The strong-EI wrapper agrees with grounding the instance by hand.
    dom = ["0"]
    asking = [pred("A"), pred("B")]
    ctx = [pred("C")]
    implied = [pred("A"), pred("B")]
    res = fo_erotetically_implies(asking, ctx, implied, dom, strong=True)
    gq = Question([ground_sentence(a, dom) for a in asking])
    gx = [ground_sentence(f, dom) for f in ctx]
    gq1 = Question([ground_sentence(a, dom) for a in implied])
    assert res.holds == strongly_implies(gq, gx, gq1).holds
