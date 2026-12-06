/-
  B1(c) — the decidability floor of the parametric complexity transfer.

  §6.5 of the report states B1(c): if deciding the base consequence `⊢mc` lies in
  a class `C` closed under polynomial Boolean combinations, then `Im, Imʳ ∈ C`
  while `E, Imˢ ∈ C ∧ co-C` — one Boolean-hierarchy level up.  The genuinely
  *complexity*-theoretic content (coNP, NEXPTIME, the arithmetical hierarchy) is
  out of scope for a Mathlib-free core; but the **constructive floor** — the
  instance `C = decidable`, a class trivially closed under Boolean combinations —
  is machine-checkable, and it exhibits the decisive role of **B1(a)**.

  A decidable base consequence makes the *rule-form* judgements `ESEI`, `ImSEI`,
  `StrongSEI` decidable (each is a bounded Boolean combination of base checks),
  and hence — via B1(b) and the subset lemma (B1(a)) — the *semantic* relations
  `Evokes`, `EI`, `StrongEI` decidable.  The subset lemma is exactly what makes
  the latter decidable: the proper-subset quantifier `∃ Y ⊊ dQ` / `∀ Y ⊊ dQ` of
  `EI` / `StrongEI` ranges over exponentially many subsets, and B1(a) collapses it
  to the `|dQ|`-fold `rem` search the instances below actually compute.
-/
import Erotetic.Adequacy

namespace Erotetic.Parametric

variable {D : Type} [DecidableEq D]

/-! ### Decidability of the rule-form judgements (bounded Boolean combinations) -/

/-- The evocation rule is decidable from a decidable base. -/
instance ESEI.decidable {Drv : List D → List D → Prop} [DecidableRel Drv]
    (X dQ : List D) : Decidable (ESEI Drv X dQ) := by
  unfold ESEI; infer_instance

/-- The full erotetic rule `(⇒)` is decidable from a decidable base. -/
instance ImSEI.decidable {Drv : List D → List D → Prop} [DecidableRel Drv]
    (X dQ dQ1 : List D) : Decidable (ImSEI Drv X dQ dQ1) := by
  unfold ImSEI; infer_instance

/-- The strong erotetic rule `(⇒ˢ)` is decidable from a decidable base. -/
instance StrongSEI.decidable {Drv : List D → List D → Prop} [DecidableRel Drv]
    (X dQ dQ1 : List D) : Decidable (StrongSEI Drv X dQ dQ1) := by
  unfold StrongSEI; infer_instance

/-! ### Transfer to the semantic relations (via B1(a) and B1(b))

  Decidability of the base consequence transfers to the erotetic *relations*.
  For `Evokes` this is direct; for `EI`/`StrongEI` it is only possible because
  B1(a) reduces the proper-subset quantifier to the `rem` form — the rule-form
  judgement, which is decidable, *is* the relation (B1(b)). -/

/-- **Decidability transfers from the base to evocation.**  No question
    well-formedness is needed (E1/E2 are direct). -/
instance Evokes.decidable {C : MC D} [DecidableRel C.Ent] (X dQ : List D) :
    Decidable (Evokes C X dQ) :=
  decidable_of_iff _ (eSEI_iff_Evokes (soundComplete_self C) X dQ)

/-- **Decidability transfers to `Im`** — but only via B1(a): the proper-subset
    backward clause becomes the decidable `rem` form.  Needs `dQ` a question. -/
def EI.decidable {C : MC D} [DecidableRel C.Ent] {X dQ dQ1 : List D}
    (hnd : dQ.Nodup) (hlen : 2 ≤ dQ.length) : Decidable (EI C X dQ dQ1) :=
  decidable_of_iff _ (imSEI_iff_EI (soundComplete_self C) X dQ dQ1 hnd hlen)

/-- **Decidability transfers to `Imˢ`** — via B1(a) (backward clause *and*
    defeater clause) and B1(b).  Needs `dQ` a question. -/
def StrongEI.decidable {C : MC D} [DecidableRel C.Ent] {X dQ dQ1 : List D}
    (hnd : dQ.Nodup) (hlen : 2 ≤ dQ.length) : Decidable (StrongEI C X dQ dQ1) :=
  decidable_of_iff _ (strongSEI_iff_StrongEI (soundComplete_self C) X dQ dQ1 hnd hlen)

/-! ### Demonstration on the concrete three-point base

  The generic instance subsumes the bespoke `decide` of `Necessity`: over the
  decidable base `C3`, evocation is settled by `decide` through the transfer. -/

instance : DecidableRel C3.Ent := fun _ _ => inferInstance

example : Evokes C3 [] Pw := by decide

end Erotetic.Parametric
