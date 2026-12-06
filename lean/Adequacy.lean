/-
  B1(b) — parametric soundness and completeness (Theorem 3.1, base-independent).

  The erotetic *relations* `E`, `Im`, `Imˢ` are semantic — defined from a
  multiple-conclusion consequence `C.Ent` (an `MC`).  The erotetic *calculus*
  `SEI` is syntactic — its rules `(⇒)`, `(⇒ˢ)`, evocation have, as premises,
  derivability judgements `Drv Γ Δ` of a base proof system `G`.  B1(b) is the
  claim that `SEI` captures the relations *exactly when* the base `G` captures
  `C.Ent`:

      (∀ Γ Δ, Drv Γ Δ ↔ C.Ent Γ Δ)  ⟹  (SEI ⊢ X;Q⇒Q1  ↔  Im/Imˢ/E …).

  So inferential erotetic logic imposes **no proof-theoretic obligation beyond
  the base**: the adequacy of `SEI` reduces, with nothing to spare, to the
  adequacy of `G` for `⊢mc`.  The argument is the §6.1 clause structure swapped
  pointwise (`Drv ↔ Ent`) and then bridged from the rule's `dQ∖{a}` (`rem`) form
  to the relations' subset form by **B1(a)** (the subset lemma) — no property of
  the base beyond soundness/completeness, and no classical logic, is used.

  The converse direction of the biconditional ("if `SEI` is adequate then so is
  `G`") is base-relative — it needs the base rich enough to realise an arbitrary
  sequent as a rule premise — and is left to the prose of §8.2; the lifting below
  is the substantive half.  The *certificate* form of the rules and the role of
  compactness (B1(b)'s side remarks) are likewise prose: under soundness and
  completeness the defeater premise `¬ Drv X (dQ∖{a})` is, contrapositively, the
  refutation/countermodel property of `G`.
-/
import Erotetic.Necessity

namespace Erotetic.Parametric

variable {D : Type} [DecidableEq D]

/-- A base proof system `Drv` is **sound and complete** for the semantic
    consequence `C.Ent`: derivability and consequence coincide on every sequent.
    (`G ⊢ (Γ⇒Δ) ⟺ Γ ⊢mc Δ`.) -/
def SoundComplete (Drv : List D → List D → Prop) (C : MC D) : Prop :=
  ∀ Γ Δ, Drv Γ Δ ↔ C.Ent Γ Δ

omit [DecidableEq D] in
/-- The consequence relation is sound and complete for *itself*, so the
    hypothesis of B1(b) is always satisfiable and the lifting is non-vacuous. -/
theorem soundComplete_self (C : MC D) : SoundComplete C.Ent C := fun _ _ => Iff.rfl

/-! ### The `SEI` calculus over a base derivability relation

  These are the §3 rules read off a bare base `Drv` (the `dQ∖{a}` = `rem` form
  in which the rule is literally stated). -/

/-- `SEI ⊢ X ; Q ⇒ Q1` — the full erotetic rule `(⇒)`. -/
def ImSEI (Drv : List D → List D → Prop) (X dQ dQ1 : List D) : Prop :=
  (∀ a ∈ dQ, Drv (a :: X) dQ1) ∧
  (∀ b ∈ dQ1, ∃ a ∈ dQ, Drv (b :: X) (rem a dQ))

/-- `SEI ⊢ X ; Q ⇒ˢ Q1` — the strong erotetic rule `(⇒ˢ)` (adds the defeater
    premise I3). -/
def StrongSEI (Drv : List D → List D → Prop) (X dQ dQ1 : List D) : Prop :=
  ImSEI Drv X dQ dQ1 ∧ (∀ a ∈ dQ, ¬ Drv X (rem a dQ))

/-- `SEI ⊢ X ; ⇒ Q` — the evocation rule. -/
def ESEI (Drv : List D → List D → Prop) (X dQ : List D) : Prop :=
  Drv X dQ ∧ (∀ a ∈ dQ, ¬ Drv X [a])

/-! ### The lifting -/

/-- Swapping a sound-and-complete base for the consequence it captures leaves the
    `(⇒)` judgement unchanged (the pointwise `Drv ↔ Ent` swap). -/
theorem imSEI_sound_complete {Drv : List D → List D → Prop} {C : MC D}
    (hSC : SoundComplete Drv C) (X dQ dQ1 : List D) :
    ImSEI Drv X dQ dQ1 ↔ ImSEI C.Ent X dQ dQ1 := by
  unfold ImSEI
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ha => (hSC _ _).mp (h1 a ha), fun b hb => ?_⟩
    obtain ⟨a, ha, hd⟩ := h2 b hb
    exact ⟨a, ha, (hSC _ _).mp hd⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ha => (hSC _ _).mpr (h1 a ha), fun b hb => ?_⟩
    obtain ⟨a, ha, hd⟩ := h2 b hb
    exact ⟨a, ha, (hSC _ _).mpr hd⟩

/-- The rule's `dQ∖{a}` backward premise is the relation's subset clause — this
    is **B1(a)** (the subset lemma) doing the syntactic-to-semantic bridge. -/
theorem imSEI_cent_iff_EI (C : MC D) (X dQ dQ1 : List D)
    (hnd : dQ.Nodup) (hlen : 2 ≤ dQ.length) :
    ImSEI C.Ent X dQ dQ1 ↔ EI C X dQ dQ1 := by
  unfold ImSEI EI
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun b hb => (subset_lemma C (b :: X) dQ hnd hlen).mpr (h2 b hb)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun b hb => (subset_lemma C (b :: X) dQ hnd hlen).mp (h2 b hb)⟩

/-- **B1(b) for `Im`.**  If the base is sound and complete for `C.Ent`, the
    full erotetic rule `(⇒)` captures the relation `Im`. -/
theorem imSEI_iff_EI {Drv : List D → List D → Prop} {C : MC D}
    (hSC : SoundComplete Drv C) (X dQ dQ1 : List D)
    (hnd : dQ.Nodup) (hlen : 2 ≤ dQ.length) :
    ImSEI Drv X dQ dQ1 ↔ EI C X dQ dQ1 :=
  (imSEI_sound_complete hSC X dQ dQ1).trans (imSEI_cent_iff_EI C X dQ dQ1 hnd hlen)

/-- **B1(b) for `Imˢ` (Theorem 3.1, base-independent).**  If the base proof
    system is sound and complete for `C.Ent`, the strong erotetic rule `(⇒ˢ)`
    captures the relation `Imˢ` exactly.  The forward clause swaps `Drv` for
    `Ent`, the backward clause uses the subset lemma (B1(a)), and the defeater
    premise uses the strong-clause characterisation (also B1(a)). -/
theorem strongSEI_iff_StrongEI {Drv : List D → List D → Prop} {C : MC D}
    (hSC : SoundComplete Drv C) (X dQ dQ1 : List D)
    (hnd : dQ.Nodup) (hlen : 2 ≤ dQ.length) :
    StrongSEI Drv X dQ dQ1 ↔ StrongEI C X dQ dQ1 := by
  unfold StrongSEI StrongEI
  constructor
  · rintro ⟨hIm, hI3⟩
    refine ⟨(imSEI_iff_EI hSC X dQ dQ1 hnd hlen).mp hIm, ?_⟩
    rw [strong_clause_iff C X dQ hnd hlen]
    exact fun a ha hc => hI3 a ha ((hSC _ _).mpr hc)
  · rintro ⟨hEI, hI3⟩
    refine ⟨(imSEI_iff_EI hSC X dQ dQ1 hnd hlen).mpr hEI, ?_⟩
    rw [strong_clause_iff C X dQ hnd hlen] at hI3
    exact fun a ha hd => hI3 a ha ((hSC _ _).mp hd)

omit [DecidableEq D] in
/-- **B1(b) for evocation.**  Needs no subset lemma (E1/E2 are direct), hence no
    `Nodup`/length hypothesis: the evocation rule captures `E` over any sound and
    complete base. -/
theorem eSEI_iff_Evokes {Drv : List D → List D → Prop} {C : MC D}
    (hSC : SoundComplete Drv C) (X dQ : List D) :
    ESEI Drv X dQ ↔ Evokes C X dQ := by
  unfold ESEI Evokes
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(hSC _ _).mp h1, fun a ha hc => h2 a ha ((hSC _ _).mpr hc)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(hSC _ _).mpr h1, fun a ha hd => h2 a ha ((hSC _ _).mp hd)⟩

/-- Non-vacuity / internal form: at `Drv := C.Ent` the strong rule's `rem`-form
    judgement is the semantic relation `Imˢ` — Theorem 3.1 read entirely inside
    the consequence relation. -/
theorem strongSEI_cent_iff_StrongEI (C : MC D) (X dQ dQ1 : List D)
    (hnd : dQ.Nodup) (hlen : 2 ≤ dQ.length) :
    StrongSEI C.Ent X dQ dQ1 ↔ StrongEI C X dQ dQ1 :=
  strongSEI_iff_StrongEI (soundComplete_self C) X dQ dQ1 hnd hlen

end Erotetic.Parametric
