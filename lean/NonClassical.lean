/-
  B2 — Non-classical bases.

  Instantiating B1 to non-classical bases turns up a correction to the
  conjecture recorded in §8.2 of the report.  The conjecture was that the binary
  collapse `Im = Imʳ` (Prop. 5.1) fails over intuitionistic logic.  It does not:
  `binary_full_eq_regular` (B1) was proved using *only* monotonicity of the
  consequence relation in its conclusion set, and every intuitionistic /
  intermediate / modal multiple-conclusion consequence is monotone.  So the
  collapse is base-independent (`binary_collapse_base_independent`).

  The genuine non-classical phenomenon is instead at *evocation*, and it is
  controlled by the **disjunction property**: a base with the disjunction
  property evokes no question from the empty context
  (`no_evocation_from_empty`).  Classical logic lacks it
  (`cpl_not_disjunctionProperty`), so classically `?{x, ¬x}` is evoked from ∅;
  single-state ("world") bases have it (`modelMC_disjunctionProperty`), as does
  IPC (the disjunction property — a standard metatheorem, not formalized here).
-/
import Erotetic.Parametric

namespace Erotetic.Parametric

variable {D : Type}

/-- The **disjunction property** at the empty context: whenever ∅ multiple-
    conclusion-entails `Y`, it already entails a single member of `Y`. -/
def DisjunctionProperty (C : MC D) : Prop :=
  ∀ Y : List D, C.Ent [] Y → ∃ a ∈ Y, C.Ent [] [a]

/-- **B2, corrected core.**  A base with the disjunction property evokes *no*
    question from the empty context: there is no question-raising from no
    information.  (Uses neither monotonicity nor any finiteness of `dQ`.) -/
theorem no_evocation_from_empty (C : MC D) (hdp : DisjunctionProperty C)
    (dQ : List D) : ¬ Evokes C [] dQ := by
  intro hev
  unfold Evokes at hev
  obtain ⟨hsound, hopen⟩ := hev
  obtain ⟨a, ha, hEnt⟩ := hdp dQ hsound
  exact hopen a ha hEnt

/-- **B2, refutation of the conjecture.**  The binary collapse `Im = Imʳ`
    (Prop. 5.1) holds over *every* monotone base — in particular every
    intuitionistic / intermediate / modal multiple-conclusion consequence — so it
    does not fail intuitionistically. -/
theorem binary_collapse_base_independent (C : MC D)
    (X : List D) (a b : D) (dQ1 : List D) (hab : a ≠ b) :
    EI C X [a, b] dQ1 ↔ RegEI C X [a, b] dQ1 :=
  binary_full_eq_regular C X a b dQ1 hab

/-- Truth at a single state/"world" `frc` as a monotone consequence relation. -/
def modelMC (frc : D → Prop) : MC D :=
  { Ent := fun X Y => (∀ x ∈ X, frc x) → ∃ y ∈ Y, frc y
    mono := by
      intro Z Y Y' h hsub hZ
      obtain ⟨y, hy, hfy⟩ := h hZ
      exact ⟨y, hsub y hy, hfy⟩ }

/-- Every single-state base has the disjunction property (`∨`-truth is local).
    With `no_evocation_from_empty`, such a base evokes nothing from ∅ — a
    monotone base *with* the disjunction property, differing from the classical
    base below. -/
theorem modelMC_disjunctionProperty (frc : D → Prop) :
    DisjunctionProperty (modelMC frc) := by
  intro Y hY
  obtain ⟨y, hy, hfy⟩ := hY (by intro x hx; simp at hx)
  exact ⟨y, hy, fun _ => ⟨y, by simp, hfy⟩⟩

theorem modelMC_no_evocation (frc : D → Prop) (dQ : List D) :
    ¬ Evokes (modelMC frc) [] dQ :=
  no_evocation_from_empty _ (modelMC_disjunctionProperty frc) dQ

/-- The classical base does *not* have the disjunction property: `∅ ⊨mc {x, ¬x}`
    (excluded middle) but neither `x` nor `¬x` is entailed.  Hence classically a
    question such as `?{x, ¬x}` *is* evoked from the empty context — the contrast
    with disjunction-property bases. -/
theorem cpl_not_disjunctionProperty {V} [DecidableEq V] (x : V) :
    ¬ DisjunctionProperty (cplMC (V := V)) := by
  intro hdp
  have hEM : (cplMC (V := V)).Ent [] [Formula.var x, Formula.neg (Formula.var x)] := by
    intro v _
    cases hx : v x with
    | true => exact ⟨Formula.var x, by simp, by simp [eval, hx]⟩
    | false => exact ⟨Formula.neg (Formula.var x), by simp, by simp [eval, hx]⟩
  obtain ⟨a, ha, hEnt⟩ := hdp _ hEM
  rcases mem_pair.mp ha with rfl | rfl
  · obtain ⟨y, hy, hfy⟩ := hEnt (fun _ => false) (by intro z hz; simp at hz)
    rw [List.mem_singleton] at hy; subst hy; simp [eval] at hfy
  · obtain ⟨y, hy, hfy⟩ := hEnt (fun _ => true) (by intro z hz; simp at hz)
    rw [List.mem_singleton] at hy; subst hy; simp [eval] at hfy

end Erotetic.Parametric
