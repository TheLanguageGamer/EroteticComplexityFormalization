/-
  D1 — an inquisitive-semantics characterisation of the erotetic relations.

  In inquisitive semantics the basic objects are *information states* (sets of
  worlds).  A declarative `φ` is **supported** by a state `s` iff `s ⊆ |φ|` (every
  world makes it true), and a question `?dQ` — the inquisitive disjunction of its
  answers — is **resolved** by `s` iff `s ⊆ |A|` for some answer `A` (the state
  settles which answer holds).  The **presupposition** of `?dQ` is the classical
  disjunction `⋁dQ`, i.e. the union `⋃|A|` of the answers' truth sets.

  We take worlds to be valuations and the information state of a premise set `X`
  to be its models `info X = {v : v ⊨ X}`.  Then two exact correspondences hold:

  * **Evocation is a sound but open issue** (`evokes_iff_open_issue`):
    `E(X,Q) ↔ info X` supports the presupposition of `Q` yet does not resolve `Q`.
    For the polar question (`evokes_whether_iff`) this is just "`X` leaves `φ`
    undecided", upgrading the `whether(…)` toehold to a theorem.

  * **Erotetic implication is inquisitive dependency** (`inqEntails_iff`): the
    question-entailment "every substate of `info X` that resolves `Q1` resolves
    `Q`" is exactly the backward clause of *regular* erotetic implication
    `∀ B∈dQ1, ∃ A∈dQ, X∪{B} ⊨ A` — `Q` is dependent on `Q1` given `X`.

  Self-contained (Core only); no Mathlib, no classical choice.
-/
import Erotetic.Core

namespace Erotetic

variable {V : Type}

/-- An information **state**: a set of valuations (those held possible). -/
def State (V : Type) : Type := (V → Bool) → Prop

/-- The information state determined by the declaratives `X`: its models. -/
def info (X : List (Formula V)) : State V := fun v => satisfies v X

/-- Flat **support** of a declarative: `s ⊆ |φ|`. -/
def Supports (s : State V) (φ : Formula V) : Prop := ∀ v, s v → eval v φ = true

/-- `s` **resolves** the question `?dQ` (the inquisitive disjunction `⊔dQ`): it
    lies within some answer's truth set. -/
def Resolves (s : State V) (dQ : List (Formula V)) : Prop := ∃ a ∈ dQ, Supports s a

/-- `s` supports the **presupposition** of `?dQ` (the classical disjunction
    `⋁dQ`): every world in `s` satisfies some answer. -/
def SupportsPre (s : State V) (dQ : List (Formula V)) : Prop :=
  ∀ v, s v → ∃ a ∈ dQ, eval v a = true

/-! ### The inquisitive primitives are the IEL entailments -/

theorem supports_info (X : List (Formula V)) (a : Formula V) :
    Supports (info X) a ↔ entails X a := Iff.rfl

theorem supportsPre_info (X dQ : List (Formula V)) :
    SupportsPre (info X) dQ ↔ mcEntails X dQ := Iff.rfl

theorem resolves_info (X dQ : List (Formula V)) :
    Resolves (info X) dQ ↔ ∃ a ∈ dQ, entails X a := Iff.rfl

/-! ### Evocation: a sound but open issue -/

/-- **D1, evocation.**  `X` evokes `Q` iff the information state of `X` supports
    the *presupposition* of `Q` (the issue is truthful/aroused) but does not
    *resolve* `Q` (the issue is open).  The clauses E1, E2 of evocation are
    exactly inquisitive presupposition-support and non-resolution. -/
theorem evokes_iff_open_issue (X dQ : List (Formula V)) :
    Evokes X dQ ↔ SupportsPre (info X) dQ ∧ ¬ Resolves (info X) dQ := by
  rw [supportsPre_info, resolves_info]
  unfold Evokes
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun ⟨a, ha, hea⟩ => h2 a ha hea⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a ha hea => h2 ⟨a, ha, hea⟩⟩

/-- **D1, polar case.**  The polar question `?whether φ = ?{φ, ¬φ}` has a trivial
    presupposition (`φ ∨ ¬φ`), so evocation reduces to openness: `X` evokes
    `?whether φ` iff `X` decides neither `φ` nor `¬φ`. -/
theorem evokes_whether_iff (X : List (Formula V)) (φ : Formula V) :
    Evokes X [φ, Formula.neg φ] ↔ ¬ entails X φ ∧ ¬ entails X (Formula.neg φ) := by
  unfold Evokes
  constructor
  · rintro ⟨_, h2⟩
    exact ⟨h2 φ (List.mem_cons.mpr (Or.inl rfl)),
      h2 (Formula.neg φ) (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun v _ => ?_, fun a ha => ?_⟩
    · cases hv : eval v φ with
      | true => exact ⟨φ, List.mem_cons.mpr (Or.inl rfl), hv⟩
      | false =>
          exact ⟨Formula.neg φ,
            List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))), by simp [eval, hv]⟩
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact h1
      · rcases List.mem_cons.mp ha' with rfl | hc
        · exact h2
        · simp at hc

/-! ### Erotetic implication: inquisitive dependency -/

/-- Inquisitive **question-entailment** relative to `X`: every substate of the
    information of `X` that resolves `Q1` also resolves `Q`.  Resolving `Q1`
    resolves `Q` — the dependency of `Q` on `Q1`. -/
def InqEntails (X dQ1 dQ : List (Formula V)) : Prop :=
  ∀ s : State V, (∀ v, s v → satisfies v X) → Resolves s dQ1 → Resolves s dQ

/-- **D1, dependency.**  Inquisitive question-entailment is exactly the backward
    clause of *regular* erotetic implication: `Q` depends on `Q1` given `X` iff
    every answer of `Q1` (with `X`) entails an answer of `Q`. -/
theorem inqEntails_iff (X dQ1 dQ : List (Formula V)) :
    InqEntails X dQ1 dQ ↔ ∀ b ∈ dQ1, ∃ a ∈ dQ, entails (b :: X) a := by
  constructor
  · intro h b hb
    obtain ⟨a, ha, hsa⟩ :=
      h (fun v => satisfies v X ∧ eval v b = true) (fun _ hv => hv.1)
        ⟨b, hb, fun _ hv => hv.2⟩
    refine ⟨a, ha, fun v hbX => hsa v ⟨fun x hx => hbX x (List.mem_cons.mpr (Or.inr hx)),
      hbX b (List.mem_cons.mpr (Or.inl rfl))⟩⟩
  · intro h s hsX hres
    obtain ⟨b, hb, hsb⟩ := hres
    obtain ⟨a, ha, hba⟩ := h b hb
    refine ⟨a, ha, fun v hsv => hba v (fun x hx => ?_)⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hsb v hsv
    · exact hsX v hsv x hx'

end Erotetic
