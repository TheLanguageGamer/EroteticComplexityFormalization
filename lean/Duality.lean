/-
  Proposition 2.3 — entailment as validity and as satisfiability.

  The whole classification rests on reading the base check `X ⊨mc Y` as a single
  validity (`coNP`/`Σ⁰₁`) test and its negation as a single satisfiability
  (`NP`/`Π⁰₁`) test.  Here is the semantic content of that reading, machine-checked:

      X ⊨mc Y  ↔  ⊨ (⋀X → ⋁Y)              (a validity check)
               ↔  ¬ sat (⋀X ∧ ⋀_{y∈Y} ¬y)   (an unsatisfiability check)

  This is what lets every erotetic relation be written as a Boolean combination of
  *single-formula* validity/satisfiability tests — the form the reductions and the
  transfer theorem manipulate.
-/
import Erotetic.Core

namespace Erotetic

open Formula

/-- Conjunction of a list of formulas (empty ↦ `⊤`). -/
def conjList {V} : List (Formula V) → Formula V
  | []     => .tru
  | a :: l => .conj a (conjList l)

/-- Disjunction of a list of formulas (empty ↦ `⊥`). -/
def disjList {V} : List (Formula V) → Formula V
  | []     => .fls
  | a :: l => .disj a (disjList l)

theorem eval_conjList {V} (v : V → Bool) :
    ∀ Z : List (Formula V), eval v (conjList Z) = true ↔ satisfies v Z := by
  intro Z
  induction Z with
  | nil =>
      constructor
      · intro _ x hx; simp at hx
      · intro _; rfl
  | cons a l ih =>
      constructor
      · intro h x hx
        simp only [conjList, eval, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h.1
        · exact ih.mp h.2 x hx
      · intro h
        simp only [conjList, eval, Bool.and_eq_true]
        exact ⟨h a (List.mem_cons.mpr (Or.inl rfl)),
               ih.mpr (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))⟩

theorem eval_disjList {V} (v : V → Bool) :
    ∀ Y : List (Formula V), eval v (disjList Y) = true ↔ ∃ y ∈ Y, eval v y = true := by
  intro Y
  induction Y with
  | nil =>
      constructor
      · intro h; simp [disjList, eval] at h
      · rintro ⟨y, hy, _⟩; simp at hy
  | cons a l ih =>
      simp only [disjList, eval, Bool.or_eq_true]
      rw [ih]
      constructor
      · rintro (ha | ⟨y, hy, hey⟩)
        · exact ⟨a, List.mem_cons.mpr (Or.inl rfl), ha⟩
        · exact ⟨y, List.mem_cons.mpr (Or.inr hy), hey⟩
      · rintro ⟨y, hy, hey⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inl hey
        · exact Or.inr ⟨y, hy, hey⟩

/-- A fresh-atom-free Bool fact: `!b || c` is `(b → c)`. -/
theorem bimp_true (b c : Bool) : (!b || c) = true ↔ (b = true → c = true) := by
  cases b <;> cases c <;> decide

theorem eval_neg_true {V} (v : V → Bool) (y : Formula V) :
    eval v (neg y) = true ↔ eval v y = false := by
  simp only [eval]; cases eval v y <;> decide

theorem satisfies_map_neg {V} (v : V → Bool) (Y : List (Formula V)) :
    satisfies v (Y.map neg) ↔ ∀ y ∈ Y, eval v y = false := by
  constructor
  · intro h y hy
    exact (eval_neg_true v y).mp (h (neg y) (List.mem_map.mpr ⟨y, hy, rfl⟩))
  · intro h z hz
    rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
    exact (eval_neg_true v y).mpr (h y hy)

/-- **Proposition 2.3 (validity form).**  `X ⊨mc Y` iff `⋀X → ⋁Y` is valid. -/
theorem mcEntails_iff_valid {V} (Z Y : List (Formula V)) :
    mcEntails Z Y ↔ valid (impl (conjList Z) (disjList Y)) := by
  unfold mcEntails valid
  constructor
  · intro h v
    simp only [eval]
    rw [bimp_true]
    intro hZ
    rw [eval_disjList]
    exact h v ((eval_conjList v Z).mp hZ)
  · intro h v hsat
    have hv := h v
    simp only [eval] at hv
    rw [bimp_true] at hv
    rw [← eval_disjList]
    exact hv ((eval_conjList v Z).mpr hsat)

/-- **Proposition 2.3 (satisfiability form).**  `X ⊨mc Y` iff the single formula
    `⋀X ∧ ⋀_{y∈Y} ¬y` is unsatisfiable — the dual, NP-side reading. -/
theorem mcEntails_iff_unsat {V} (Z Y : List (Formula V)) :
    mcEntails Z Y ↔ ¬ sat (conj (conjList Z) (conjList (Y.map neg))) := by
  have key : sat (conj (conjList Z) (conjList (Y.map neg)))
      ↔ ∃ v, satisfies v Z ∧ ∀ y ∈ Y, eval v y = false := by
    unfold sat
    constructor
    · rintro ⟨v, hv⟩
      simp only [eval, Bool.and_eq_true] at hv
      exact ⟨v, (eval_conjList v Z).mp hv.1,
        (satisfies_map_neg v Y).mp ((eval_conjList v (Y.map neg)).mp hv.2)⟩
    · rintro ⟨v, hZ, hY⟩
      refine ⟨v, ?_⟩
      simp only [eval, Bool.and_eq_true]
      exact ⟨(eval_conjList v Z).mpr hZ,
        (eval_conjList v (Y.map neg)).mpr ((satisfies_map_neg v Y).mpr hY)⟩
  rw [key]
  unfold mcEntails
  constructor
  · rintro h ⟨v, hZ, hY⟩
    obtain ⟨y, hy, hey⟩ := h v hZ
    rw [hY y hy] at hey
    exact absurd hey (by decide)
  · intro h v hZ
    rcases Classical.em (∃ y ∈ Y, eval v y = true) with hex | hnex
    · exact hex
    · exact absurd ⟨v, hZ, fun y hy => by
        cases hb : eval v y with
        | true => exact absurd ⟨y, hy, hb⟩ hnex
        | false => rfl⟩ h

end Erotetic
