/-
  B1 — Parametric metatheorem.

  The subset lemma (Lemma 2.1) and the boundary theorems (Props 5.1, 5.2) do not
  use anything specific to classical propositional logic: they need only that the
  multiple-conclusion consequence relation is **monotone in its conclusion set**.
  We abstract the declarative base to an arbitrary such relation `C` and re-prove
  them parametrically; classical propositional logic (`Core`) is the instance
  `cplMC`.  This mechanizes clause (a) of B1 in §8.2 of the report and shows the
  boundary theorems are base-independent.
-/
import Erotetic.Core

namespace Erotetic.Parametric

/-- An abstract multiple-conclusion consequence relation, monotone in the
    conclusion list — the only property the results below require. -/
structure MC (D : Type) where
  Ent : List D → List D → Prop
  mono : ∀ {Z Y Y' : List D}, Ent Z Y → (∀ y ∈ Y, y ∈ Y') → Ent Z Y'

variable {D : Type} [DecidableEq D]

/-- `Y` is a non-empty proper subset of `dQ`. -/
def ProperSub (Y dQ : List D) : Prop :=
  Y ≠ [] ∧ (∀ y ∈ Y, y ∈ dQ) ∧ (∃ a ∈ dQ, a ∉ Y)

/-- Delete every occurrence of `a` from `l`. -/
def rem (a : D) (l : List D) : List D := l.filter (fun x => decide (x ≠ a))

theorem mem_rem {a y : D} {l : List D} : y ∈ rem a l ↔ y ∈ l ∧ y ≠ a := by
  unfold rem; rw [List.mem_filter]
  constructor
  · rintro ⟨hl, hd⟩; exact ⟨hl, by simpa using hd⟩
  · rintro ⟨hl, hne⟩; exact ⟨hl, by simpa using hne⟩

theorem not_mem_rem_self (a : D) (l : List D) : a ∉ rem a l := by
  intro h; rw [mem_rem] at h; exact h.2 rfl

theorem mem_of_mem_rem {a y : D} {l : List D} (h : y ∈ rem a l) : y ∈ l :=
  (mem_rem.mp h).1

theorem mem_rem_of_ne {a y : D} {l : List D} (hne : y ≠ a) (hl : y ∈ l) : y ∈ rem a l :=
  mem_rem.mpr ⟨hl, hne⟩

theorem exists_ne {dQ : List D} (a : D) (hnd : dQ.Nodup) (hlen : 2 ≤ dQ.length) :
    ∃ b, b ∈ dQ ∧ b ≠ a := by
  rcases dQ with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp only [List.length_nil] at hlen; omega
  · simp only [List.length_cons, List.length_nil] at hlen; omega
  · rw [List.nodup_cons] at hnd
    have hxy : x ≠ y := fun h => hnd.1 (by rw [h]; exact List.mem_cons_self)
    by_cases hax : x = a
    · exact ⟨y, by simp, fun h => hxy (hax.trans h.symm)⟩
    · exact ⟨x, List.mem_cons_self, hax⟩

theorem rem_ne_nil {dQ : List D} (a : D) (hnd : dQ.Nodup) (hlen : 2 ≤ dQ.length) :
    rem a dQ ≠ [] := by
  obtain ⟨b, hb, hbne⟩ := exists_ne a hnd hlen
  intro hnil
  have hmem : b ∈ rem a dQ := mem_rem_of_ne hbne hb
  rw [hnil] at hmem; simp at hmem

omit [DecidableEq D] in
theorem mem_pair {a b y : D} : y ∈ [a, b] ↔ y = a ∨ y = b := by simp [List.mem_cons]

omit [DecidableEq D] in
theorem exists_mem_pair {a b : D} (P : D → Prop) : (∃ c ∈ [a, b], P c) ↔ P a ∨ P b := by
  constructor
  · rintro ⟨c, hc, hpc⟩; rw [mem_pair] at hc; rcases hc with rfl | rfl
    · exact Or.inl hpc
    · exact Or.inr hpc
  · rintro (h | h)
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, by simp, h⟩

variable (C : MC D)

/-- **B1(a).** The subset lemma over any monotone consequence relation `C`. -/
theorem subset_lemma (Z dQ : List D) (hnd : dQ.Nodup) (hlen : 2 ≤ dQ.length) :
    (∃ Y, ProperSub Y dQ ∧ C.Ent Z Y) ↔ (∃ a, a ∈ dQ ∧ C.Ent Z (rem a dQ)) := by
  constructor
  · rintro ⟨Y, ⟨_, hsub, a, ha, hanY⟩, hmc⟩
    refine ⟨a, ha, ?_⟩
    apply C.mono hmc
    intro y hy
    exact mem_rem_of_ne (fun h => hanY (h ▸ hy)) (hsub y hy)
  · rintro ⟨a, ha, hmc⟩
    exact ⟨rem a dQ, ⟨rem_ne_nil a hnd hlen, fun y hy => mem_of_mem_rem hy,
            a, ha, not_mem_rem_self a dQ⟩, hmc⟩

/-! ### The erotetic relations over an abstract base -/

def Evokes (X dQ : List D) : Prop := C.Ent X dQ ∧ ∀ a ∈ dQ, ¬ C.Ent X [a]

def EI (X dQ dQ1 : List D) : Prop :=
  (∀ a ∈ dQ, C.Ent (a :: X) dQ1) ∧
  (∀ b ∈ dQ1, ∃ Y, ProperSub Y dQ ∧ C.Ent (b :: X) Y)

def RegEI (X dQ dQ1 : List D) : Prop :=
  (∀ a ∈ dQ, C.Ent (a :: X) dQ1) ∧
  (∀ b ∈ dQ1, ∃ c ∈ dQ, C.Ent (b :: X) [c])

def StrongEI (X dQ dQ1 : List D) : Prop :=
  EI C X dQ dQ1 ∧ (∀ Y, ProperSub Y dQ → ¬ C.Ent X Y)

/-- The strong defeater clause, parametric (corollary of the subset lemma). -/
theorem strong_clause_iff (X dQ : List D) (hnd : dQ.Nodup) (hlen : 2 ≤ dQ.length) :
    (∀ Y, ProperSub Y dQ → ¬ C.Ent X Y) ↔ (∀ a ∈ dQ, ¬ C.Ent X (rem a dQ)) := by
  have key := subset_lemma C X dQ hnd hlen
  constructor
  · intro h a ha hmc; obtain ⟨Y, hps, hY⟩ := key.mpr ⟨a, ha, hmc⟩; exact h Y hps hY
  · intro h Y hps hmc; obtain ⟨a, ha, hY⟩ := key.mp ⟨Y, hps, hmc⟩; exact h a ha hY

-- the boundary theorems use only `C` and its monotonicity, not `DecidableEq D`
omit [DecidableEq D]

theorem binary_backward (Z : List D) (a b : D) (hab : a ≠ b) :
    (∃ Y, ProperSub Y [a, b] ∧ C.Ent Z Y) ↔ (C.Ent Z [a] ∨ C.Ent Z [b]) := by
  constructor
  · rintro ⟨Y, ⟨_, hsub, c, hc, hcnY⟩, hmc⟩
    rw [mem_pair] at hc
    rcases hc with rfl | rfl
    · refine Or.inr (C.mono hmc ?_)
      intro y hy; rcases mem_pair.mp (hsub y hy) with rfl | rfl
      · exact absurd hy hcnY
      · simp
    · refine Or.inl (C.mono hmc ?_)
      intro y hy; rcases mem_pair.mp (hsub y hy) with rfl | rfl
      · simp
      · exact absurd hy hcnY
  · rintro (h | h)
    · exact ⟨[a], ⟨by simp, by intro y hy; simp at hy; subst hy; simp,
        b, by simp, by simp [hab.symm]⟩, h⟩
    · exact ⟨[b], ⟨by simp, by intro y hy; simp at hy; subst hy; simp,
        a, by simp, by simp [hab]⟩, h⟩

/-- **Proposition 5.1, parametric.** -/
theorem binary_full_eq_regular (X : List D) (a b : D) (dQ1 : List D) (hab : a ≠ b) :
    EI C X [a, b] dQ1 ↔ RegEI C X [a, b] dQ1 := by
  have hbw : ∀ b', (∃ Y, ProperSub Y [a, b] ∧ C.Ent (b' :: X) Y)
      ↔ (∃ c ∈ [a, b], C.Ent (b' :: X) [c]) := by
    intro b'
    rw [binary_backward C (b' :: X) a b hab]
    exact (exists_mem_pair (fun c => C.Ent (b' :: X) [c])).symm
  unfold EI RegEI
  constructor
  · rintro ⟨hf, hb⟩; exact ⟨hf, fun b' hb' => (hbw b').mp (hb b' hb')⟩
  · rintro ⟨hf, hb⟩; exact ⟨hf, fun b' hb' => (hbw b').mpr (hb b' hb')⟩

/-- **Proposition 5.2, parametric.** -/
theorem binary_strong (X : List D) (a b : D) (dQ1 : List D) (hab : a ≠ b) :
    StrongEI C X [a, b] dQ1 ↔ (RegEI C X [a, b] dQ1 ∧ ¬ C.Ent X [a] ∧ ¬ C.Ent X [b]) := by
  unfold StrongEI
  constructor
  · rintro ⟨hei, hdef⟩
    refine ⟨(binary_full_eq_regular C X a b dQ1 hab).mp hei, fun hea => ?_, fun heb => ?_⟩
    · obtain ⟨Y, hps, hmc⟩ := (binary_backward C X a b hab).mpr (Or.inl hea)
      exact hdef Y hps hmc
    · obtain ⟨Y, hps, hmc⟩ := (binary_backward C X a b hab).mpr (Or.inr heb)
      exact hdef Y hps hmc
  · rintro ⟨hreg, hna, hnb⟩
    refine ⟨(binary_full_eq_regular C X a b dQ1 hab).mpr hreg, fun Y hps hmc => ?_⟩
    rcases (binary_backward C X a b hab).mp ⟨Y, hps, hmc⟩ with h | h
    · exact hna h
    · exact hnb h

/-! ### Classical propositional logic is one such base -/

/-- The classical propositional multiple-conclusion relation as an `MC`. -/
def cplMC {V : Type} [DecidableEq V] : MC (Formula V) :=
  { Ent := mcEntails, mono := fun h hsub => mcEntails_mono h hsub }

/-- Instantiating the parametric subset lemma at `cplMC` recovers the classical
    subset lemma over `mcEntails`. -/
theorem subset_lemma_cpl {V} [DecidableEq V] (Z dQ : List (Formula V))
    (hnd : dQ.Nodup) (hlen : 2 ≤ dQ.length) :
    (∃ Y, ProperSub Y dQ ∧ mcEntails Z Y) ↔ (∃ a, a ∈ dQ ∧ mcEntails Z (rem a dQ)) :=
  subset_lemma cplMC Z dQ hnd hlen

end Erotetic.Parametric
