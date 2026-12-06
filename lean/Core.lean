/-
  Erotetic: a Lean 4 formalization of the semantic core of Inferential
  Erotetic Logic (propositional case).

  Self-contained (Lean core only, no Mathlib).  We formalize:

  * propositional formulas and their Boolean semantics;
  * single- and multiple-conclusion entailment, and monotonicity;
  * the subset lemma (Lemma 2.1 of the technical report);
  * the erotetic relations: evocation, erotetic implication, regular and
    strong erotetic implication;
  * the strong-EI defeater characterisation (a corollary of the subset lemma);
  * the binary boundary theorems (Propositions 5.1 and 5.2).

  See `docs/complexity-and-metatheory.md` for the prose statements and the
  surrounding results (complexity, calculus) which are verified in Python.
-/

namespace Erotetic

/-- Propositional formulas over a variable type `V`. -/
inductive Formula (V : Type) where
  | var  : V → Formula V
  | tru  : Formula V
  | fls  : Formula V
  | neg  : Formula V → Formula V
  | conj : Formula V → Formula V → Formula V
  | disj : Formula V → Formula V → Formula V
  | impl : Formula V → Formula V → Formula V
  | iff  : Formula V → Formula V → Formula V
deriving DecidableEq

/-- Boolean valuation semantics. -/
def eval {V : Type} (v : V → Bool) : Formula V → Bool
  | .var x    => v x
  | .tru      => true
  | .fls      => false
  | .neg p    => !(eval v p)
  | .conj p q => eval v p && eval v q
  | .disj p q => eval v p || eval v q
  | .impl p q => !(eval v p) || eval v q
  | .iff  p q => eval v p == eval v q

/-- A formula is satisfiable iff some valuation makes it true. -/
def sat {V} (p : Formula V) : Prop := ∃ v, eval v p = true

/-- A formula is valid iff every valuation makes it true. -/
def valid {V} (p : Formula V) : Prop := ∀ v, eval v p = true

/-- A valuation satisfies a list of declaratives. -/
def satisfies {V} (v : V → Bool) (Z : List (Formula V)) : Prop :=
  ∀ x ∈ Z, eval v x = true

/-- Single-conclusion entailment `Z ⊨ a`. -/
def entails {V} (Z : List (Formula V)) (a : Formula V) : Prop :=
  ∀ v, satisfies v Z → eval v a = true

/-- Multiple-conclusion entailment `Z ⊨mc Y`: every model of all of `Z`
    satisfies at least one member of `Y`. -/
def mcEntails {V} (Z Y : List (Formula V)) : Prop :=
  ∀ v, satisfies v Z → ∃ y ∈ Y, eval v y = true

/-- `⊨mc` is monotone in its conclusion list (in fact in conclusion *membership*). -/
theorem mcEntails_mono {V} {Z Y Y' : List (Formula V)}
    (h : mcEntails Z Y) (hsub : ∀ y ∈ Y, y ∈ Y') : mcEntails Z Y' := by
  intro v hv
  obtain ⟨y, hy, hey⟩ := h v hv
  exact ⟨y, hsub y hy, hey⟩

/-- A singleton multiple conclusion is single-conclusion entailment. -/
theorem mcEntails_singleton {V} (Z : List (Formula V)) (a : Formula V) :
    mcEntails Z [a] ↔ entails Z a := by
  constructor
  · intro h v hv
    obtain ⟨y, hy, hey⟩ := h v hv
    rw [List.mem_singleton] at hy
    exact hy ▸ hey
  · intro h v hv
    exact ⟨a, List.mem_singleton.mpr rfl, h v hv⟩

/-! ### Removing an answer

`rem a l` deletes every occurrence of `a` from `l`; on a `Nodup` list this is
the maximal proper subset `l ∖ {a}`. -/

/-- Delete every occurrence of `a` from `l`. -/
def rem {V} [DecidableEq V] (a : Formula V) (l : List (Formula V)) : List (Formula V) :=
  l.filter (fun x => decide (x ≠ a))

theorem mem_rem {V} [DecidableEq V] {a y : Formula V} {l : List (Formula V)} :
    y ∈ rem a l ↔ y ∈ l ∧ y ≠ a := by
  unfold rem
  rw [List.mem_filter]
  constructor
  · rintro ⟨hl, hd⟩; exact ⟨hl, by simpa using hd⟩
  · rintro ⟨hl, hne⟩; exact ⟨hl, by simpa using hne⟩

theorem not_mem_rem_self {V} [DecidableEq V] (a : Formula V) (l : List (Formula V)) :
    a ∉ rem a l := by
  intro h
  rw [mem_rem] at h
  exact h.2 rfl

theorem mem_of_mem_rem {V} [DecidableEq V] {a y : Formula V} {l : List (Formula V)}
    (h : y ∈ rem a l) : y ∈ l := (mem_rem.mp h).1

theorem mem_rem_of_ne {V} [DecidableEq V] {a y : Formula V} {l : List (Formula V)}
    (hne : y ≠ a) (hl : y ∈ l) : y ∈ rem a l := mem_rem.mpr ⟨hl, hne⟩

/-- A `Nodup` list of length ≥ 2 has a member distinct from any given `a`. -/
theorem exists_ne {V} [DecidableEq V] {dQ : List (Formula V)} (a : Formula V)
    (hnd : dQ.Nodup) (hlen : 2 ≤ dQ.length) : ∃ b, b ∈ dQ ∧ b ≠ a := by
  rcases dQ with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp only [List.length_nil] at hlen; omega
  · simp only [List.length_cons, List.length_nil] at hlen; omega
  · rw [List.nodup_cons] at hnd
    have hxy : x ≠ y := fun h => hnd.1 (by rw [h]; exact List.mem_cons_self)
    by_cases hax : x = a
    · exact ⟨y, by simp, fun h => hxy (hax.trans h.symm)⟩
    · exact ⟨x, List.mem_cons_self, hax⟩

theorem rem_ne_nil {V} [DecidableEq V] {dQ : List (Formula V)} (a : Formula V)
    (hnd : dQ.Nodup) (hlen : 2 ≤ dQ.length) : rem a dQ ≠ [] := by
  obtain ⟨b, hb, hbne⟩ := exists_ne a hnd hlen
  intro hnil
  have hmem : b ∈ rem a dQ := mem_rem_of_ne hbne hb
  rw [hnil] at hmem
  simp at hmem

/-! ### The subset lemma -/

/-- `Y` is a non-empty proper subset of `dQ`. -/
def ProperSub {V} (Y dQ : List (Formula V)) : Prop :=
  Y ≠ [] ∧ (∀ y ∈ Y, y ∈ dQ) ∧ (∃ a ∈ dQ, a ∉ Y)

/-- **Lemma 2.1.**  For a question `dQ` (`Nodup`, `|dQ| ≥ 2`) and any `Z`:
    there is a non-empty proper subset of `dQ` entailed by `Z` iff `Z` entails
    `dQ ∖ {a}` for some answer `a`. -/
theorem subset_lemma {V} [DecidableEq V] (Z dQ : List (Formula V))
    (hnd : dQ.Nodup) (hlen : 2 ≤ dQ.length) :
    (∃ Y, ProperSub Y dQ ∧ mcEntails Z Y)
      ↔ (∃ a, a ∈ dQ ∧ mcEntails Z (rem a dQ)) := by
  constructor
  · rintro ⟨Y, ⟨_, hsub, a, ha, hanY⟩, hmc⟩
    refine ⟨a, ha, ?_⟩
    apply mcEntails_mono hmc
    intro y hy
    exact mem_rem_of_ne (fun h => hanY (h ▸ hy)) (hsub y hy)
  · rintro ⟨a, ha, hmc⟩
    refine ⟨rem a dQ, ⟨rem_ne_nil a hnd hlen, ?_, a, ha, not_mem_rem_self a dQ⟩, hmc⟩
    intro y hy
    exact mem_of_mem_rem hy

/-! ### The erotetic relations -/

/-- Question evocation `E(X, Q)`: `X` guarantees an answer but settles none. -/
def Evokes {V} (X dQ : List (Formula V)) : Prop :=
  mcEntails X dQ ∧ ∀ a ∈ dQ, ¬ entails X a

/-- Erotetic implication `Im(Q, X, Q1)`. -/
def EI {V} (X dQ dQ1 : List (Formula V)) : Prop :=
  (∀ a ∈ dQ, mcEntails (a :: X) dQ1) ∧
  (∀ b ∈ dQ1, ∃ Y, ProperSub Y dQ ∧ mcEntails (b :: X) Y)

/-- Regular erotetic implication. -/
def RegEI {V} (X dQ dQ1 : List (Formula V)) : Prop :=
  (∀ a ∈ dQ, mcEntails (a :: X) dQ1) ∧
  (∀ b ∈ dQ1, ∃ c ∈ dQ, entails (b :: X) c)

/-- Strong erotetic implication: `Im` plus the defeater clause I3. -/
def StrongEI {V} (X dQ dQ1 : List (Formula V)) : Prop :=
  EI X dQ dQ1 ∧ (∀ Y, ProperSub Y dQ → ¬ mcEntails X Y)

/-- **Strong defeater characterisation** (corollary of `subset_lemma`): the I3
    clause is equivalent to `X ⊭mc dQ ∖ {a}` for every answer `a`. -/
theorem strong_clause_iff {V} [DecidableEq V] (X dQ : List (Formula V))
    (hnd : dQ.Nodup) (hlen : 2 ≤ dQ.length) :
    (∀ Y, ProperSub Y dQ → ¬ mcEntails X Y)
      ↔ (∀ a ∈ dQ, ¬ mcEntails X (rem a dQ)) := by
  have key := subset_lemma X dQ hnd hlen
  constructor
  · intro h a ha hmc
    obtain ⟨Y, hps, hY⟩ := key.mpr ⟨a, ha, hmc⟩
    exact h Y hps hY
  · intro h Y hps hmc
    obtain ⟨a, ha, hY⟩ := key.mp ⟨Y, hps, hmc⟩
    exact h a ha hY

/-! ### Binary boundary theorems -/

theorem mem_pair {V} {a b y : Formula V} : y ∈ [a, b] ↔ y = a ∨ y = b := by
  simp [List.mem_cons]

theorem exists_mem_pair {V} {a b : Formula V} (P : Formula V → Prop) :
    (∃ c ∈ [a, b], P c) ↔ P a ∨ P b := by
  constructor
  · rintro ⟨c, hc, hpc⟩
    rw [mem_pair] at hc
    rcases hc with rfl | rfl
    · exact Or.inl hpc
    · exact Or.inr hpc
  · rintro (h | h)
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, by simp, h⟩

/-- The non-empty proper subsets of a two-element question are exactly the two
    singletons, so a proper subset is entailed iff one of the two answers is. -/
theorem binary_backward {V} (Z : List (Formula V)) (a b : Formula V) (hab : a ≠ b) :
    (∃ Y, ProperSub Y [a, b] ∧ mcEntails Z Y) ↔ (entails Z a ∨ entails Z b) := by
  constructor
  · rintro ⟨Y, ⟨_, hsub, c, hc, hcnY⟩, hmc⟩
    rw [mem_pair] at hc
    rcases hc with rfl | rfl
    · refine Or.inr ((mcEntails_singleton Z b).mp ?_)
      apply mcEntails_mono hmc
      intro y hy
      rcases mem_pair.mp (hsub y hy) with rfl | rfl
      · exact absurd hy hcnY
      · simp
    · refine Or.inl ((mcEntails_singleton Z a).mp ?_)
      apply mcEntails_mono hmc
      intro y hy
      rcases mem_pair.mp (hsub y hy) with rfl | rfl
      · simp
      · exact absurd hy hcnY
  · rintro (h | h)
    · exact ⟨[a], ⟨by simp, by intro y hy; simp at hy; subst hy; simp,
        b, by simp, by simp [hab.symm]⟩, (mcEntails_singleton Z a).mpr h⟩
    · exact ⟨[b], ⟨by simp, by intro y hy; simp at hy; subst hy; simp,
        a, by simp, by simp [hab]⟩, (mcEntails_singleton Z b).mpr h⟩

/-- **Proposition 5.1.**  On a two-element question, erotetic implication and
    regular erotetic implication coincide. -/
theorem binary_full_eq_regular {V} (X : List (Formula V)) (a b : Formula V)
    (dQ1 : List (Formula V)) (hab : a ≠ b) :
    EI X [a, b] dQ1 ↔ RegEI X [a, b] dQ1 := by
  have hbw : ∀ b', (∃ Y, ProperSub Y [a, b] ∧ mcEntails (b' :: X) Y)
      ↔ (∃ c ∈ [a, b], entails (b' :: X) c) := by
    intro b'
    rw [binary_backward (b' :: X) a b hab]
    exact (exists_mem_pair (fun c => entails (b' :: X) c)).symm
  unfold EI RegEI
  constructor
  · rintro ⟨hf, hb⟩; exact ⟨hf, fun b' hb' => (hbw b').mp (hb b' hb')⟩
  · rintro ⟨hf, hb⟩; exact ⟨hf, fun b' hb' => (hbw b').mpr (hb b' hb')⟩

/-- **Proposition 5.2.**  On a two-element question, strong erotetic implication
    is regular erotetic implication together with the openness of `Q` under `X`
    (i.e. evocation's clause E2). -/
theorem binary_strong {V} (X : List (Formula V)) (a b : Formula V)
    (dQ1 : List (Formula V)) (hab : a ≠ b) :
    StrongEI X [a, b] dQ1 ↔ (RegEI X [a, b] dQ1 ∧ ¬ entails X a ∧ ¬ entails X b) := by
  unfold StrongEI
  constructor
  · rintro ⟨hei, hdef⟩
    refine ⟨(binary_full_eq_regular X a b dQ1 hab).mp hei, fun hea => ?_, fun heb => ?_⟩
    · obtain ⟨Y, hps, hmc⟩ := (binary_backward X a b hab).mpr (Or.inl hea)
      exact hdef Y hps hmc
    · obtain ⟨Y, hps, hmc⟩ := (binary_backward X a b hab).mpr (Or.inr heb)
      exact hdef Y hps hmc
  · rintro ⟨hreg, hna, hnb⟩
    refine ⟨(binary_full_eq_regular X a b dQ1 hab).mpr hreg, fun Y hps hmc => ?_⟩
    rcases (binary_backward X a b hab).mp ⟨Y, hps, hmc⟩ with h | h
    · exact hna h
    · exact hnb h

end Erotetic
