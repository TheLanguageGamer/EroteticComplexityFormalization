/-
  Correctness of the complexity reductions (the semantic content of the
  hardness results in §6 of the technical report).  Each theorem says the
  constructed erotetic instance holds iff the source SAT/validity problem does;
  the polynomial-time / completeness wrapping is argued on paper.
-/
import Erotetic.Core
import Erotetic.Semantics

namespace Erotetic

open Formula

/-- **Proposition 6.3 (semantic core).**  With `a, b` fresh and distinct,
    `Im(?{a,b}, ∅, ?{a, b∧φ})` holds iff `φ` is valid.  Reduces validity
    (coNP-complete) to erotetic implication. -/
theorem reduce_validity_correct {V} [DecidableEq V] (φ : Formula V) (a b : V)
    (hab : a ≠ b) (ha : a ∉ vars φ) (hb : b ∉ vars φ) :
    EI [] [var a, var b] [var a, conj (var b) φ] ↔ valid φ := by
  have hAB : (var a : Formula V) ≠ var b := fun h => hab (Formula.var.inj h)
  -- facts about the witnessing valuation  v = w[a ↦ false][b ↦ true]
  have key : ∀ w : V → Bool, eval (upd (upd w a false) b true) φ = eval w φ := by
    intro w
    rw [eval_upd_not_mem (upd w a false) b true φ hb, eval_upd_not_mem w a false φ ha]
  have va : ∀ w : V → Bool, eval (upd (upd w a false) b true) (var a) = false := by
    intro w; show (upd (upd w a false) b true) a = false
    rw [upd_ne _ true hab, upd_self]
  have vb : ∀ w : V → Bool, eval (upd (upd w a false) b true) (var b) = true := by
    intro w; show (upd (upd w a false) b true) b = true
    exact upd_self _ _ _
  constructor
  · intro hEI
    unfold EI at hEI
    obtain ⟨hfwd, _⟩ := hEI
    have hb_fwd := hfwd (var b) (by simp)
    intro w
    obtain ⟨y, hy, hey⟩ := hb_fwd (upd (upd w a false) b true)
      (by intro x hx; rw [List.mem_singleton] at hx; subst hx; exact vb w)
    rcases mem_pair.mp hy with rfl | rfl
    · rw [va w] at hey; simp at hey
    · simp only [eval, Bool.and_eq_true] at hey
      have hφ := hey.2
      rw [key w] at hφ
      exact hφ
  · intro hval
    unfold EI
    refine ⟨?_, ?_⟩
    · intro ans hans
      rcases mem_pair.mp hans with rfl | rfl
      · intro v hv
        exact ⟨var a, by simp, hv (var a) (by simp)⟩
      · intro v hv
        have hvb := hv (var b) (by simp)
        refine ⟨conj (var b) φ, by simp, ?_⟩
        simp only [eval, Bool.and_eq_true]
        exact ⟨hvb, hval v⟩
    · intro ans1 hans1
      rcases mem_pair.mp hans1 with rfl | rfl
      · refine ⟨[var a], ⟨by simp, ?_, var b, by simp, ?_⟩, ?_⟩
        · intro y hy; rw [List.mem_singleton] at hy; subst hy; simp
        · simp only [List.mem_singleton]; exact hAB.symm
        · intro v hv
          exact ⟨var a, by simp, hv (var a) (by simp)⟩
      · refine ⟨[var b], ⟨by simp, ?_, var a, by simp, ?_⟩, ?_⟩
        · intro y hy; rw [List.mem_singleton] at hy; subst hy; simp
        · simp only [List.mem_singleton]; exact hAB
        · intro v hv
          have hc := hv (conj (var b) φ) (by simp)
          simp only [eval, Bool.and_eq_true] at hc
          exact ⟨var b, by simp, hc.1⟩

/-- **Proposition 6.4 (semantic core).**  With `d, e` fresh and distinct,
    `E(X, ?{d,e})` for `X = {d∨e∨ψ, d∨¬e∨φ, e∨¬d∨φ}` holds iff `φ` is
    satisfiable and `ψ` is unsatisfiable.  Reduces SAT-UNSAT (DP-complete) to
    question evocation. -/
theorem reduce_evocation_correct {V} [DecidableEq V] (φ ψ : Formula V) (d e : V)
    (hde : d ≠ e) (hdφ : d ∉ vars φ) (heφ : e ∉ vars φ)
    (hdψ : d ∉ vars ψ) (heψ : e ∉ vars ψ) :
    Evokes [disj (disj (var d) (var e)) ψ,
            disj (disj (var d) (neg (var e))) φ,
            disj (disj (var e) (neg (var d))) φ] [var d, var e]
      ↔ (sat φ ∧ ¬ sat ψ) := by
  -- the witnessing valuation w[d ↦ bd][e ↦ be] and its key values
  have setDE : ∀ (w : V → Bool) (bd be : Bool),
      (upd (upd w d bd) e be) d = bd ∧ (upd (upd w d bd) e be) e = be ∧
      eval (upd (upd w d bd) e be) φ = eval w φ ∧
      eval (upd (upd w d bd) e be) ψ = eval w ψ := by
    intro w bd be
    refine ⟨?_, upd_self _ _ _, ?_, ?_⟩
    · rw [upd_ne _ be hde, upd_self]
    · rw [eval_upd_not_mem _ e be φ heφ, eval_upd_not_mem _ d bd φ hdφ]
    · rw [eval_upd_not_mem _ e be ψ heψ, eval_upd_not_mem _ d bd ψ hdψ]
  -- a satisfying countermodel refutes entailment (constructive direction)
  have counter : ∀ (a : Formula V) (v : V → Bool),
      satisfies v [disj (disj (var d) (var e)) ψ,
                   disj (disj (var d) (neg (var e))) φ,
                   disj (disj (var e) (neg (var d))) φ] →
      eval v a = false →
      ¬ entails [disj (disj (var d) (var e)) ψ,
                 disj (disj (var d) (neg (var e))) φ,
                 disj (disj (var e) (neg (var d))) φ] a := by
    intro a v hsat hf hall
    have h1 := hall v hsat
    rw [hf] at h1
    exact absurd h1 (by decide)
  unfold Evokes
  constructor
  · rintro ⟨hmc, hne⟩
    -- (E1) gives ¬ sat ψ
    have hnsψ : ¬ sat ψ := by
      rintro ⟨w, hw⟩
      obtain ⟨vd, ve, _, vψ⟩ := setDE w false false
      have hsat0 : satisfies (upd (upd w d false) e false)
          [disj (disj (var d) (var e)) ψ,
           disj (disj (var d) (neg (var e))) φ,
           disj (disj (var e) (neg (var d))) φ] := by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · simp only [eval]; rw [vd, ve, vψ]; simp [hw]
        · simp only [eval]; rw [vd, ve]; simp
        · simp only [eval]; rw [vd, ve]; simp
      obtain ⟨y, hy, hey⟩ := hmc _ hsat0
      rcases mem_pair.mp hy with rfl | rfl
      · simp only [eval] at hey; rw [vd] at hey; simp at hey
      · simp only [eval] at hey; rw [ve] at hey; simp at hey
    refine ⟨?_, hnsψ⟩
    -- (E2) with ¬ sat ψ forces sat φ
    rcases Classical.em (sat φ) with hφ | hφ
    · exact hφ
    · exfalso
      apply hne (var d) (by simp)
      intro v hv
      by_cases hd : v d = true
      · exact hd
      · exfalso
        have hdf : v d = false := by
          cases h : v d with | true => exact absurd h hd | false => rfl
        have hc1 := hv (disj (disj (var d) (var e)) ψ) (by simp)
        have hc2 := hv (disj (disj (var d) (neg (var e))) φ) (by simp)
        simp only [eval] at hc1 hc2
        have hψf : eval v ψ = false := by
          cases h : eval v ψ with | true => exact absurd ⟨v, h⟩ hnsψ | false => rfl
        have hφf : eval v φ = false := by
          cases h : eval v φ with | true => exact absurd ⟨v, h⟩ hφ | false => rfl
        rw [hdf, hψf] at hc1
        rw [hdf, hφf] at hc2
        simp only [Bool.or_false, Bool.false_or] at hc1 hc2
        rw [hc1] at hc2
        simp at hc2
  · rintro ⟨hsatφ, hnsψ⟩
    refine ⟨?_, ?_⟩
    · -- (E1)
      intro v hv
      by_cases hd : v d = true
      · exact ⟨var d, by simp, hd⟩
      · by_cases he : v e = true
        · exact ⟨var e, by simp, he⟩
        · exfalso; apply hnsψ
          have hc1 := hv (disj (disj (var d) (var e)) ψ) (by simp)
          simp only [eval] at hc1
          have hdf : v d = false := by
            cases h : v d with | true => exact absurd h hd | false => rfl
          have hef : v e = false := by
            cases h : v e with | true => exact absurd h he | false => rfl
          rw [hdf, hef] at hc1
          simp only [Bool.false_or] at hc1
          exact ⟨v, hc1⟩
    · -- (E2)
      intro a ha
      rcases mem_pair.mp ha with rfl | rfl
      · obtain ⟨w, hw⟩ := hsatφ
        obtain ⟨vd, ve, vφ, _⟩ := setDE w false true
        refine counter (var d) (upd (upd w d false) e true) ?_ vd
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · simp only [eval]; rw [vd, ve]; simp
        · simp only [eval]; rw [vd, ve, vφ]; simp [hw]
        · simp only [eval]; rw [vd, ve]; simp
      · obtain ⟨w, hw⟩ := hsatφ
        obtain ⟨vd, ve, vφ, _⟩ := setDE w true false
        refine counter (var e) (upd (upd w d true) e false) ?_ ve
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · simp only [eval]; rw [vd, ve]; simp
        · simp only [eval]; rw [vd, ve]; simp
        · simp only [eval]; rw [vd, ve, vφ]; simp [hw]

/-! ### Proposition 6.5: the strong erotetic implication reduction

  `Sat-Unsat ≤ Imˢ`.  The new ingredients beyond the evocation reduction are a
  *fresh-variable* characterisation of single-conclusion entailment and a
  *disjoint-signature model-combination* lemma — the "disjoint variables" that
  make the `φ`- and `ψ`-parts of the gadget independent. -/

/-- A fresh atom is not entailed by a premise set exactly when that set has a
    model: flipping the fresh atom to `false` preserves every premise. -/
theorem not_entails_fresh_var {V} [DecidableEq V] (Z : List (Formula V)) (d : V)
    (hd : ∀ z ∈ Z, d ∉ vars z) : ¬ entails Z (var d) ↔ ∃ v, satisfies v Z := by
  constructor
  · intro h
    rcases Classical.em (∃ v, satisfies v Z) with hex | hns
    · exact hex
    · exact absurd (fun v hv => absurd ⟨v, hv⟩ hns) h
  · rintro ⟨v, hv⟩ hent
    have hv' : satisfies (upd v d false) Z := by
      intro z hz
      rw [eval_upd_not_mem v d false z (hd z hz)]
      exact hv z hz
    have hd0 := hent (upd v d false) hv'
    simp only [eval] at hd0
    rw [upd_self] at hd0
    exact absurd hd0 (by decide)

/-- A single premise is satisfiable iff it has a model (as a one-element list). -/
theorem sat_singleton {V} (χ : Formula V) : (∃ v, satisfies v [χ]) ↔ sat χ := by
  constructor
  · rintro ⟨v, hv⟩; exact ⟨v, hv χ (by simp)⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, fun z hz => by rw [List.mem_singleton] at hz; subst hz; exact hv⟩

/-- **Model-combination over disjoint signatures.**  If `φ` and `ψ` share no
    variables, a model of each glues to a model of their conjunction. -/
theorem sat_conj_disjoint {V} [DecidableEq V] (φ ψ : Formula V)
    (hdisj : ∀ x ∈ vars φ, x ∉ vars ψ) :
    sat (conj φ ψ) ↔ (sat φ ∧ sat ψ) := by
  constructor
  · rintro ⟨v, hv⟩
    simp only [eval, Bool.and_eq_true] at hv
    exact ⟨⟨v, hv.1⟩, ⟨v, hv.2⟩⟩
  · rintro ⟨⟨v₁, h₁⟩, ⟨v₂, h₂⟩⟩
    refine ⟨fun x => if x ∈ vars φ then v₁ x else v₂ x, ?_⟩
    simp only [eval, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [eval_congr φ (fun x hx => if_pos hx)]; exact h₁
    · rw [eval_congr ψ (fun x hx => if_neg (fun hc => hdisj x hc hx))]; exact h₂

/-- A model of `[φ ∧ ψ, φ]` is just a joint model of `φ` and `ψ`. -/
theorem sat_pair_conj {V} [DecidableEq V] (φ ψ : Formula V)
    (hdisj : ∀ x ∈ vars φ, x ∉ vars ψ) :
    (∃ v, satisfies v [conj φ ψ, φ]) ↔ (sat φ ∧ sat ψ) := by
  have h1 : (∃ v, satisfies v [conj φ ψ, φ]) ↔ sat (conj φ ψ) := by
    constructor
    · rintro ⟨v, hv⟩; exact ⟨v, hv (conj φ ψ) (by simp)⟩
    · rintro ⟨v, hv⟩
      refine ⟨v, fun z hz => ?_⟩
      rcases mem_pair.mp hz with heq | heq
      · rw [heq]; exact hv
      · rw [heq]
        simp only [eval, Bool.and_eq_true] at hv; exact hv.1
  rw [h1]; exact sat_conj_disjoint φ ψ hdisj

/-- **Proposition 6.5 (semantic core).**  With `d, e` fresh and distinct and `ψ`
    over a signature disjoint from `φ`, the instance `Q = ?{d,e}`, `X = {φ}`,
    `Q1 = ?{d, e, φ∧ψ}` has `Imˢ(Q, X, Q1)` iff `φ` is satisfiable and `ψ` is
    unsatisfiable.  Reduces SAT-UNSAT (DP-complete) to strong erotetic
    implication. -/
theorem reduce_strong_correct {V} [DecidableEq V] (φ ψ : Formula V) (d e : V)
    (hdisj : ∀ x ∈ vars φ, x ∉ vars ψ)
    (hde : d ≠ e) (hdφ : d ∉ vars φ) (heφ : e ∉ vars φ)
    (hdψ : d ∉ vars ψ) (heψ : e ∉ vars ψ) :
    StrongEI [φ] [var d, var e] [var d, var e, conj φ ψ] ↔ (sat φ ∧ ¬ sat ψ) := by
  have hde' : (var d : Formula V) ≠ var e := fun h => hde (Formula.var.inj h)
  -- `d`, `e` are fresh for the premise lists used below
  have hsingφ : ∀ z ∈ ([φ] : List (Formula V)), d ∉ vars z := fun z hz => by
    rw [List.mem_singleton] at hz; subst hz; exact hdφ
  have hsingφe : ∀ z ∈ ([φ] : List (Formula V)), e ∉ vars z := fun z hz => by
    rw [List.mem_singleton] at hz; subst hz; exact heφ
  have hfreshd : ∀ z ∈ [conj φ ψ, φ], d ∉ vars z := by
    intro z hz
    rcases mem_pair.mp hz with rfl | rfl
    · simp only [vars]; intro hc
      rcases List.mem_append.mp hc with h | h
      · exact hdφ h
      · exact hdψ h
    · exact hdφ
  have hfreshe : ∀ z ∈ [conj φ ψ, φ], e ∉ vars z := by
    intro z hz
    rcases mem_pair.mp hz with rfl | rfl
    · simp only [vars]; intro hc
      rcases List.mem_append.mp hc with h | h
      · exact heφ h
      · exact heψ h
    · exact heφ
  -- defeater conjuncts
  have hEd : (¬ entails [φ] (var d)) ↔ sat φ := by
    rw [not_entails_fresh_var [φ] d hsingφ]; exact sat_singleton φ
  have hEe : (¬ entails [φ] (var e)) ↔ sat φ := by
    rw [not_entails_fresh_var [φ] e hsingφe]; exact sat_singleton φ
  -- the regular relation collapses to "`φ∧ψ` unsatisfiable"
  have hReg : RegEI [φ] [var d, var e] [var d, var e, conj φ ψ] ↔ ¬ (sat φ ∧ sat ψ) := by
    unfold RegEI
    constructor
    · rintro ⟨_, hbwd⟩ hsat
      obtain ⟨c, hc, hentc⟩ := hbwd (conj φ ψ) (by simp)
      have hex : ∃ v, satisfies v [conj φ ψ, φ] := (sat_pair_conj φ ψ hdisj).mpr hsat
      rcases mem_pair.mp hc with rfl | rfl
      · exact (not_entails_fresh_var [conj φ ψ, φ] d hfreshd).mpr hex hentc
      · exact (not_entails_fresh_var [conj φ ψ, φ] e hfreshe).mpr hex hentc
    · intro hns
      refine ⟨?_, ?_⟩
      · intro a ha
        rcases mem_pair.mp ha with rfl | rfl
        · intro v hv; exact ⟨var d, by simp, hv (var d) (by simp)⟩
        · intro v hv; exact ⟨var e, by simp, hv (var e) (by simp)⟩
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact ⟨var d, by simp, fun v hv => hv (var d) (by simp)⟩
        · exact ⟨var e, by simp, fun v hv => hv (var e) (by simp)⟩
        · refine ⟨var d, by simp, ?_⟩
          rcases Classical.em (entails [conj φ ψ, φ] (var d)) with he | hne
          · exact he
          · exact absurd ((sat_pair_conj φ ψ hdisj).mp
              ((not_entails_fresh_var [conj φ ψ, φ] d hfreshd).mp hne)) hns
  rw [binary_strong [φ] (var d) (var e) [var d, var e, conj φ ψ] hde', hReg, hEd, hEe]
  constructor
  · rintro ⟨hns, hsφ, _⟩
    exact ⟨hsφ, fun hsψ => hns ⟨hsφ, hsψ⟩⟩
  · rintro ⟨hsφ, hnsψ⟩
    exact ⟨fun h => hnsψ h.2, hsφ, hsφ⟩

end Erotetic
