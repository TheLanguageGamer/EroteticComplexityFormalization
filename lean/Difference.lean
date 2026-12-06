/-
  The difference (Ershov) hierarchy layer — §6.4 of the report.

  This module mechanizes the two pieces of the first-order boundary
  (Theorem 6.9) that were previously argued only on paper:

    * **the d.r.e. gadget** — a genuine many-one reduction `FSAT-UNSAT ≤ₘ E`,
      witnessing that evocation is d.r.e.-*hard*.  It is the paper's Boolean
      gadget (Prop 6.4 / 6.8) turned into a *total* reduction function: we pick
      concrete fresh atoms over `V = ℕ` and feed the construction to the already
      machine-checked `reduce_evocation_correct`.

    * **the relativisation lemma** — the statement that the gadget, and the whole
      difference-class membership argument, are *uniform in the base oracle*.  We
      isolate the one closure property §6.4 actually uses — that the ambient
      r.e. class `𝒞` is downward closed under many-one reductions (`pull`) — and
      derive: (a) d.r.e.-membership transfers along reductions (`dre_pull`); (b)
      d.r.e.-*completeness* transfers along reductions (`DReComplete.of_reduction`);
      and (c) the gadget treats its inputs as black boxes, i.e. its verdict
      depends on `(φ, ψ)` only through `(sat φ, sat ψ)` (`gad_black_box`).

  What is *not* mechanized — and is the cited classical input, exactly as Gödel
  completeness and Gentzen's `Fact 2` are cited elsewhere in this development — is
  the identification of the base class with `Σ⁰₁` (Church–Turing) and the
  recursion-theoretic fact that `FSAT-UNSAT` is d.r.e.-complete (Ershov 1968).
  We take those as hypotheses (`hE1`, `hDef`, `hSU` below); plugging them in turns
  the mechanized reduction + transfer into the headline d.r.e.-completeness of
  evocation, *relative to the base* — Theorem 6.9 at `𝒞 = Σ⁰₁`.

  We deliberately do not build the arithmetical hierarchy from Turing machines:
  that is a separate, Mathlib-scale project and is outside this Mathlib-free core.
  The abstraction over `𝒞` here is the computability-theoretic analogue of the
  base-independence already carried by `Erotetic.Parametric`: there the base was
  an abstract *consequence relation*, here it is an abstract *r.e. class / oracle*.
-/
import Erotetic.Core
import Erotetic.Semantics
import Erotetic.Reductions

namespace Erotetic.Difference

open Formula

/-! ### Decision problems and many-one reductions

  A decision problem over instances of type `α` is its positive set, a predicate
  `α → Prop`.  Many-one (Karp/`≤ₘ`) reducibility is the backbone of every
  hardness and transfer statement below. -/

/-- A decision problem over instances of type `α`: its positive set. -/
abbrev Problem (α : Type) := α → Prop

/-- **Many-one reducibility.**  `P ≤ₘ Q` iff a total instance map sends `P` into
    `Q` and its complement into `Q`'s complement. -/
def ManyOne {α β : Type} (P : Problem α) (Q : Problem β) : Prop :=
  ∃ f : α → β, ∀ x, P x ↔ Q (f x)

@[inherit_doc] infix:50 " ≤ₘ " => ManyOne

theorem ManyOne.refl {α} (P : Problem α) : P ≤ₘ P := ⟨id, fun _ => Iff.rfl⟩

theorem ManyOne.trans {α β γ} {P : Problem α} {Q : Problem β} {R : Problem γ}
    (h₁ : P ≤ₘ Q) (h₂ : Q ≤ₘ R) : P ≤ₘ R := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact ⟨g ∘ f, fun x => (hf x).trans (hg (f x))⟩

/-! ### An abstract relativized r.e. class (the oracle)

  We model the base — “r.e. in the oracle”, e.g. `Σ⁰₁` — abstractly, carrying the
  single structural property the §6.4 argument uses: that `re` is downward closed
  under `≤ₘ`.  This is precisely *relativisation*: a reduction transports
  r.e.-ness, so a construction that reduces one problem to another works relative
  to any oracle in which the base checks are r.e. -/

/-- A relativized semidecidability class: an `re` predicate on problems, downward
    closed under many-one reduction.  Read `𝒞.re P` as “`P` is r.e. in the base”. -/
structure REClass where
  /-- The class as a predicate on problems (over any instance type). -/
  re : ∀ {α : Type}, Problem α → Prop
  /-- **Relativisation core.**  r.e.-ness is preserved by pulling back along a
      many-one reduction. -/
  pull : ∀ {α β : Type} {P : Problem α} {Q : Problem β}, P ≤ₘ Q → re Q → re P

variable (𝒞 : REClass)

/-- `re` respects pointwise equivalence of problems — a free consequence of
    `pull` (extensionally equal problems reduce to each other via `id`). -/
theorem REClass.re_congr {α} {P Q : Problem α} (h : ∀ x, P x ↔ Q x) :
    𝒞.re P ↔ 𝒞.re Q :=
  ⟨fun hP => 𝒞.pull ⟨id, fun x => (h x).symm⟩ hP,
   fun hQ => 𝒞.pull ⟨id, fun x => h x⟩ hQ⟩

/-- The co-class: `P` is co-r.e. iff its complement is r.e. (`Π⁰₁` over the base). -/
def REClass.core {α} (P : Problem α) : Prop := 𝒞.re (fun x => ¬ P x)

/-- **The difference class** `𝒞 ∧ co-𝒞` (Ershov's second level, `d.r.e.` at
    `𝒞 = Σ⁰₁`): the differences `A ∖ B` of two r.e. sets. -/
def REClass.dre {α} (P : Problem α) : Prop :=
  ∃ A B : Problem α, 𝒞.re A ∧ 𝒞.re B ∧ ∀ x, P x ↔ (A x ∧ ¬ B x)

/-- `A ∖ B = A ∩ Bᶜ`, so `dre = {L₁ ∩ L₂ : L₁ ∈ 𝒞, L₂ ∈ co-𝒞}` — the paper's
    `Σ⁰₁ ∧ Π⁰₁` form of `d.r.e.` -/
theorem REClass.dre_iff_inter_core {α} (P : Problem α) :
    𝒞.dre P ↔ ∃ A C : Problem α, 𝒞.re A ∧ 𝒞.core C ∧ ∀ x, P x ↔ (A x ∧ C x) := by
  constructor
  · rintro ⟨A, B, hA, hB, hP⟩
    refine ⟨A, fun x => ¬ B x, hA, ?_, hP⟩
    exact (𝒞.re_congr (fun _ => (Classical.not_not).symm)).mp hB
  · rintro ⟨A, C, hA, hC, hP⟩
    refine ⟨A, fun x => ¬ C x, hA, hC, fun x => ?_⟩
    rw [hP x]
    exact and_congr_right (fun _ => (Classical.not_not).symm)

/-! ### Relativisation: membership and hardness transfer along reductions -/

/-- **Relativisation lemma (membership).**  The pullback of a difference of two
    r.e. sets is again a difference of two r.e. sets: `d.r.e.` is `≤ₘ`-downward
    closed.  This is what makes the gadget “survive verbatim”. -/
theorem REClass.dre_pull {α β} {P : Problem α} {Q : Problem β}
    (h : P ≤ₘ Q) (hQ : 𝒞.dre Q) : 𝒞.dre P := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨A, B, hA, hB, hAB⟩ := hQ
  refine ⟨fun x => A (f x), fun x => B (f x), ?_, ?_, fun x => ?_⟩
  · exact 𝒞.pull ⟨f, fun _ => Iff.rfl⟩ hA
  · exact 𝒞.pull ⟨f, fun _ => Iff.rfl⟩ hB
  · rw [hf x]; exact hAB (f x)

/-- `P` is `d.r.e.`-hard for `𝒞`: every `d.r.e.` problem reduces to it. -/
def DReHard {α} (P : Problem α) : Prop :=
  ∀ {β : Type} (Q : Problem β), 𝒞.dre Q → Q ≤ₘ P

/-- `P` is `d.r.e.`-complete for `𝒞`: `d.r.e.` and `d.r.e.`-hard. -/
def DReComplete {α} (P : Problem α) : Prop := 𝒞.dre P ∧ DReHard 𝒞 P

variable {𝒞}

/-- **Relativisation lemma (hardness).**  Completeness transfers along a reduction
    *out of* a complete problem: if `P` is `d.r.e.`-complete, `R` is `d.r.e.`, and
    `P ≤ₘ R`, then `R` is `d.r.e.`-complete.  This is the engine that turns the
    gadget `FSAT-UNSAT ≤ₘ E` plus membership into completeness of evocation. -/
theorem DReComplete.of_reduction {α β} {P : Problem α} {R : Problem β}
    (hP : DReComplete 𝒞 P) (hmem : 𝒞.dre R) (hred : P ≤ₘ R) : DReComplete 𝒞 R :=
  ⟨hmem, fun Q hQ => (hP.2 Q hQ).trans hred⟩

/-! ### Fresh atoms over `ℕ`

  To present Prop 6.4 as a *total* reduction `Formula ℕ × Formula ℕ → …` we must
  compute fresh `0`-ary atoms `d, e` from the inputs `φ, ψ`.  `fresh φ ψ` is one
  more than every variable occurring in `φ` or `ψ`, and `fresh φ ψ + 1` the next;
  the four `not_mem` lemmas are exactly the freshness side conditions of
  `reduce_evocation_correct`. -/

/-- The maximum of a list of naturals (with `[] ↦ 0`). -/
def maxList : List Nat → Nat
  | []      => 0
  | a :: t  => max a (maxList t)

theorem le_maxList {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ maxList l := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons a t ih =>
      intro h
      simp only [maxList]
      rcases List.mem_cons.mp h with rfl | h'
      · omega
      · have := ih h'; omega

/-- A variable that is strictly larger than everything in `vars φ ++ vars ψ`. -/
def fresh (φ ψ : Formula Nat) : Nat := maxList (vars φ ++ vars ψ) + 1

theorem lt_fresh {x : Nat} (φ ψ : Formula Nat) (h : x ∈ vars φ ++ vars ψ) :
    x < fresh φ ψ := by
  have := le_maxList h; unfold fresh; omega

theorem fresh_not_mem_l (φ ψ : Formula Nat) : fresh φ ψ ∉ vars φ :=
  fun h => Nat.lt_irrefl _ (lt_fresh φ ψ (List.mem_append.mpr (Or.inl h)))

theorem fresh_not_mem_r (φ ψ : Formula Nat) : fresh φ ψ ∉ vars ψ :=
  fun h => Nat.lt_irrefl _ (lt_fresh φ ψ (List.mem_append.mpr (Or.inr h)))

theorem fresh1_not_mem_l (φ ψ : Formula Nat) : fresh φ ψ + 1 ∉ vars φ :=
  fun h => by have := lt_fresh φ ψ (List.mem_append.mpr (Or.inl h)); omega

theorem fresh1_not_mem_r (φ ψ : Formula Nat) : fresh φ ψ + 1 ∉ vars ψ :=
  fun h => by have := lt_fresh φ ψ (List.mem_append.mpr (Or.inr h)); omega

/-! ### The two problems and the d.r.e. gadget -/

/-- An evocation instance: the premise set `X` and the question's answers `dQ`. -/
abbrev EInst := List (Formula Nat) × List (Formula Nat)

/-- Evocation as a decision problem. -/
def EvokesP : Problem EInst := fun p => Evokes p.1 p.2

/-- The canonical `d.r.e.`-complete problem `FSAT-UNSAT`: `φ` satisfiable and `ψ`
    unsatisfiable (the recursion-theoretic analogue of the DP-complete
    `SAT-UNSAT`). -/
def SU : Problem (Formula Nat × Formula Nat) := fun p => sat p.1 ∧ ¬ sat p.2

/-- **The d.r.e. gadget** (Prop 6.4 / 6.8 as a function).  Given `(φ, ψ)`, build
    the evocation instance over the fresh atoms `d, e` whose premises
    `{d∨e∨ψ, d∨¬e∨φ, e∨¬d∨φ}` evoke `?{d, e}` exactly when `φ` is satisfiable and
    `ψ` is not. -/
def gad (p : Formula Nat × Formula Nat) : EInst :=
  ([disj (disj (var (fresh p.1 p.2)) (var (fresh p.1 p.2 + 1))) p.2,
    disj (disj (var (fresh p.1 p.2)) (neg (var (fresh p.1 p.2 + 1)))) p.1,
    disj (disj (var (fresh p.1 p.2 + 1)) (neg (var (fresh p.1 p.2)))) p.1],
   [var (fresh p.1 p.2), var (fresh p.1 p.2 + 1)])

/-- The gadget is correct: it many-one reduces `FSAT-UNSAT` to evocation. -/
theorem gad_correct (p : Formula Nat × Formula Nat) : SU p ↔ EvokesP (gad p) := by
  obtain ⟨φ, ψ⟩ := p
  have hde : (fresh φ ψ) ≠ (fresh φ ψ + 1) := by omega
  show (sat φ ∧ ¬ sat ψ) ↔ Evokes _ _
  exact (reduce_evocation_correct φ ψ (fresh φ ψ) (fresh φ ψ + 1) hde
    (fresh_not_mem_l φ ψ) (fresh1_not_mem_l φ ψ)
    (fresh_not_mem_r φ ψ) (fresh1_not_mem_r φ ψ)).symm

/-- **The d.r.e. gadget, packaged.**  `FSAT-UNSAT ≤ₘ E`. -/
theorem su_reduces_evokes : SU ≤ₘ EvokesP := ⟨gad, gad_correct⟩

/-- **Relativisation lemma (black box).**  The gadget treats its inputs as black
    boxes: whether the constructed instance is evoking depends on `(φ, ψ)` only
    through `(sat φ, sat ψ)`.  This is what lets Prop 6.4 transfer *verbatim* from
    the propositional base to first-order logic and to every decidable fragment —
    the construction never inspects `φ, ψ` beyond their satisfiability. -/
theorem gad_black_box (φ ψ φ' ψ' : Formula Nat)
    (hφ : sat φ ↔ sat φ') (hψ : sat ψ ↔ sat ψ') :
    EvokesP (gad (φ, ψ)) ↔ EvokesP (gad (φ', ψ')) := by
  rw [← gad_correct (φ, ψ), ← gad_correct (φ', ψ')]
  show (sat φ ∧ ¬ sat ψ) ↔ (sat φ' ∧ ¬ sat ψ')
  rw [hφ, hψ]

/-! ### Membership and completeness, relative to the base -/

/-- **Membership** (Prop 6.7).  Evocation is `d.r.e.` over the base: it is the
    difference `E1 ∖ (defeaters)`, where `E1 = [X ⊨mc dQ]` is the positive r.e.
    check and the subtracted set `⋁_{a ∈ dQ}[X ⊨ a]` is a finite r.e. disjunction
    of the answer-entailment checks.  At `𝒞 = Σ⁰₁` the two `re` hypotheses are
    Gödel completeness (validity is r.e.). -/
theorem evokes_dre
    (hE1 : 𝒞.re (fun p : EInst => mcEntails p.1 p.2))
    (hDef : 𝒞.re (fun p : EInst => ∃ a ∈ p.2, entails p.1 a)) :
    𝒞.dre EvokesP := by
  refine ⟨fun p => mcEntails p.1 p.2, fun p => ∃ a ∈ p.2, entails p.1 a,
    hE1, hDef, fun p => ?_⟩
  show Evokes p.1 p.2 ↔ (mcEntails p.1 p.2 ∧ ¬ ∃ a ∈ p.2, entails p.1 a)
  unfold Evokes
  constructor
  · rintro ⟨hmc, hdef⟩
    exact ⟨hmc, fun ⟨a, ha, hea⟩ => hdef a ha hea⟩
  · rintro ⟨hmc, hnd⟩
    exact ⟨hmc, fun a ha hea => hnd ⟨a, ha, hea⟩⟩

/-- **The first-order boundary, evocation half (Theorem 6.9), relative to `𝒞`.**

    Given the cited recursion-theoretic input that `FSAT-UNSAT` is `d.r.e.`-complete
    (`hSU`; Ershov 1968 / the analogue of `SAT-UNSAT` being DP-complete) and that
    the base checks are r.e. (`hE1`, `hDef`; Gödel completeness at `𝒞 = Σ⁰₁`),
    evocation is `d.r.e.`-complete for the base — assembled from the mechanized
    gadget `su_reduces_evokes` and the relativisation lemma `of_reduction`.

    Instantiating `𝒞 = Σ⁰₁` is exactly the headline: first-order evocation is
    `d.r.e.`-complete, hence not r.e. (no calculus generates it). -/
theorem evokes_dreComplete
    (hSU : DReComplete 𝒞 SU)
    (hE1 : 𝒞.re (fun p : EInst => mcEntails p.1 p.2))
    (hDef : 𝒞.re (fun p : EInst => ∃ a ∈ p.2, entails p.1 a)) :
    DReComplete 𝒞 EvokesP :=
  hSU.of_reduction (evokes_dre hE1 hDef) su_reduces_evokes

/-! ### The monotone side: `FVal ≤ₘ Im, Imʳ`

  The validity reduction (`reduce_validity_correct`, Prop 6.3) packaged as a total
  many-one reduction, the monotone-side counterpart of `su_reduces_evokes`. -/

/-- An erotetic-implication instance: `(X, dQ, dQ1)`. -/
abbrev IInst := List (Formula Nat) × List (Formula Nat) × List (Formula Nat)

/-- Validity as a decision problem (the `coNP` / `Σ⁰₁` minuend class). -/
def VALID : Problem (Formula Nat) := fun φ => valid φ

/-- General erotetic implication as a decision problem. -/
def ImP : Problem IInst := fun p => EI p.1 p.2.1 p.2.2

/-- Regular erotetic implication as a decision problem. -/
def RegImP : Problem IInst := fun p => RegEI p.1 p.2.1 p.2.2

/-- The validity gadget (Prop 6.3): `φ ↦ Im(?{a,b}, ∅, ?{a, b∧φ})` with `a,b` fresh. -/
def gadV (φ : Formula Nat) : IInst :=
  ([], [var (fresh φ φ), var (fresh φ φ + 1)],
       [var (fresh φ φ), conj (var (fresh φ φ + 1)) φ])

/-- **`FVal ≤ₘ Im`.** -/
theorem valid_reduces_im : VALID ≤ₘ ImP := by
  refine ⟨gadV, fun φ => ?_⟩
  have hab : (fresh φ φ) ≠ (fresh φ φ + 1) := by omega
  show valid φ ↔ EI [] [var (fresh φ φ), var (fresh φ φ + 1)]
        [var (fresh φ φ), conj (var (fresh φ φ + 1)) φ]
  exact (reduce_validity_correct φ (fresh φ φ) (fresh φ φ + 1) hab
    (fresh_not_mem_l φ φ) (fresh1_not_mem_l φ φ)).symm

/-- **`FVal ≤ₘ Imʳ`.**  The image question is binary, so `Im` and `Imʳ` coincide. -/
theorem valid_reduces_regIm : VALID ≤ₘ RegImP := by
  refine ⟨gadV, fun φ => ?_⟩
  have hab : (fresh φ φ) ≠ (fresh φ φ + 1) := by omega
  have hab' : (var (fresh φ φ) : Formula Nat) ≠ var (fresh φ φ + 1) :=
    fun h => hab (Formula.var.inj h)
  show valid φ ↔ RegEI [] [var (fresh φ φ), var (fresh φ φ + 1)]
        [var (fresh φ φ), conj (var (fresh φ φ + 1)) φ]
  rw [← binary_full_eq_regular [] (var (fresh φ φ)) (var (fresh φ φ + 1)) _ hab']
  exact (reduce_validity_correct φ (fresh φ φ) (fresh φ φ + 1) hab
    (fresh_not_mem_l φ φ) (fresh1_not_mem_l φ φ)).symm

/-! ### The strong-EI gadget: `FSat-Unsat ≤ₘ Imˢ`

  Prop 6.5 as a total reduction.  The reduction must place `ψ` over a signature
  disjoint from `φ`; over `ℕ` we shift `ψ`'s variables above all of `φ`'s. -/

/-- Satisfiability is invariant under a variable shift (an injective renaming). -/
theorem sat_shift (o : Nat) (ψ : Formula Nat) : sat (mapVars (· + o) ψ) ↔ sat ψ := by
  constructor
  · rintro ⟨w, hw⟩
    rw [eval_mapVars] at hw
    exact ⟨_, hw⟩
  · rintro ⟨u, hu⟩
    refine ⟨fun y => if o ≤ y then u (y - o) else false, ?_⟩
    rw [eval_mapVars]
    show eval (fun x => if o ≤ x + o then u (x + o - o) else false) ψ = true
    rw [eval_congr ψ (?_ : ∀ x ∈ vars ψ,
      (if o ≤ x + o then u (x + o - o) else false) = u x)]
    · exact hu
    · intro x _
      rw [if_pos (Nat.le_add_left o x), Nat.add_sub_cancel]

/-- `ψ` shifted onto a signature disjoint from `φ` (every variable bumped above
    every variable of `φ`). -/
def psiS (φ ψ : Formula Nat) : Formula Nat := mapVars (· + (maxList (vars φ) + 1)) ψ

theorem sat_psiS (φ ψ : Formula Nat) : sat (psiS φ ψ) ↔ sat ψ := by
  unfold psiS; exact sat_shift _ ψ

theorem psiS_disjoint (φ ψ : Formula Nat) : ∀ x ∈ vars φ, x ∉ vars (psiS φ ψ) := by
  intro x hx hxψ
  have h1 : x ≤ maxList (vars φ) := le_maxList hx
  unfold psiS at hxψ
  rw [vars_mapVars] at hxψ
  rcases List.mem_map.mp hxψ with ⟨z, _, hz⟩
  have hz' : z + (maxList (vars φ) + 1) = x := hz
  omega

/-- Strong erotetic implication as a decision problem. -/
def StrongEIP : Problem IInst := fun p => StrongEI p.1 p.2.1 p.2.2

/-- The strong-EI fresh atom (one above `φ`'s and the shifted `ψ`'s variables). -/
def dS (φ ψ : Formula Nat) : Nat := fresh φ (psiS φ ψ)

/-- **The strong-EI gadget** (Prop 6.5 as a function). -/
def gadS (p : Formula Nat × Formula Nat) : IInst :=
  ([p.1],
   [var (dS p.1 p.2), var (dS p.1 p.2 + 1)],
   [var (dS p.1 p.2), var (dS p.1 p.2 + 1), conj p.1 (psiS p.1 p.2)])

theorem gadS_correct (p : Formula Nat × Formula Nat) : SU p ↔ StrongEIP (gadS p) := by
  obtain ⟨φ, ψ⟩ := p
  have hde : dS φ ψ ≠ dS φ ψ + 1 := by omega
  show (sat φ ∧ ¬ sat ψ) ↔ StrongEI [φ] [var (dS φ ψ), var (dS φ ψ + 1)]
        [var (dS φ ψ), var (dS φ ψ + 1), conj φ (psiS φ ψ)]
  rw [reduce_strong_correct φ (psiS φ ψ) (dS φ ψ) (dS φ ψ + 1)
        (psiS_disjoint φ ψ) hde
        (fresh_not_mem_l φ (psiS φ ψ)) (fresh1_not_mem_l φ (psiS φ ψ))
        (fresh_not_mem_r φ (psiS φ ψ)) (fresh1_not_mem_r φ (psiS φ ψ)),
      sat_psiS]

/-- **The strong-EI gadget, packaged.**  `FSat-Unsat ≤ₘ Imˢ`. -/
theorem su_reduces_strongEI : SU ≤ₘ StrongEIP := ⟨gadS, gadS_correct⟩

/-! ### Strong erotetic implication is `d.r.e.`-complete -/

/-- **Membership** (Prop 6.7).  `Imˢ` is `d.r.e.`: the minuend is the monotone
    part `Im` and the subtracted set is the defeater clause `∃ Y ⊊ dQ, X ⊨mc Y`
    (which, by the subset lemma, is a finite r.e. disjunction over `dQ`). -/
theorem strongEI_dre
    (hIm : 𝒞.re (fun p : IInst => EI p.1 p.2.1 p.2.2))
    (hDef : 𝒞.re (fun p : IInst => ∃ Y, ProperSub Y p.2.1 ∧ mcEntails p.1 Y)) :
    𝒞.dre StrongEIP := by
  refine ⟨fun p => EI p.1 p.2.1 p.2.2,
    fun p => ∃ Y, ProperSub Y p.2.1 ∧ mcEntails p.1 Y, hIm, hDef, fun p => ?_⟩
  show StrongEI p.1 p.2.1 p.2.2 ↔
    (EI p.1 p.2.1 p.2.2 ∧ ¬ ∃ Y, ProperSub Y p.2.1 ∧ mcEntails p.1 Y)
  unfold StrongEI
  constructor
  · rintro ⟨hei, hdef⟩
    exact ⟨hei, fun ⟨Y, hps, hmc⟩ => hdef Y hps hmc⟩
  · rintro ⟨hei, hnd⟩
    exact ⟨hei, fun Y hps hmc => hnd ⟨Y, hps, hmc⟩⟩

/-- **Theorem 6.9, strong-EI half, relative to `𝒞`.**  As for evocation: the
    mechanized gadget `su_reduces_strongEI` plus membership and the cited
    `d.r.e.`-completeness of `FSat-Unsat` give `Imˢ` `d.r.e.`-complete. -/
theorem strongEI_dreComplete
    (hSU : DReComplete 𝒞 SU)
    (hIm : 𝒞.re (fun p : IInst => EI p.1 p.2.1 p.2.2))
    (hDef : 𝒞.re (fun p : IInst => ∃ Y, ProperSub Y p.2.1 ∧ mcEntails p.1 Y)) :
    DReComplete 𝒞 StrongEIP :=
  hSU.of_reduction (strongEI_dre hIm hDef) su_reduces_strongEI

end Erotetic.Difference
