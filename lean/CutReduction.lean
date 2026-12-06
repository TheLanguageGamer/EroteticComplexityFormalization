/-
  A1 — a *syntactic* cut-elimination reduction for the restricted erotetic cut.

  `Composition.regNarrow_strong_cut` proves the restricted erotetic cut by
  reasoning about the semantic relation `Imˢ` (valuations).  Here we instead work
  on **derivations**: we show the restricted erotetic cut is admissible by an
  explicit transformation of the premises of the `(⇒ˢ)` rule, bottoming out in
  *base* cuts — the declarative cut of `G`, which is admissible (Fact 2,
  Gentzen).  This is the proof-theoretic content the report's §8.1 left open
  ("a syntactic cut-elimination reduction … by rewriting derivations").

  The reduction is parametric over the base calculus, exactly as Fact 2
  licenses (mirroring the B1 methodology of `Parametric.lean`): a `Base` carries
  a multiple-conclusion derivability relation closed under the admissible
  structural rules of `G3cp` — membership-monotone cedents (weakening + exchange
  + contraction) and an admissible `cut`.  Classical `G` is the intended
  instance; `semBase` (semantic validity) witnesses non-vacuity, and by
  completeness agrees with `G` on derivable sequents.

  The terminating structural measure of the elimination is the recursion of the
  multiplicative multi-cut `Base.mc_cut` on the list of intermediate answers.
-/
import Erotetic.Composition

namespace Erotetic

variable {V : Type}

/-! ### Small list helpers (Mathlib-free) -/

/-- Inserting a second element preserves membership of a `cons` list. -/
theorem mem_cons_cons_of_mem_cons {q c : Formula V} {X : List (Formula V)}
    {x : Formula V} (hx : x ∈ q :: X) : x ∈ q :: c :: X := by
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact List.mem_cons.mpr (Or.inl rfl)
  · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hx')))

/-- Membership of a singleton list is equality. -/
theorem eq_of_mem_singleton {a b : Formula V} (h : a ∈ [b]) : a = b := by
  rcases List.mem_cons.mp h with rfl | h'
  · rfl
  · simp at h'

/-! ### A base sequent calculus interface -/

/-- A **base sequent calculus**: a multiple-conclusion derivability relation
    closed under the operations the erotetic cut reduction needs.  These are
    precisely the *admissible* rules of `G3cp` (Fact 2): initial sequents are
    derivable; cedents are membership-monotone (weakening, exchange and
    contraction, all at once); and **cut is admissible**.

    Classical `G` is the intended instance (the structural rules are its
    height-preserving admissibilities and the Hauptsatz); `semBase` below is a
    concrete instance, witnessing that the interface is consistent. -/
structure Base (V : Type) where
  /-- `Γ ⊢ Δ`. -/
  Drv  : List (Formula V) → List (Formula V) → Prop
  /-- Initial sequents. -/
  ax   : ∀ {Γ Δ : List (Formula V)} {a}, a ∈ Γ → a ∈ Δ → Drv Γ Δ
  /-- Weakening + exchange + contraction on both cedents. -/
  mono : ∀ {Γ Γ' Δ Δ' : List (Formula V)},
           Drv Γ Δ → (∀ x ∈ Γ, x ∈ Γ') → (∀ y ∈ Δ, y ∈ Δ') → Drv Γ' Δ'
  /-- Admissible cut (Fact 2). -/
  cut  : ∀ {Γ Δ : List (Formula V)} {a},
           Drv Γ (a :: Δ) → Drv (a :: Γ) Δ → Drv Γ Δ

/-- **Multiplicative multi-cut.**  Cut a whole list `cs` of formulas that are
    simultaneously available on the right of `Γ ⊢ cs, Δ` and each provable on the
    left (`Γ, c ⊢ Δ`).  The reduction's terminating measure: structural recursion
    on `cs`. -/
theorem Base.mc_cut (B : Base V) {Γ Δ : List (Formula V)} (cs : List (Formula V)) :
    B.Drv Γ (cs ++ Δ) → (∀ c ∈ cs, B.Drv (c :: Γ) Δ) → B.Drv Γ Δ := by
  induction cs with
  | nil => intro h _; exact h
  | cons c cs ih =>
      intro h hcut
      have hL : B.Drv Γ (c :: (cs ++ Δ)) := h
      have hp : B.Drv (c :: Γ) (cs ++ Δ) :=
        B.mono (hcut c (List.mem_cons.mpr (Or.inl rfl)))
          (fun x hx => hx) (fun y hy => List.mem_append.mpr (Or.inr hy))
      exact ih (B.cut hL hp) (fun q hq => hcut q (List.mem_cons.mpr (Or.inr hq)))

/-- The **semantic base**: validity `⊨mc` as a base calculus.  Cut, the
    structural rules and initial sequents are all sound, so the `Base` interface
    is non-vacuous; by completeness (Fact 2) it agrees with `G` on derivable
    sequents. -/
def semBase (V : Type) : Base V where
  Drv := mcEntails
  ax := by
    intro Γ Δ a haΓ haΔ v hv
    exact ⟨a, haΔ, hv a haΓ⟩
  mono := by
    intro Γ Γ' Δ Δ' h hΓ hΔ v hv
    obtain ⟨y, hy, hey⟩ := h v (fun x hx => hv x (hΓ x hx))
    exact ⟨y, hΔ y hy, hey⟩
  cut := by
    intro Γ Δ a h1 h2 v hv
    obtain ⟨y, hy, hey⟩ := h1 v hv
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact h2 v (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hey
        · exact hv x hx')
    · exact ⟨y, hy', hey⟩

/-! ### The erotetic rule as a derivation-level predicate -/

section
variable [DecidableEq V] (B : Base V)

/-- `SEI ⊢ X ; Q ⇒ R` (full erotetic implication, derivation form): the positive
    premises of the `(⇒)` rule are base-derivable — I1 the forward soundness, I2
    each answer of `R` narrowing `Q` to `dQ ∖ {a}`. -/
def ImSeq (X dQ dQ1 : List (Formula V)) : Prop :=
  (∀ a ∈ dQ, B.Drv (a :: X) dQ1) ∧
  (∀ b ∈ dQ1, ∃ a ∈ dQ, B.Drv (b :: X) (rem a dQ))

/-- `SEI ⊢ X ; Q ⇒ˢ R`: the `(⇒ˢ)` rule applies — its positive premises are
    base-derivable and its negative premises (I3) base-*un*derivable. -/
def StrongImSeq (X dQ dQ1 : List (Formula V)) : Prop :=
  ImSeq B X dQ dQ1 ∧ (∀ a ∈ dQ, ¬ B.Drv X (rem a dQ))

/-- Syntactic `RegNarrow`: every right premise narrowing `P` to some `dP ∖ {a}`
    is derivably a narrowing to a *single* answer.  The derivation-level form of
    `Composition.RegNarrow`. -/
def RegNarrowSeq (X dP : List (Formula V)) : Prop :=
  ∀ φ : Formula V,
    (∃ a ∈ dP, B.Drv (φ :: X) (rem a dP)) → (∃ p ∈ dP, B.Drv (φ :: X) [p])

/-- **A1 — the restricted erotetic cut, eliminated syntactically.**  Given `(⇒ˢ)`
    derivations of `X;Q ⇒ˢ P` and `X;P ⇒ˢ R` with `P` `RegNarrow`, we *construct*
    a `(⇒ˢ)` derivation of `X;Q ⇒ˢ R` by transforming the premises:

    * **I1** (forward) composes by the multiplicative multi-cut `Base.mc_cut`
      over the answers of `P` — `forward_compose` as a derivation transformation;
    * **I2** routes each answer of `R` through a *single* answer of `P` (licensed
      by `RegNarrowSeq`) and then through `Q` by one base `cut`;
    * **I3** is inherited verbatim from the first premise (it depends only on
      `(Q, X)`).

    Every cut used is a base cut (Fact 2); no erotetic cut is assumed.  Parametric
    over any `Base`. -/
theorem strong_seq_cut {X dQ dP dR : List (Formula V)}
    (hrn : RegNarrowSeq B X dP)
    (h1 : StrongImSeq B X dQ dP) (h2 : StrongImSeq B X dP dR) :
    StrongImSeq B X dQ dR := by
  obtain ⟨⟨h1f, h1b⟩, h1I3⟩ := h1
  obtain ⟨⟨h2f, h2b⟩, _⟩ := h2
  refine ⟨⟨?_, ?_⟩, h1I3⟩
  · -- I1: forward composition is the multi-cut over the answers of P.
    intro a ha
    refine B.mc_cut dP ?_ ?_
    · exact B.mono (h1f a ha) (fun x hx => hx)
        (fun y hy => List.mem_append.mpr (Or.inl hy))
    · intro p hp
      exact B.mono (h2f p hp) (fun x hx => mem_cons_cons_of_mem_cons hx)
        (fun y hy => hy)
  · -- I2: route C ∈ dR through a single answer p ∈ dP (RegNarrow), then one cut.
    intro C hC
    obtain ⟨p, hp, hCp⟩ := hrn C (h2b C hC)
    obtain ⟨a, ha, hpa⟩ := h1b p hp
    refine ⟨a, ha, ?_⟩
    have hL : B.Drv (C :: X) (p :: rem a dQ) :=
      B.mono hCp (fun x hx => hx)
        (fun y hy => by rw [eq_of_mem_singleton hy]; exact List.mem_cons.mpr (Or.inl rfl))
    have hR : B.Drv (p :: (C :: X)) (rem a dQ) :=
      B.mono hpa (fun x hx => mem_cons_cons_of_mem_cons hx) (fun y hy => hy)
    exact B.cut hL hR

end

/-! ### Faithfulness: the syntactic reduction recovers the semantic one -/

section
variable [DecidableEq V]

/-- Over the semantic base, syntactic `RegNarrow` is the semantic `RegNarrow`. -/
theorem regNarrowSeq_semBase_iff (X dP : List (Formula V)) :
    RegNarrowSeq (semBase V) X dP ↔ RegNarrow X dP := by
  constructor
  · intro h φ hφ
    obtain ⟨p, hp, hpp⟩ := h φ hφ
    exact ⟨p, hp, (mcEntails_singleton (φ :: X) p).mp hpp⟩
  · intro h φ hφ
    obtain ⟨p, hp, hpp⟩ := h φ hφ
    exact ⟨p, hp, (mcEntails_singleton (φ :: X) p).mpr hpp⟩

/-- Over the semantic base, the derivation-level `(⇒ˢ)` judgement coincides with
    the semantic relation `Imˢ` (this is the content of Theorem 3.1, here packaged
    via the subset lemma and the defeater characterisation). -/
theorem strongImSeq_semBase_iff (X dQ dQ1 : List (Formula V))
    (hnd : dQ.Nodup) (hlen : 2 ≤ dQ.length) :
    StrongImSeq (semBase V) X dQ dQ1 ↔ StrongEI X dQ dQ1 := by
  constructor
  · rintro ⟨⟨hf, hb⟩, hI3⟩
    exact ⟨⟨hf, fun b hb' => (subset_lemma (b :: X) dQ hnd hlen).mpr (hb b hb')⟩,
      (strong_clause_iff X dQ hnd hlen).mpr hI3⟩
  · rintro ⟨⟨hf, hb⟩, hI3⟩
    exact ⟨⟨hf, fun b hb' => (subset_lemma (b :: X) dQ hnd hlen).mp (hb b hb')⟩,
      (strong_clause_iff X dQ hnd hlen).mp hI3⟩

/-- **Faithfulness.**  Instantiating the syntactic cut reduction at the semantic
    base recovers the semantic restricted cut `Composition.regNarrow_strong_cut`:
    the proof-theoretic and the semantic accounts agree. -/
theorem regNarrow_strong_cut_via_seq {X dQ dP dR : List (Formula V)}
    (hQnd : dQ.Nodup) (hQlen : 2 ≤ dQ.length)
    (hPnd : dP.Nodup) (hPlen : 2 ≤ dP.length)
    (hrn : RegNarrow X dP)
    (h1 : StrongEI X dQ dP) (h2 : StrongEI X dP dR) : StrongEI X dQ dR :=
  (strongImSeq_semBase_iff X dQ dR hQnd hQlen).mp
    (strong_seq_cut (semBase V)
      ((regNarrowSeq_semBase_iff X dP).mpr hrn)
      ((strongImSeq_semBase_iff X dQ dP hQnd hQlen).mpr h1)
      ((strongImSeq_semBase_iff X dP dR hPnd hPlen).mpr h2))

end

end Erotetic
