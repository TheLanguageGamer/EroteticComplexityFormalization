/-
  A1 — Composition of strong EI; a sound restricted erotetic cut.

  Strong EI is not transitive (Theorem 4.1).  This module isolates exactly the
  admissible part of an erotetic cut.

  Because the defeater clause I3 of `Imˢ(Q, X, R)` depends only on `(Q, X)`, the
  target's I3 is inherited from the first premise, and composition reduces to
  full EI `Im(Q, X, R)`.  We show:

  * `forward_compose` — the forward clause (I1) composes with *no* side
    condition (a multiple-conclusion cut on the base);
  * `strong_cut` — if the *second* step `P ⇒ R` is **regular**, strong EI
    composes: this is the restricted erotetic cut, with side condition
    `C(P) ≡` "the implication out of `P` is regular";
  * `strong_cut_binary` — a **binary intermediate** question `P` makes that
    regularity automatic (Prop. 5.1), so `|dP| = 2` is a sufficient `C(P)` purely
    on `P`.  The Theorem 4.1 witness has `|dP| = 3`, so the boundary is sharp at
    the binary level.

  Unlike the B1 results, these use the base's **cut**/composition, not just
  monotonicity; we prove the two cut lemmas directly for classical `mcEntails`.
-/
import Erotetic.Core

namespace Erotetic

variable {V : Type}

/-- A single-premise cut: from `C, X ⊢ b` and `b, X ⊢mc V'` infer `C, X ⊢mc V'`. -/
theorem entails_cut {X V' : List (Formula V)} {C b : Formula V}
    (h1 : entails (C :: X) b) (h2 : mcEntails (b :: X) V') : mcEntails (C :: X) V' := by
  intro v hv
  apply h2 v
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h1 v hv
  · exact hv x (List.mem_cons.mpr (Or.inr hx))

/-- **The forward clause composes unconditionally.**  A multiple-conclusion cut:
    if every answer of `Q` makes `P` sound and every answer of `P` makes `R`
    sound, then every answer of `Q` makes `R` sound. -/
theorem forward_compose {X dQ dP dR : List (Formula V)}
    (h1 : ∀ a ∈ dQ, mcEntails (a :: X) dP)
    (h2 : ∀ b ∈ dP, mcEntails (b :: X) dR) :
    ∀ a ∈ dQ, mcEntails (a :: X) dR := by
  intro a ha v hv
  obtain ⟨b, hb, hbv⟩ := h1 a ha v hv
  exact h2 b hb v (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hbv
    · exact hv x (List.mem_cons.mpr (Or.inr hx)))

/-- **A1 — the restricted erotetic cut.**  If `Q ⇒ˢ P` (strong) and the second
    step `P ⇒ R` is *regular*, then `Q ⇒ˢ R` (strong).  The side condition `C(P)`
    is the regularity of the implication out of the intermediate question — it
    routes each answer of `R` through a *single* answer of `P`, avoiding the
    union-of-subsets blow-up that breaks transitivity in general. -/
theorem strong_cut {X dQ dP dR : List (Formula V)}
    (h1 : StrongEI X dQ dP) (h2 : RegEI X dP dR) : StrongEI X dQ dR := by
  unfold StrongEI EI at h1 ⊢
  unfold RegEI at h2
  obtain ⟨⟨h1f, h1b⟩, h1def⟩ := h1
  obtain ⟨h2f, h2b⟩ := h2
  refine ⟨⟨forward_compose h1f h2f, ?_⟩, h1def⟩
  intro C hC
  obtain ⟨b, hb, hCb⟩ := h2b C hC
  obtain ⟨Y, hYprop, hbY⟩ := h1b b hb
  exact ⟨Y, hYprop, entails_cut hCb hbY⟩

/-- **A1, corollary (binary intermediate).**  When the intermediate question is
    binary, strong EI composes unconditionally: by Prop. 5.1 every implication out
    of a binary question is regular.  So `C(P) := |dP| = 2` is a sufficient side
    condition purely on `P`.  The non-transitivity witness (Theorem 4.1) has
    `|dP| = 3`, so this boundary cannot be pushed past the binary case. -/
theorem strong_cut_binary {X : List (Formula V)} {a b : Formula V}
    {dQ dR : List (Formula V)} (hab : a ≠ b)
    (h1 : StrongEI X dQ [a, b]) (h2 : StrongEI X [a, b] dR) : StrongEI X dQ dR := by
  obtain ⟨h2ei, _⟩ := h2
  exact strong_cut h1 ((binary_full_eq_regular X a b dR hab).mp h2ei)

/-! ### The maximal side condition `RegNarrow`

  `strong_cut` asks the *particular* second step `P ⇒ R` to be regular — a
  condition on `R`.  We now isolate the weakest condition on the intermediate
  question `P` (and the context `X`) **alone** that makes `P` a safe cut
  intermediate for *every* `Q` and `R`.

  That condition is `RegNarrow X dP`: every formula whose addition narrows `P` to
  a *proper* subset of its answers in fact narrows it to a *single* answer.
  Equivalently (by the subset lemma) every full — hence every strong — erotetic
  implication issuing from `P` is regular.  It is sufficient (`regNarrow_strong_cut`
  below), it is implied by `|dP| = 2` (`binary_regNarrow`, so it subsumes
  `strong_cut_binary`), and it is necessary over an expressive base: where it
  fails, composition fails on that very `P` (see `Necessity.C3_not_regNarrow`
  alongside `Necessity.strong_ei_not_transitive`). -/
section Maximal

variable [DecidableEq V]

/-- **The maximal side condition.**  `RegNarrow X dP`: every formula `φ` that
    narrows `dP` to a proper subset of its answers narrows it all the way to a
    single answer.  A property of the intermediate question and context alone. -/
def RegNarrow (X dP : List (Formula V)) : Prop :=
  ∀ φ : Formula V,
    (∃ a ∈ dP, mcEntails (φ :: X) (rem a dP)) → (∃ p ∈ dP, entails (φ :: X) p)

/-- Under `RegNarrow X dP`, every full erotetic implication out of `P` is regular:
    its multiple-conclusion backward clause collapses to a single-answer one
    (the subset lemma turns each proper-subset narrowing into a `rem`-narrowing,
    which `RegNarrow` collapses to a singleton). -/
theorem ei_regNarrow_regEI {X dP dR : List (Formula V)}
    (hnd : dP.Nodup) (hlen : 2 ≤ dP.length)
    (hrn : RegNarrow X dP) (h : EI X dP dR) : RegEI X dP dR := by
  obtain ⟨hf, hb⟩ := h
  exact ⟨hf, fun C hC => hrn C ((subset_lemma (C :: X) dP hnd hlen).mp (hb C hC))⟩

/-- **A1 — the maximal restricted erotetic cut.**  If the intermediate question
    `P` satisfies `RegNarrow X dP`, strong EI composes through `P` for *every*
    `Q` and `R`.  The side condition is now purely a property of `(P, X)`, so it
    is a genuine `C(P)`; `strong_cut` is the special case where the supplied
    second step is already regular. -/
theorem regNarrow_strong_cut {X dQ dP dR : List (Formula V)}
    (hnd : dP.Nodup) (hlen : 2 ≤ dP.length) (hrn : RegNarrow X dP)
    (h1 : StrongEI X dQ dP) (h2 : StrongEI X dP dR) : StrongEI X dQ dR := by
  obtain ⟨h2ei, _⟩ := h2
  exact strong_cut h1 (ei_regNarrow_regEI hnd hlen hrn h2ei)

/-- A binary intermediate satisfies `RegNarrow` automatically (Prop. 5.1): a
    proper subset of a two-element question is a singleton.  Hence
    `regNarrow_strong_cut` subsumes `strong_cut_binary`. -/
theorem binary_regNarrow {X : List (Formula V)} {a b : Formula V} (hab : a ≠ b) :
    RegNarrow X [a, b] := by
  intro φ hφ
  have hps : ∃ Y, ProperSub Y [a, b] ∧ mcEntails (φ :: X) Y :=
    (subset_lemma (φ :: X) [a, b] (by simp [hab]) (by simp)).mpr hφ
  exact (exists_mem_pair (fun c => entails (φ :: X) c)).mpr
    ((binary_backward (φ :: X) a b hab).mp hps)

end Maximal

end Erotetic
