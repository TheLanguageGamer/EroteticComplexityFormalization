/-
  A1, necessity direction.

  Strong EI genuinely fails to compose unconditionally (Theorem 4.1), so the side
  condition in `Composition.strong_cut` / `strong_cut_binary` cannot be dropped.
  We mechanize this as a concrete witness over a finite Boolean model space — a
  monotone base `C3` on three "points" — exhibiting questions `Q, P, R` with
  `Imˢ(Q,∅,P)`, `Imˢ(P,∅,R)` but `¬Imˢ(Q,∅,R)`.  The intermediate `P` has
  `|dP| = 3`, matching the `|dP| = 2` sufficiency of `strong_cut_binary`: the
  binary boundary is sharp.

  To decide `StrongEI` on the concrete instance we replace its `∃Y`/`∀Y`
  quantifiers (over arbitrary subsets) by the finite `rem`-characterisations from
  the subset lemma (B1), giving a decidable surrogate `StrongEI_dec`.
-/
import Erotetic.Parametric

namespace Erotetic.Parametric

variable {D : Type} [DecidableEq D]

/-- A decidable surrogate for `StrongEI`, using the `dQ ∖ {a}` characterisations
    of the backward and defeater clauses (so the subset quantifiers become finite). -/
@[reducible] def StrongEI_dec (C : MC D) (X dQ dQ1 : List D) : Prop :=
  (∀ a ∈ dQ, C.Ent (a :: X) dQ1) ∧
  (∀ b ∈ dQ1, ∃ a ∈ dQ, C.Ent (b :: X) (rem a dQ)) ∧
  (∀ a ∈ dQ, ¬ C.Ent X (rem a dQ))

theorem strongEI_iff_dec (C : MC D) (X dQ dQ1 : List D)
    (hnd : dQ.Nodup) (hlen : 2 ≤ dQ.length) :
    StrongEI C X dQ dQ1 ↔ StrongEI_dec C X dQ dQ1 := by
  unfold StrongEI EI StrongEI_dec
  constructor
  · rintro ⟨⟨hf, hb⟩, hI3⟩
    exact ⟨hf, fun b hb' => (subset_lemma C (b :: X) dQ hnd hlen).mp (hb b hb'),
      (strong_clause_iff C X dQ hnd hlen).mp hI3⟩
  · rintro ⟨hf, hb, hI3d⟩
    exact ⟨⟨hf, fun b hb' => (subset_lemma C (b :: X) dQ hnd hlen).mpr (hb b hb')⟩,
      (strong_clause_iff C X dQ hnd hlen).mpr hI3d⟩

/-! ### A concrete three-point Boolean base witnessing non-transitivity -/

/-- Seven declaratives: the answers of `Q = {q1,q2}`, `P = {p1,p2,p3}`,
    `R = {r1,r2}`. -/
inductive Decl | q1 | q2 | p1 | p2 | p3 | r1 | r2
deriving DecidableEq

/-- The "region" of each declarative over the three points `0, 1, 2`. -/
def reg : Decl → Nat → Bool
  | .q1, n => n == 0
  | .q2, n => n == 1 || n == 2
  | .p1, n => n == 0
  | .p2, n => n == 1
  | .p3, n => n == 2
  | .r1, n => n == 0 || n == 1
  | .r2, n => n == 2

def pts : List Nat := [0, 1, 2]

/-- Classical multiple-conclusion entailment over the three-point model space. -/
@[reducible] def Ent3 (X Y : List Decl) : Prop :=
  ∀ pt ∈ pts, (∀ d ∈ X, reg d pt = true) → ∃ e ∈ Y, reg e pt = true

/-- The three-point base as a monotone `MC` (an instance of B1's framework). -/
@[reducible] def C3 : MC Decl :=
  { Ent := Ent3
    mono := by
      intro Z Y Y' h hsub pt hpt hZ
      obtain ⟨e, he, hre⟩ := h pt hpt hZ
      exact ⟨e, hsub e he, hre⟩ }

def Qw : List Decl := [Decl.q1, Decl.q2]
def Pw : List Decl := [Decl.p1, Decl.p2, Decl.p3]
def Rw : List Decl := [Decl.r1, Decl.r2]

/-- **A1, necessity (Theorem 4.1, mechanized).**  Strong EI is not transitive:
    `Imˢ(Q,∅,P)` and `Imˢ(P,∅,R)` hold but `Imˢ(Q,∅,R)` fails, over a monotone
    base.  The intermediate `P` has three answers, so the binary side condition
    of `strong_cut_binary` cannot be relaxed. -/
theorem strong_ei_not_transitive :
    StrongEI C3 [] Qw Pw ∧ StrongEI C3 [] Pw Rw ∧ ¬ StrongEI C3 [] Qw Rw := by
  refine ⟨?_, ?_, ?_⟩
  · exact (strongEI_iff_dec C3 [] Qw Pw (by decide) (by decide)).mpr (by decide)
  · exact (strongEI_iff_dec C3 [] Pw Rw (by decide) (by decide)).mpr (by decide)
  · intro h
    exact absurd ((strongEI_iff_dec C3 [] Qw Rw (by decide) (by decide)).mp h) (by decide)

/-! ### The witness fails the maximal side condition

  `Composition.regNarrow_strong_cut` makes strong EI compose through `P` whenever
  `P` satisfies `RegNarrow`.  The parametric `RegNarrow` below restates that
  condition over an abstract monotone base, and `C3_not_regNarrow` shows the same
  three-point intermediate `Pw` *fails* it: the answer `r1` (region `{0,1}`)
  narrows `Pw` to the two-element proper subset `{p1,p2}` but to no single
  answer.  Since strong EI also fails to compose through this very `Pw`
  (`strong_ei_not_transitive`), the `RegNarrow` side condition is tight — over an
  expressive base, exactly where it fails, composition fails. -/

/-- Parametric `RegNarrow` over a monotone base `C`: every `φ` that narrows `dP`
    to a proper subset narrows it to a singleton. -/
def RegNarrow (C : MC D) (X dP : List D) : Prop :=
  ∀ φ : D, (∃ a ∈ dP, C.Ent (φ :: X) (rem a dP)) → (∃ p ∈ dP, C.Ent (φ :: X) [p])

/-- **A1, necessity of the side condition.**  The three-point intermediate `Pw`
    fails `RegNarrow` over `C3`: `r1` narrows `Pw` to the proper subset `{p1,p2}`
    yet to no singleton.  With `strong_ei_not_transitive` (same `Pw`), this shows
    the `RegNarrow` hypothesis of `regNarrow_strong_cut` cannot be dropped:
    composition fails on precisely the `P` where `RegNarrow` does. -/
theorem C3_not_regNarrow : ¬ RegNarrow C3 [] Pw := by
  intro hrn
  exact absurd (hrn Decl.r1 (by decide)) (by decide)

end Erotetic.Parametric
