/-
  A2 — Syntactic metatheory: conservativity, harmony, and analyticity of the
  erotetic layer.

  `SEI` extends the base calculus `G` with erotetic rules whose premises are
  *declarative* (base) sequents and whose conclusions are *erotetic* sequents
  `X ; Q ⇒ Q1`.  We make precise — and machine-check — the sense in which
  question-raising "adds no assertoric content":

  * **Conservativity** (`sei_conservative`).  The declarative fragment of `SEI`
    is exactly `G`: no declarative sequent becomes derivable that was not already
    derivable in the base.  Structurally, every erotetic rule *consumes*
    declarative judgements and *produces* an erotetic one, and nothing maps an
    erotetic judgement back to a declarative sequent.

  * **Harmony / inversion** (`erot_iff`, `erotS_iff`).  An erotetic judgement is
    derivable iff *exactly* its grounds — the rule's premises — hold; these
    coincide with the derivation-level `ImSeq`/`StrongImSeq` and hence, at the
    semantic base, with the relations `Im`/`Imˢ` of the report
    (`erotS_semBase_iff`, Theorem 3.1).  Introduction and elimination of the
    question operator are in balance: the conclusion carries neither more nor
    less than its premises.

  * **Analyticity** (`erotS_analytic`).  Every premise of an erotetic rule
    mentions only the vocabulary `X ∪ dQ ∪ dQ1` of its conclusion — the erotetic
    analogue of the subformula property.

  Everything is parametric over the base calculus (the `Base` interface of
  `CutReduction`).  The remaining A2 clause — termination of base proof search
  and countermodel construction for a failed search — is base-level (Fact 2)
  machinery: the same classical residue as A1's base Hauptsatz, with no erotetic
  content.  We do not claim a Prawitz-style normalization theorem (which needs
  the inductive base calculus and a reduction relation); harmony here is the
  inversion principle.
-/
import Erotetic.CutReduction

namespace Erotetic

variable {V : Type}

/-- The judgement forms of `SEI`: declarative sequents `Γ ⇒ Δ`, full erotetic
    sequents `X ; Q ⇒ Q1`, and strong erotetic sequents `X ; Q ⇒ˢ Q1`. -/
inductive Jud (V : Type) where
  | decl  : List (Formula V) → List (Formula V) → Jud V
  | erot  : List (Formula V) → List (Formula V) → List (Formula V) → Jud V
  | erotS : List (Formula V) → List (Formula V) → List (Formula V) → Jud V

variable [DecidableEq V]

/-- Derivability in `SEI` over a base calculus `B`.  The declarative layer is `B`
    itself; the erotetic rules `(⇒)` and `(⇒ˢ)` take *base* sequents as premises
    (exactly the `G ⊢ …` premises of §3) and produce erotetic conclusions.  No
    constructor sends an erotetic judgement to a declarative one — this layering
    is what makes the system conservative. -/
inductive SEIDrv (B : Base V) : Jud V → Prop where
  | base {Γ Δ} : B.Drv Γ Δ → SEIDrv B (.decl Γ Δ)
  | erot {X dQ dQ1} :
      (∀ a ∈ dQ, B.Drv (a :: X) dQ1) →
      (∀ b ∈ dQ1, ∃ a ∈ dQ, B.Drv (b :: X) (rem a dQ)) →
      SEIDrv B (.erot X dQ dQ1)
  | erotS {X dQ dQ1} :
      (∀ a ∈ dQ, B.Drv (a :: X) dQ1) →
      (∀ b ∈ dQ1, ∃ a ∈ dQ, B.Drv (b :: X) (rem a dQ)) →
      (∀ a ∈ dQ, ¬ B.Drv X (rem a dQ)) →
      SEIDrv B (.erotS X dQ dQ1)

/-! ### Conservativity -/

/-- **Conservativity.**  `SEI` proves no declarative sequent that `G` does not:
    the declarative fragment of `SEI` is exactly the base calculus.  (The erotetic
    rules produce only erotetic judgements, so on a `decl` goal the only
    applicable constructor is `base`.) -/
theorem sei_conservative (B : Base V) (Γ Δ : List (Formula V)) :
    SEIDrv B (.decl Γ Δ) ↔ B.Drv Γ Δ := by
  constructor
  · intro h; cases h with | base hb => exact hb
  · intro hb; exact .base hb

/-! ### Harmony: the erotetic judgement is equivalent to its grounds -/

/-- **Inversion / harmony for `(⇒)`.**  The full erotetic judgement is derivable
    iff its premises hold; equivalently it coincides with the derivation-level
    `ImSeq` (and, via conservativity, the premises may be read as base sequents). -/
theorem erot_iff (B : Base V) (X dQ dQ1 : List (Formula V)) :
    SEIDrv B (.erot X dQ dQ1) ↔ ImSeq B X dQ dQ1 := by
  constructor
  · intro h; cases h with | erot hf hb => exact ⟨hf, hb⟩
  · rintro ⟨hf, hb⟩; exact .erot hf hb

/-- **Inversion / harmony for `(⇒ˢ)`.**  The strong erotetic judgement is
    derivable iff exactly its grounds hold, coinciding with `StrongImSeq`. -/
theorem erotS_iff (B : Base V) (X dQ dQ1 : List (Formula V)) :
    SEIDrv B (.erotS X dQ dQ1) ↔ StrongImSeq B X dQ dQ1 := by
  constructor
  · intro h; cases h with | erotS hf hb hI3 => exact ⟨⟨hf, hb⟩, hI3⟩
  · rintro ⟨⟨hf, hb⟩, hI3⟩; exact .erotS hf hb hI3

/-- **Theorem 3.1 (strong case), assembled in the inductive presentation.**  Over
    the semantic base, the strong erotetic judgement is derivable iff the semantic
    relation `Imˢ` holds.  Together with `sei_conservative`, this is the precise
    sense in which the question layer is sound, complete, and conservative. -/
theorem erotS_semBase_iff (X dQ dQ1 : List (Formula V))
    (hnd : dQ.Nodup) (hlen : 2 ≤ dQ.length) :
    SEIDrv (semBase V) (.erotS X dQ dQ1) ↔ StrongEI X dQ dQ1 :=
  (erotS_iff (semBase V) X dQ dQ1).trans (strongImSeq_semBase_iff X dQ dQ1 hnd hlen)

/-! ### Analyticity -/

/-- **Analyticity of `(⇒ˢ)`.**  Every formula occurring in any premise of the
    erotetic rule — the forward premise `a, X ⇒ dQ1`, the backward premise
    `b, X ⇒ dQ ∖ {a}`, the defeater premise `X ⇒ dQ ∖ {a}` — already occurs in
    the conclusion's vocabulary `X ∪ dQ ∪ dQ1`.  The erotetic subformula
    property: the rule introduces no new material. -/
theorem erotS_analytic {X dQ dQ1 : List (Formula V)} {a b : Formula V}
    (ha : a ∈ dQ) (hb : b ∈ dQ1) :
    (∀ x ∈ a :: X, x ∈ X ++ dQ ++ dQ1) ∧
    (∀ x ∈ b :: X, x ∈ X ++ dQ ++ dQ1) ∧
    (∀ x ∈ rem a dQ, x ∈ X ++ dQ ++ dQ1) ∧
    (∀ x ∈ dQ1, x ∈ X ++ dQ ++ dQ1) := by
  have hX : ∀ x ∈ X, x ∈ X ++ dQ ++ dQ1 := fun x hx =>
    List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hx)))
  have hQ : ∀ x ∈ dQ, x ∈ X ++ dQ ++ dQ1 := fun x hx =>
    List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hx)))
  have hQ1 : ∀ x ∈ dQ1, x ∈ X ++ dQ ++ dQ1 := fun x hx => List.mem_append.mpr (Or.inr hx)
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, hQ1⟩
  · rcases List.mem_cons.mp hx with heq | hx'
    · rw [heq]; exact hQ a ha
    · exact hX x hx'
  · rcases List.mem_cons.mp hx with heq | hx'
    · rw [heq]; exact hQ1 b hb
    · exact hX x hx'
  · exact hQ x (mem_rem.mp hx).1

end Erotetic
