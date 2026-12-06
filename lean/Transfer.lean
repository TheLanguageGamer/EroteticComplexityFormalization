/-
  The parametric transfer theorem (Theorem 5.2), abstractly.

  §6.1–§6.2 read each relation, through the subset lemma, as a *bounded Boolean
  combination of base-consequence checks*.  §6.5 says this is the whole story:
  whenever the base consequence `⊢mc` is decided within a class `𝒦` closed under
  (bounded) Boolean combinations, the monotone relations land in `𝒦` and the
  defeasible ones in `𝒦 ∧ co-𝒦` — the differences of two `𝒦` sets.

  We make this one theorem.  The relations' *rule-form* judgements `ImSEI`,
  `ESEI`, `StrongSEI` (`Adequacy`) are precisely those bounded normal forms —
  total predicates, no well-formedness needed — so we prove the transfer over
  them, from a single hypothesis `hbase : 𝒦.mem (the base check)`:

    * `imSEI_mem`, `regEI_mem`   — `Im, Imʳ ∈ 𝒦`;
    * `eSEI_diff`, `strongSEI_diff` — `E, Imˢ ∈ 𝒦 ∧ co-𝒦`.

  On questions, B1(b) (`imSEI_iff_EI`, `eSEI_iff_Evokes`, `strongSEI_iff_StrongEI`)
  identifies these judgements with the relations, so the memberships are the
  relations'.  The two endpoints that are separately machine-checked are exactly
  the instances of this theorem: `𝒦 = decidable` (the floor below, and
  `Decidability.lean`) and `𝒦 = Σ⁰₁`/`re` (`Difference.lean`, where `𝒦 ∧ co-𝒦`
  is `d.r.e.`).

  The closure operators `𝒦` must carry are exactly those the normal forms use:
  pullback along a map (treating the base check as a black box), binary
  conjunction, and bounded quantification over the answer lists.  "Polynomial"
  is dropped — we track the Boolean-combination *level*, not the cost — exactly
  as the report separates the two.
-/
import Erotetic.Adequacy

namespace Erotetic.Parametric

variable {D : Type} [DecidableEq D]

/-! ### An abstract class closed under bounded Boolean combinations -/

/-- A class of decision problems closed under the operations the normal forms of
    §6.1 use: pullback along a map, binary conjunction, and bounded universal and
    existential quantification over a (instance-dependent) list. -/
structure CClass where
  /-- Membership of a problem (a predicate over any instance type) in the class. -/
  mem : ∀ {α : Type}, (α → Prop) → Prop
  /-- Closure under pullback: a problem reducing to a member is a member. -/
  pull : ∀ {α β : Type} {P : α → Prop} {Q : β → Prop} (f : α → β),
           (∀ x, P x ↔ Q (f x)) → mem Q → mem P
  /-- Closure under binary conjunction. -/
  and_mem : ∀ {α : Type} {P Q : α → Prop}, mem P → mem Q → mem (fun x => P x ∧ Q x)
  /-- Closure under bounded universal quantification over an instance's list. -/
  bAll_mem : ∀ {α β : Type} (g : α → List β) {R : α → β → Prop},
               mem (fun q : α × β => R q.1 q.2) → mem (fun a => ∀ b ∈ g a, R a b)
  /-- Closure under bounded existential quantification over an instance's list. -/
  bEx_mem : ∀ {α β : Type} (g : α → List β) {R : α → β → Prop},
               mem (fun q : α × β => R q.1 q.2) → mem (fun a => ∃ b ∈ g a, R a b)

variable (𝒦 : CClass)

/-- The difference class `𝒦 ∧ co-𝒦`: differences `A ∖ B` of two `𝒦` sets. -/
def CClass.diff {α : Type} (P : α → Prop) : Prop :=
  ∃ A B : α → Prop, 𝒦.mem A ∧ 𝒦.mem B ∧ ∀ x, P x ↔ (A x ∧ ¬ B x)

/-- The base consequence as a problem on sequents `(Γ, Δ)`. -/
def baseProb (Drv : List D → List D → Prop) : (List D × List D) → Prop :=
  fun r => Drv r.1 r.2

/-! ### The transfer theorem over the rule-form judgements -/

/-- `Im`/`Imˢ` instance type `(X, dQ, dQ1)`. -/
abbrev Tri (D : Type) := List D × List D × List D

omit [DecidableEq D] in
/-- A base check precomposed with any instance map is in `𝒦` — the black-box use
    of the base (every check below is `baseProb` pulled back along a projection). -/
theorem base_mem {α : Type} {Drv : List D → List D → Prop}
    (hbase : 𝒦.mem (baseProb Drv)) (f : α → List D × List D) :
    𝒦.mem (fun x => Drv (f x).1 (f x).2) :=
  𝒦.pull f (fun _ => Iff.rfl) hbase

/-- **`Im ∈ 𝒦`** (Theorem 5.2, monotone half).  The full erotetic rule is a
    conjunction of a bounded-∀ of base checks (I1) and a bounded-∀-∃ of base
    checks (I2′, the subset-lemma form). -/
theorem imSEI_mem {Drv : List D → List D → Prop} (hbase : 𝒦.mem (baseProb Drv)) :
    𝒦.mem (fun p : Tri D => ImSEI Drv p.1 p.2.1 p.2.2) := by
  have hc1 : 𝒦.mem (fun p : Tri D => ∀ a ∈ p.2.1, Drv (a :: p.1) p.2.2) :=
    𝒦.bAll_mem (g := fun (p : Tri D) => p.2.1)
      (R := fun (p : Tri D) (a : D) => Drv (a :: p.1) p.2.2)
      (base_mem 𝒦 hbase (fun (q : Tri D × D) => (q.2 :: q.1.1, q.1.2.2)))
  have hc2 : 𝒦.mem
      (fun p : Tri D => ∀ b ∈ p.2.2, ∃ a ∈ p.2.1, Drv (b :: p.1) (rem a p.2.1)) :=
    𝒦.bAll_mem (g := fun (p : Tri D) => p.2.2)
      (R := fun (p : Tri D) (b : D) => ∃ a ∈ p.2.1, Drv (b :: p.1) (rem a p.2.1))
      (𝒦.bEx_mem (g := fun (q : Tri D × D) => q.1.2.1)
        (R := fun (q : Tri D × D) (a : D) => Drv (q.2 :: q.1.1) (rem a q.1.2.1))
        (base_mem 𝒦 hbase
          (fun (s : (Tri D × D) × D) => (s.1.2 :: s.1.1.1, rem s.2 s.1.1.2.1))))
  exact 𝒦.and_mem hc1 hc2

omit [DecidableEq D] in
/-- **`Imʳ ∈ 𝒦`** (Theorem 5.2).  The regular rule's backward clause is
    single-conclusion (`[c]`), so already bounded — no subset lemma needed. -/
theorem regEI_mem {C : MC D} (hbase : 𝒦.mem (baseProb C.Ent)) :
    𝒦.mem (fun p : Tri D => RegEI C p.1 p.2.1 p.2.2) := by
  have hc1 : 𝒦.mem (fun p : Tri D => ∀ a ∈ p.2.1, C.Ent (a :: p.1) p.2.2) :=
    𝒦.bAll_mem (g := fun (p : Tri D) => p.2.1)
      (R := fun (p : Tri D) (a : D) => C.Ent (a :: p.1) p.2.2)
      (base_mem 𝒦 hbase (fun (q : Tri D × D) => (q.2 :: q.1.1, q.1.2.2)))
  have hc2 : 𝒦.mem (fun p : Tri D => ∀ b ∈ p.2.2, ∃ c ∈ p.2.1, C.Ent (b :: p.1) [c]) :=
    𝒦.bAll_mem (g := fun (p : Tri D) => p.2.2)
      (R := fun (p : Tri D) (b : D) => ∃ c ∈ p.2.1, C.Ent (b :: p.1) [c])
      (𝒦.bEx_mem (g := fun (q : Tri D × D) => q.1.2.1)
        (R := fun (q : Tri D × D) (c : D) => C.Ent (q.2 :: q.1.1) [c])
        (base_mem 𝒦 hbase (fun (s : (Tri D × D) × D) => (s.1.2 :: s.1.1.1, [s.2]))))
  exact 𝒦.and_mem hc1 hc2

omit [DecidableEq D] in
/-- **`E ∈ 𝒦 ∧ co-𝒦`** (Theorem 5.2, defeasible half).  Evocation is the positive
    check `X ⊢mc dQ` minus the defeater disjunction `∃ a ∈ dQ, X ⊢ {a}`. -/
theorem eSEI_diff {Drv : List D → List D → Prop} (hbase : 𝒦.mem (baseProb Drv)) :
    𝒦.diff (fun p : List D × List D => ESEI Drv p.1 p.2) := by
  refine ⟨fun p => Drv p.1 p.2, fun p => ∃ a ∈ p.2, Drv p.1 [a], hbase, ?_, ?_⟩
  · exact 𝒦.bEx_mem (g := fun (p : List D × List D) => p.2)
      (R := fun (p : List D × List D) (a : D) => Drv p.1 [a])
      (base_mem 𝒦 hbase (fun (q : (List D × List D) × D) => (q.1.1, [q.2])))
  · intro p
    unfold ESEI
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun ⟨a, ha, hc⟩ => h2 a ha hc⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun a ha hc => h2 ⟨a, ha, hc⟩⟩

/-- **`Imˢ ∈ 𝒦 ∧ co-𝒦`** (Theorem 5.2).  Strong implication is `Im` minus the
    defeater disjunction `∃ a ∈ dQ, X ⊢mc dQ∖{a}` (the subset-lemma form of I3). -/
theorem strongSEI_diff {Drv : List D → List D → Prop} (hbase : 𝒦.mem (baseProb Drv)) :
    𝒦.diff (fun p : Tri D => StrongSEI Drv p.1 p.2.1 p.2.2) := by
  refine ⟨fun p => ImSEI Drv p.1 p.2.1 p.2.2,
    fun p => ∃ a ∈ p.2.1, Drv p.1 (rem a p.2.1), imSEI_mem 𝒦 hbase, ?_, ?_⟩
  · exact 𝒦.bEx_mem (g := fun (p : Tri D) => p.2.1)
      (R := fun (p : Tri D) (a : D) => Drv p.1 (rem a p.2.1))
      (base_mem 𝒦 hbase (fun (q : Tri D × D) => (q.1.1, rem q.2 q.1.2.1)))
  · intro p
    unfold StrongSEI
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun ⟨a, ha, hc⟩ => h2 a ha hc⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun a ha hc => h2 ⟨a, ha, hc⟩⟩

/-! ### Instance: the decidable floor (`𝒦 = decidable`)

  A degenerate but reassuring instance — the §6.5 floor (cf. `Decidability.lean`):
  the decidable problems form such a class, so a decidable base consequence makes
  every rule-form judgement decidable, the transfer routing through the subset
  lemma exactly as for any other `𝒦`. -/

/-- The class of (classically) decidable problems. -/
def decidableCClass : CClass where
  mem P := Nonempty (DecidablePred P)
  pull := by
    intro α β P Q f h hQ
    obtain ⟨dQ⟩ := hQ
    exact ⟨fun x => match dQ (f x) with
      | isTrue hq => isTrue ((h x).mpr hq)
      | isFalse hq => isFalse (fun hp => hq ((h x).mp hp))⟩
  and_mem := by
    intro α P Q hP hQ
    obtain ⟨dP⟩ := hP; obtain ⟨dQ⟩ := hQ
    exact ⟨fun x => by haveI := dP x; haveI := dQ x; exact inferInstance⟩
  bAll_mem := by
    intro α β g R hR
    obtain ⟨dR⟩ := hR
    exact ⟨fun a => by
      haveI : DecidablePred (fun b => R a b) := fun b => dR (a, b)
      exact List.decidableBAll (fun b => R a b) (g a)⟩
  bEx_mem := by
    intro α β g R hR
    obtain ⟨dR⟩ := hR
    exact ⟨fun a => by
      haveI : DecidablePred (fun b => R a b) := fun b => dR (a, b)
      exact List.decidableBEx (fun b => R a b) (g a)⟩

/-- A difference of two decidable sets is decidable. -/
theorem diff_decidable {α : Type} {P : α → Prop} (h : decidableCClass.diff P) :
    Nonempty (DecidablePred P) := by
  obtain ⟨A, B, ⟨dA⟩, ⟨dB⟩, hP⟩ := h
  exact ⟨fun x => by haveI := dA x; haveI := dB x; exact decidable_of_iff _ (hP x).symm⟩

omit [DecidableEq D] in
/-- A decidable base relation is a decidable base problem. -/
theorem baseProb_decidable {Drv : List D → List D → Prop} [DecidableRel Drv] :
    decidableCClass.mem (baseProb Drv) :=
  ⟨fun r => inferInstanceAs (Decidable (Drv r.1 r.2))⟩

omit [DecidableEq D] in
/-- The evocation rule is decidable from a decidable base — the floor, as an
    instance of the transfer theorem. -/
theorem eSEI_decidable {Drv : List D → List D → Prop} [DecidableRel Drv] :
    Nonempty (DecidablePred (fun p : List D × List D => ESEI Drv p.1 p.2)) :=
  diff_decidable (eSEI_diff decidableCClass baseProb_decidable)

/-- The strong rule `(⇒ˢ)` is decidable from a decidable base. -/
theorem strongSEI_decidable {Drv : List D → List D → Prop} [DecidableRel Drv] :
    Nonempty (DecidablePred (fun p : Tri D => StrongSEI Drv p.1 p.2.1 p.2.2)) :=
  diff_decidable (strongSEI_diff decidableCClass baseProb_decidable)

/-- The full rule `(⇒)` is decidable from a decidable base. -/
theorem imSEI_decidable {Drv : List D → List D → Prop} [DecidableRel Drv] :
    decidableCClass.mem (fun p : Tri D => ImSEI Drv p.1 p.2.1 p.2.2) :=
  imSEI_mem decidableCClass baseProb_decidable

omit [DecidableEq D] in
/-- **The floor reaches the relation:** a decidable base consequence makes
    evocation decidable, via the transfer theorem and B1(b) (`eSEI_iff_Evokes`,
    which needs no well-formedness).  This re-derives `Decidability.Evokes.decidable`
    through the unified `CClass` route. -/
theorem evokes_decidable {C : MC D} [DecidableRel C.Ent] :
    Nonempty (DecidablePred (fun p : List D × List D => Evokes C p.1 p.2)) := by
  obtain ⟨d⟩ := eSEI_decidable (Drv := C.Ent)
  exact ⟨fun p => by
    haveI := d p
    exact decidable_of_iff _ (eSEI_iff_Evokes (soundComplete_self C) p.1 p.2)⟩

end Erotetic.Parametric
