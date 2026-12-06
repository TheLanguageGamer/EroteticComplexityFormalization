/-
  The first-order Imˢ reduction (§6.4, Proposition 6.8, strong-EI case).

  The propositional reductions of `Reductions.lean` lift *verbatim* to first-order
  logic for every relation **except** strong erotetic implication: the
  propositional model-combination lemma `sat_conj_disjoint` — "two formulas over
  disjoint signatures with a model each have a *joint* model" — is **false** in
  first-order logic (a cardinality clash: "exactly one element" and "at least two
  elements" are each satisfiable over disjoint signatures, yet share no model).
  Proposition 6.8 *repairs* the reduction by **relativising** each sentence to a
  fresh unary predicate, `φ̃ = ∃x (P x ∧ φ^P)`, so that a disjoint union of models
  exists.  The docs flag this repair as a remaining *paper* proof, distinct from
  the (already mechanized) recursion-theoretic relativisation lemma of
  `Difference.lean`.  This module mechanizes it.

  We build a self-contained **relational** first-order semantics (predicates of
  arbitrary arity, no function symbols, no constants, no equality — the fragment
  of `erotetic/firstorder.py`, which is already satisfiability-complete), the
  relativisation operator and its model theory, and assemble the strong-EI
  first-order reduction by reusing the *parametric* erotetic relations of
  `Erotetic.Parametric` instantiated at first-order consequence.

  Self-contained: Lean core only, no Mathlib.
-/
import Erotetic.Parametric

namespace Erotetic.FirstOrder

/-- Predicate symbols. -/
abbrev Sym := Nat
/-- Individual variables. -/
abbrev Var := Nat

/-- Relational first-order formulas.  An atom is a predicate symbol applied to a
    list of variables; arities are not tracked in the type (the interpretation
    is a relation on argument tuples), which keeps the syntax first-order without
    arity bookkeeping.  `all`/`ex` bind a variable. -/
inductive Form where
  | atom : Sym → List Var → Form
  | fls  : Form
  | neg  : Form → Form
  | conj : Form → Form → Form
  | disj : Form → Form → Form
  | impl : Form → Form → Form
  | all  : Var → Form → Form
  | ex   : Var → Form → Form
deriving DecidableEq

/-- A structure on domain `D`: an interpretation of each predicate symbol as a
    relation on argument tuples.  (The domain is `D` itself; it is nonempty
    because assignments `Var → D` are total functions.) -/
abbrev Struc (D : Type) := Sym → List D → Prop

/-- Pointwise update of an assignment. -/
def update {D} (e : Var → D) (x : Var) (d : D) : Var → D :=
  fun y => if y = x then d else e y

theorem update_self {D} (e : Var → D) (x : Var) (d : D) : update e x d x = d := by
  unfold update; exact if_pos rfl

theorem update_ne {D} (e : Var → D) {x y : Var} (d : D) (h : y ≠ x) :
    update e x d y = e y := by unfold update; exact if_neg h

/-- Satisfaction of a formula in a structure under an assignment. -/
def Sat {D : Type} (M : Struc D) (e : Var → D) : Form → Prop
  | .atom r args => M r (args.map e)
  | .fls         => False
  | .neg p       => ¬ Sat M e p
  | .conj p q    => Sat M e p ∧ Sat M e q
  | .disj p q    => Sat M e p ∨ Sat M e q
  | .impl p q    => Sat M e p → Sat M e q
  | .all x p     => ∀ d : D, Sat M (update e x d) p
  | .ex x p      => ∃ d : D, Sat M (update e x d) p

/-- A *sentence* is satisfiable iff it holds in some structure under some
    assignment (the assignment is immaterial for sentences, but carrying it
    keeps `Sat` uniform). -/
def SatS (φ : Form) : Prop := ∃ (D : Type) (M : Struc D) (e : Var → D), Sat M e φ

/-- A list of formulas has a common model. -/
def SatList (Z : List Form) : Prop :=
  ∃ (D : Type) (M : Struc D) (e : Var → D), ∀ z ∈ Z, Sat M e z

theorem satList_singleton (φ : Form) : SatList [φ] ↔ SatS φ := by
  constructor
  · rintro ⟨D, M, e, h⟩; exact ⟨D, M, e, h φ (by simp)⟩
  · rintro ⟨D, M, e, h⟩
    exact ⟨D, M, e, fun z hz => by rw [List.mem_singleton] at hz; subst hz; exact h⟩

/-! ### Free variables and the coincidence lemma -/

/-- The free variables of a formula. -/
def fv : Form → List Var
  | .atom _ args => args
  | .fls         => []
  | .neg p       => fv p
  | .conj p q    => fv p ++ fv q
  | .disj p q    => fv p ++ fv q
  | .impl p q    => fv p ++ fv q
  | .all x p     => (fv p).filter (fun y => decide (y ≠ x))
  | .ex x p      => (fv p).filter (fun y => decide (y ≠ x))

/-- **Coincidence in the assignment.**  `Sat` depends only on the values of the
    assignment at the free variables. -/
theorem Sat_fv_congr {D} (M : Struc D) :
    ∀ (φ : Form) {e e' : Var → D}, (∀ x ∈ fv φ, e x = e' x) → (Sat M e φ ↔ Sat M e' φ)
  | .atom r args, e, e', h => by
      show M r (args.map e) ↔ M r (args.map e')
      have : args.map e = args.map e' := by
        apply List.map_congr_left; intro x hx; exact h x hx
      rw [this]
  | .fls, _, _, _ => Iff.rfl
  | .neg p, e, e', h => by
      show (¬ Sat M e p) ↔ (¬ Sat M e' p); rw [Sat_fv_congr M p h]
  | .conj p q, e, e', h => by
      show (Sat M e p ∧ Sat M e q) ↔ (Sat M e' p ∧ Sat M e' q)
      rw [Sat_fv_congr M p (fun x hx => h x (List.mem_append.mpr (Or.inl hx))),
          Sat_fv_congr M q (fun x hx => h x (List.mem_append.mpr (Or.inr hx)))]
  | .disj p q, e, e', h => by
      show (Sat M e p ∨ Sat M e q) ↔ (Sat M e' p ∨ Sat M e' q)
      rw [Sat_fv_congr M p (fun x hx => h x (List.mem_append.mpr (Or.inl hx))),
          Sat_fv_congr M q (fun x hx => h x (List.mem_append.mpr (Or.inr hx)))]
  | .impl p q, e, e', h => by
      show (Sat M e p → Sat M e q) ↔ (Sat M e' p → Sat M e' q)
      rw [Sat_fv_congr M p (fun x hx => h x (List.mem_append.mpr (Or.inl hx))),
          Sat_fv_congr M q (fun x hx => h x (List.mem_append.mpr (Or.inr hx)))]
  | .all x p, e, e', h => by
      show (∀ d, Sat M (update e x d) p) ↔ (∀ d, Sat M (update e' x d) p)
      have key : ∀ d, Sat M (update e x d) p ↔ Sat M (update e' x d) p := by
        intro d
        apply Sat_fv_congr M p
        intro y hy
        by_cases hyx : y = x
        · subst hyx; rw [update_self, update_self]
        · rw [update_ne _ _ hyx, update_ne _ _ hyx]
          exact h y (by
            simp only [fv, List.mem_filter, decide_eq_true_eq]; exact ⟨hy, hyx⟩)
      exact ⟨fun H d => (key d).mp (H d), fun H d => (key d).mpr (H d)⟩
  | .ex x p, e, e', h => by
      show (∃ d, Sat M (update e x d) p) ↔ (∃ d, Sat M (update e' x d) p)
      have key : ∀ d, Sat M (update e x d) p ↔ Sat M (update e' x d) p := by
        intro d
        apply Sat_fv_congr M p
        intro y hy
        by_cases hyx : y = x
        · subst hyx; rw [update_self, update_self]
        · rw [update_ne _ _ hyx, update_ne _ _ hyx]
          exact h y (by
            simp only [fv, List.mem_filter, decide_eq_true_eq]; exact ⟨hy, hyx⟩)
      exact ⟨fun ⟨d, H⟩ => ⟨d, (key d).mp H⟩, fun ⟨d, H⟩ => ⟨d, (key d).mpr H⟩⟩

/-! ### Predicate symbols and predicate-coincidence -/

/-- The predicate symbols occurring in a formula. -/
def preds : Form → List Sym
  | .atom r _ => [r]
  | .fls      => []
  | .neg p    => preds p
  | .conj p q => preds p ++ preds q
  | .disj p q => preds p ++ preds q
  | .impl p q => preds p ++ preds q
  | .all _ p  => preds p
  | .ex _ p   => preds p

/-- **Coincidence in the structure.**  `Sat` depends only on the interpretation
    of the predicate symbols occurring in the formula. -/
theorem Sat_preds_congr {D} (e : Var → D) :
    ∀ (φ : Form) {M M' : Struc D}, (∀ r ∈ preds φ, M r = M' r) → (Sat M e φ ↔ Sat M' e φ)
  | .atom r args, M, M', h => by
      show M r (args.map e) ↔ M' r (args.map e)
      rw [h r (by simp [preds])]
  | .fls, _, _, _ => Iff.rfl
  | .neg p, M, M', h => by
      show (¬ Sat M e p) ↔ (¬ Sat M' e p); rw [Sat_preds_congr e p h]
  | .conj p q, M, M', h => by
      show (Sat M e p ∧ Sat M e q) ↔ (Sat M' e p ∧ Sat M' e q)
      rw [Sat_preds_congr e p (fun r hr => h r (List.mem_append.mpr (Or.inl hr))),
          Sat_preds_congr e q (fun r hr => h r (List.mem_append.mpr (Or.inr hr)))]
  | .disj p q, M, M', h => by
      show (Sat M e p ∨ Sat M e q) ↔ (Sat M' e p ∨ Sat M' e q)
      rw [Sat_preds_congr e p (fun r hr => h r (List.mem_append.mpr (Or.inl hr))),
          Sat_preds_congr e q (fun r hr => h r (List.mem_append.mpr (Or.inr hr)))]
  | .impl p q, M, M', h => by
      show (Sat M e p → Sat M e q) ↔ (Sat M' e p → Sat M' e q)
      rw [Sat_preds_congr e p (fun r hr => h r (List.mem_append.mpr (Or.inl hr))),
          Sat_preds_congr e q (fun r hr => h r (List.mem_append.mpr (Or.inr hr)))]
  | .all x p, M, M', h => by
      show (∀ d, Sat M (update e x d) p) ↔ (∀ d, Sat M' (update e x d) p)
      have key : ∀ d, Sat M (update e x d) p ↔ Sat M' (update e x d) p :=
        fun d => Sat_preds_congr (update e x d) p h
      exact ⟨fun H d => (key d).mp (H d), fun H d => (key d).mpr (H d)⟩
  | .ex x p, M, M', h => by
      show (∃ d, Sat M (update e x d) p) ↔ (∃ d, Sat M' (update e x d) p)
      have key : ∀ d, Sat M (update e x d) p ↔ Sat M' (update e x d) p :=
        fun d => Sat_preds_congr (update e x d) p h
      exact ⟨fun ⟨d, H⟩ => ⟨d, (key d).mp H⟩, fun ⟨d, H⟩ => ⟨d, (key d).mpr H⟩⟩

/-! ### Relativisation

  `guard P φ` restricts every quantifier of `φ` to the unary predicate `P`:
  `(∀x.φ)^P = ∀x (P x → φ^P)` and `(∃x.φ)^P = ∃x (P x ∧ φ^P)`.  The *relativised
  sentence* `rel P φ = ∃x (P x ∧ φ^P)` additionally asserts that the `P`-part is
  nonempty.  This is the syntactic repair of Proposition 6.8. -/

/-- Guard every quantifier of `φ` by the unary predicate `P`. -/
def guard (P : Sym) : Form → Form
  | .atom r args => .atom r args
  | .fls         => .fls
  | .neg p       => .neg (guard P p)
  | .conj p q    => .conj (guard P p) (guard P q)
  | .disj p q    => .disj (guard P p) (guard P q)
  | .impl p q    => .impl (guard P p) (guard P q)
  | .all x p     => .all x (.impl (.atom P [x]) (guard P p))
  | .ex x p      => .ex x (.conj (.atom P [x]) (guard P p))

/-- The relativised sentence `φ̃ = ∃x (P x ∧ φ^P)`. -/
def rel (P : Sym) (φ : Form) : Form := .ex 0 (.conj (.atom P [0]) (guard P φ))

/-- Relativisation does not change the free variables (each added guard `P x`
    occurs under the quantifier binding `x`). -/
theorem fv_guard (P : Sym) : ∀ φ : Form, fv (guard P φ) = fv φ
  | .atom _ _ => rfl
  | .fls => rfl
  | .neg p => by show fv (guard P p) = fv p; exact fv_guard P p
  | .conj p q => by
      show fv (guard P p) ++ fv (guard P q) = fv p ++ fv q
      rw [fv_guard P p, fv_guard P q]
  | .disj p q => by
      show fv (guard P p) ++ fv (guard P q) = fv p ++ fv q
      rw [fv_guard P p, fv_guard P q]
  | .impl p q => by
      show fv (guard P p) ++ fv (guard P q) = fv p ++ fv q
      rw [fv_guard P p, fv_guard P q]
  | .all x p => by
      show (x :: fv (guard P p)).filter (fun y => decide (y ≠ x))
          = (fv p).filter (fun y => decide (y ≠ x))
      rw [fv_guard P p, List.filter_cons_of_neg (by simp)]
  | .ex x p => by
      show (x :: fv (guard P p)).filter (fun y => decide (y ≠ x))
          = (fv p).filter (fun y => decide (y ≠ x))
      rw [fv_guard P p, List.filter_cons_of_neg (by simp)]

/-- A sentence (no free variables) has a relativisation that is again closed. -/
theorem fv_rel (P : Sym) (φ : Form) (hφ : fv φ = []) : fv (rel P φ) = [] := by
  show ((0 : Var) :: fv (guard P φ)).filter (fun y => decide (y ≠ (0 : Var))) = []
  rw [fv_guard P φ, hφ, List.filter_cons_of_neg (by simp), List.filter_nil]

/-- Every predicate symbol of `guard P φ` is either `P` or a symbol of `φ`. -/
theorem mem_preds_guard (P : Sym) :
    ∀ {φ : Form} {s : Sym}, s ∈ preds (guard P φ) → s = P ∨ s ∈ preds φ
  | .atom r _, s, h => by
      simp only [guard, preds, List.mem_singleton] at h ⊢; exact Or.inr h
  | .fls, s, h => by simp only [guard, preds, List.not_mem_nil] at h
  | .neg p, s, h => mem_preds_guard P (φ := p) h
  | .conj p q, s, h => by
      simp only [guard, preds, List.mem_append] at h ⊢
      rcases h with h | h
      · exact (mem_preds_guard P (φ := p) h).imp_right Or.inl
      · exact (mem_preds_guard P (φ := q) h).imp_right Or.inr
  | .disj p q, s, h => by
      simp only [guard, preds, List.mem_append] at h ⊢
      rcases h with h | h
      · exact (mem_preds_guard P (φ := p) h).imp_right Or.inl
      · exact (mem_preds_guard P (φ := q) h).imp_right Or.inr
  | .impl p q, s, h => by
      simp only [guard, preds, List.mem_append] at h ⊢
      rcases h with h | h
      · exact (mem_preds_guard P (φ := p) h).imp_right Or.inl
      · exact (mem_preds_guard P (φ := q) h).imp_right Or.inr
  | .all _ p, s, h => by
      simp only [guard, preds, List.mem_append, List.mem_singleton] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact mem_preds_guard P (φ := p) h
  | .ex _ p, s, h => by
      simp only [guard, preds, List.mem_append, List.mem_singleton] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact mem_preds_guard P (φ := p) h

/-- If `P` holds of every element then guarding by `P` is vacuous. -/
theorem Sat_guard_top {D} (M : Struc D) (P : Sym) (hP : ∀ d : D, M P [d]) :
    ∀ (φ : Form) (e : Var → D), Sat M e (guard P φ) ↔ Sat M e φ
  | .atom _ _, _ => Iff.rfl
  | .fls, _ => Iff.rfl
  | .neg p, e => by
      show (¬ Sat M e (guard P p)) ↔ (¬ Sat M e p); rw [Sat_guard_top M P hP p e]
  | .conj p q, e => by
      show (Sat M e (guard P p) ∧ Sat M e (guard P q)) ↔ (Sat M e p ∧ Sat M e q)
      rw [Sat_guard_top M P hP p e, Sat_guard_top M P hP q e]
  | .disj p q, e => by
      show (Sat M e (guard P p) ∨ Sat M e (guard P q)) ↔ (Sat M e p ∨ Sat M e q)
      rw [Sat_guard_top M P hP p e, Sat_guard_top M P hP q e]
  | .impl p q, e => by
      show (Sat M e (guard P p) → Sat M e (guard P q)) ↔ (Sat M e p → Sat M e q)
      rw [Sat_guard_top M P hP p e, Sat_guard_top M P hP q e]
  | .all x p, e => by
      show (∀ d, Sat M (update e x d) (Form.impl (Form.atom P [x]) (guard P p)))
          ↔ (∀ d, Sat M (update e x d) p)
      constructor
      · intro H d
        have hd : Sat M (update e x d) (Form.atom P [x]) := by
          show M P [(update e x d) x]; rw [update_self]; exact hP d
        exact (Sat_guard_top M P hP p (update e x d)).mp (H d hd)
      · intro H d _
        exact (Sat_guard_top M P hP p (update e x d)).mpr (H d)
  | .ex x p, e => by
      show (∃ d, Sat M (update e x d) (Form.conj (Form.atom P [x]) (guard P p)))
          ↔ (∃ d, Sat M (update e x d) p)
      constructor
      · rintro ⟨d, _, hg⟩
        exact ⟨d, (Sat_guard_top M P hP p (update e x d)).mp hg⟩
      · rintro ⟨d, H⟩
        refine ⟨d, ?_, (Sat_guard_top M P hP p (update e x d)).mpr H⟩
        show M P [(update e x d) x]; rw [update_self]; exact hP d

/-! ### The `P`-sub-structure and the restriction lemma

  `subStruc M P` is the relativised reduct: the structure on the sub-domain
  `{d // M P [d]}` interpreting each predicate by the same relation, restricted
  to argument tuples from the sub-domain.  The restriction lemma says guarding
  by `P` is satisfaction in this sub-structure. -/

/-- The reduct of `M` to the `P`-part. -/
def subStruc {D} (M : Struc D) (P : Sym) : Struc {d : D // M P [d]} :=
  fun r t => M r (t.map Subtype.val)

/-- **Restriction lemma.**  Satisfaction of `φ^P` in `M` along an assignment into
    the `P`-part equals satisfaction of `φ` in the `P`-sub-structure. -/
theorem Sat_guard_sub {D} (M : Struc D) (P : Sym) :
    ∀ (φ : Form) (e : Var → D) (e' : Var → {d : D // M P [d]}),
      (∀ y, e y = (e' y).val) → (Sat M e (guard P φ) ↔ Sat (subStruc M P) e' φ)
  | .atom r args, e, e', he => by
      show M r (args.map e) ↔ M r ((args.map e').map Subtype.val)
      have h : args.map e = (args.map e').map Subtype.val := by
        rw [List.map_map]; exact List.map_congr_left (fun y _ => he y)
      rw [h]
  | .fls, _, _, _ => Iff.rfl
  | .neg p, e, e', he => by
      show (¬ Sat M e (guard P p)) ↔ (¬ Sat (subStruc M P) e' p)
      rw [Sat_guard_sub M P p e e' he]
  | .conj p q, e, e', he => by
      show (Sat M e (guard P p) ∧ Sat M e (guard P q))
          ↔ (Sat (subStruc M P) e' p ∧ Sat (subStruc M P) e' q)
      rw [Sat_guard_sub M P p e e' he, Sat_guard_sub M P q e e' he]
  | .disj p q, e, e', he => by
      show (Sat M e (guard P p) ∨ Sat M e (guard P q))
          ↔ (Sat (subStruc M P) e' p ∨ Sat (subStruc M P) e' q)
      rw [Sat_guard_sub M P p e e' he, Sat_guard_sub M P q e e' he]
  | .impl p q, e, e', he => by
      show (Sat M e (guard P p) → Sat M e (guard P q))
          ↔ (Sat (subStruc M P) e' p → Sat (subStruc M P) e' q)
      rw [Sat_guard_sub M P p e e' he, Sat_guard_sub M P q e e' he]
  | .all x p, e, e', he => by
      show (∀ d : D, Sat M (update e x d) (Form.impl (Form.atom P [x]) (guard P p)))
          ↔ (∀ s : {d : D // M P [d]}, Sat (subStruc M P) (update e' x s) p)
      constructor
      · intro H s
        have hatom : Sat M (update e x s.val) (Form.atom P [x]) := by
          show M P [(update e x s.val) x]; rw [update_self]; exact s.property
        refine (Sat_guard_sub M P p (update e x s.val) (update e' x s) ?_).mp (H s.val hatom)
        intro y; by_cases hyx : y = x
        · subst hyx; rw [update_self, update_self]
        · rw [update_ne _ _ hyx, update_ne _ _ hyx]; exact he y
      · intro H d hatom
        have hd : M P [d] := by
          have h0 : M P [(update e x d) x] := hatom; rwa [update_self] at h0
        refine (Sat_guard_sub M P p (update e x d) (update e' x ⟨d, hd⟩) ?_).mpr (H ⟨d, hd⟩)
        intro y; by_cases hyx : y = x
        · subst hyx; rw [update_self, update_self]
        · rw [update_ne _ _ hyx, update_ne _ _ hyx]; exact he y
  | .ex x p, e, e', he => by
      show (∃ d : D, Sat M (update e x d) (Form.conj (Form.atom P [x]) (guard P p)))
          ↔ (∃ s : {d : D // M P [d]}, Sat (subStruc M P) (update e' x s) p)
      constructor
      · rintro ⟨d, hatom, hg⟩
        have hd : M P [d] := by
          have h0 : M P [(update e x d) x] := hatom; rwa [update_self] at h0
        refine ⟨⟨d, hd⟩, (Sat_guard_sub M P p (update e x d) (update e' x ⟨d, hd⟩) ?_).mp hg⟩
        intro y; by_cases hyx : y = x
        · subst hyx; rw [update_self, update_self]
        · rw [update_ne _ _ hyx, update_ne _ _ hyx]; exact he y
      · rintro ⟨s, hg⟩
        refine ⟨s.val, ?_, (Sat_guard_sub M P p (update e x s.val) (update e' x s) ?_).mpr hg⟩
        · show M P [(update e x s.val) x]; rw [update_self]; exact s.property
        · intro y; by_cases hyx : y = x
          · subst hyx; rw [update_self, update_self]
          · rw [update_ne _ _ hyx, update_ne _ _ hyx]; exact he y

/-! ### Relativisation preserves satisfiability (`rel P φ` ↔ `φ`)

  The first half of the repair: a sentence and its relativisation are
  equisatisfiable.  Forward, the `P`-part of a model of `φ̃` is a model of `φ`
  (restriction lemma); backward, interpreting `P` as the whole domain makes the
  guards vacuous (`Sat_guard_top`). -/

/-- `M` extended to interpret `P` as the full relation. -/
def topExt {D} (M : Struc D) (P : Sym) : Struc D :=
  fun r t => if r = P then True else M r t

theorem topExt_apply_self {D} (M : Struc D) (P : Sym) (t : List D) : topExt M P P t := by
  show (if P = P then True else M P t); rw [if_pos rfl]; trivial

theorem topExt_apply_ne {D} (M : Struc D) (P : Sym) {r : Sym} (h : r ≠ P) :
    topExt M P r = M r := by
  funext t; show (if r = P then True else M r t) = M r t; rw [if_neg h]

theorem SatS_rel_forward (P : Sym) (φ : Form) (hφ : fv φ = []) :
    SatS (rel P φ) → SatS φ := by
  rintro ⟨D, M, e, hSat⟩
  obtain ⟨d, hPd, hg⟩ := hSat
  have hMPd : M P [d] := by
    have h0 : M P [(update e 0 d) 0] := hPd; rwa [update_self] at h0
  have hclosed : fv (guard P φ) = [] := by rw [fv_guard]; exact hφ
  have hg' : Sat M (fun _ => d) (guard P φ) :=
    (Sat_fv_congr M (guard P φ) (e := update e 0 d) (e' := fun _ => d)
      (fun x hx => absurd (hclosed ▸ hx) (by simp))).mp hg
  exact ⟨{d : D // M P [d]}, subStruc M P, fun _ => ⟨d, hMPd⟩,
    (Sat_guard_sub M P φ (fun _ => d) (fun _ => ⟨d, hMPd⟩) (fun _ => rfl)).mp hg'⟩

theorem SatS_rel_backward (P : Sym) (φ : Form) (hP : P ∉ preds φ) :
    SatS φ → SatS (rel P φ) := by
  rintro ⟨D, M, e, hSat⟩
  refine ⟨D, topExt M P, e, ?_⟩
  have hPtop : ∀ d : D, topExt M P P [d] := fun d => topExt_apply_self M P [d]
  have hagree : ∀ r ∈ preds φ, M r = topExt M P r :=
    fun r hr => (topExt_apply_ne M P (fun h => hP (h ▸ hr))).symm
  have hM'φ : Sat (topExt M P) e φ := (Sat_preds_congr e φ hagree).mp hSat
  have hg : Sat (topExt M P) e (guard P φ) := (Sat_guard_top (topExt M P) P hPtop φ e).mpr hM'φ
  refine ⟨e 0, ?_, ?_⟩
  · show topExt M P P [(update e 0 (e 0)) 0]; rw [update_self]; exact hPtop (e 0)
  · have heq : update e 0 (e 0) = e := by
      funext y; by_cases h : y = 0
      · subst h; rw [update_self]
      · rw [update_ne _ _ h]
    rw [heq]; exact hg

/-- **Relativisation correctness.**  `φ̃` and `φ` are equisatisfiable. -/
theorem SatS_rel_iff (P : Sym) (φ : Form) (hφ : fv φ = []) (hP : P ∉ preds φ) :
    SatS (rel P φ) ↔ SatS φ :=
  ⟨SatS_rel_forward P φ hφ, SatS_rel_backward P φ hP⟩

/-! ### The disjoint-union model combination (the repair)

  The propositional model-combination lemma `Reductions.sat_conj_disjoint`
  ("disjoint-signature satisfiable formulas have a joint model") is **false** in
  first-order logic.  Its first-order replacement: relativise to fresh unary
  predicates and combine on the **disjoint union** of the two models, with `P`
  naming the left summand and `R` the right.  The `φ`-predicates are read off the
  left copy, the `ψ`-predicates off the right; disjointness of the signatures is
  what keeps the two halves from interfering. -/

theorem map_inl_inj {α β} : ∀ {l₁ l₂ : List α},
    l₁.map (@Sum.inl α β) = l₂.map Sum.inl → l₁ = l₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by
      simp only [List.map_cons, List.cons.injEq, Sum.inl.injEq] at h
      rw [h.1, map_inl_inj h.2]

theorem map_inr_inj {α β} : ∀ {l₁ l₂ : List β},
    l₁.map (@Sum.inr α β) = l₂.map Sum.inr → l₁ = l₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by
      simp only [List.map_cons, List.cons.injEq, Sum.inr.injEq] at h
      rw [h.1, map_inr_inj h.2]

/-- The disjoint-union structure on `Dφ ⊕ Dψ`: predicate `P` names the left part,
    `R` the right part, signature-`sφ` symbols are read off the left copy of
    `Mφ`, the rest off the right copy of `Mψ`. -/
def combine {Dφ Dψ} (Mφ : Struc Dφ) (Mψ : Struc Dψ) (P R : Sym) (sφ : List Sym) :
    Struc (Dφ ⊕ Dψ) :=
  fun r t =>
    if r = P then ∃ a, t = [Sum.inl a]
    else if r = R then ∃ b, t = [Sum.inr b]
    else if r ∈ sφ then ∃ tφ, t = tφ.map Sum.inl ∧ Mφ r tφ
    else ∃ tψ, t = tψ.map Sum.inr ∧ Mψ r tψ

theorem combine_P {Dφ Dψ} (Mφ : Struc Dφ) (Mψ : Struc Dψ) (P R : Sym) (sφ : List Sym)
    (t : List (Dφ ⊕ Dψ)) : combine Mφ Mψ P R sφ P t ↔ ∃ a, t = [Sum.inl a] := by
  unfold combine; rw [if_pos rfl]

theorem combine_R {Dφ Dψ} (Mφ : Struc Dφ) (Mψ : Struc Dψ) (P R : Sym) (sφ : List Sym)
    (hPR : P ≠ R) (t : List (Dφ ⊕ Dψ)) :
    combine Mφ Mψ P R sφ R t ↔ ∃ b, t = [Sum.inr b] := by
  unfold combine; rw [if_neg (fun h : R = P => hPR h.symm), if_pos rfl]

/-- **Left embedding.**  On the left injection, the combined structure satisfies
    `φ^P` iff `Mφ` satisfies `φ`. -/
theorem Sat_combine_left {Dφ Dψ} (Mφ : Struc Dφ) (Mψ : Struc Dψ) (P R : Sym) (sφ : List Sym) :
    ∀ (φ : Form), (∀ r ∈ preds φ, r ≠ P ∧ r ≠ R ∧ r ∈ sφ) →
      ∀ (eφ : Var → Dφ) (E : Var → Dφ ⊕ Dψ), (∀ y, E y = Sum.inl (eφ y)) →
        (Sat (combine Mφ Mψ P R sφ) E (guard P φ) ↔ Sat Mφ eφ φ) := by
  intro φ
  induction φ with
  | atom r args =>
      intro hsig eφ E he
      obtain ⟨hrP, hrR, hrS⟩ := hsig r (by simp [preds])
      show combine Mφ Mψ P R sφ r (args.map E) ↔ Mφ r (args.map eφ)
      have hmap : args.map E = (args.map eφ).map Sum.inl := by
        rw [List.map_map]; exact List.map_congr_left (fun y _ => he y)
      rw [hmap]; unfold combine; rw [if_neg hrP, if_neg hrR, if_pos hrS]
      constructor
      · rintro ⟨tφ, htφ, hM⟩; rw [map_inl_inj htφ]; exact hM
      · intro hM; exact ⟨args.map eφ, rfl, hM⟩
  | fls => intro _ _ _ _; exact Iff.rfl
  | neg p ih =>
      intro hsig eφ E he
      show (¬ Sat (combine Mφ Mψ P R sφ) E (guard P p)) ↔ (¬ Sat Mφ eφ p)
      rw [ih hsig eφ E he]
  | conj p q ihp ihq =>
      intro hsig eφ E he
      show (Sat (combine Mφ Mψ P R sφ) E (guard P p) ∧ Sat (combine Mφ Mψ P R sφ) E (guard P q))
          ↔ (Sat Mφ eφ p ∧ Sat Mφ eφ q)
      rw [ihp (fun r hr => hsig r (List.mem_append.mpr (Or.inl hr))) eφ E he,
          ihq (fun r hr => hsig r (List.mem_append.mpr (Or.inr hr))) eφ E he]
  | disj p q ihp ihq =>
      intro hsig eφ E he
      show (Sat (combine Mφ Mψ P R sφ) E (guard P p) ∨ Sat (combine Mφ Mψ P R sφ) E (guard P q))
          ↔ (Sat Mφ eφ p ∨ Sat Mφ eφ q)
      rw [ihp (fun r hr => hsig r (List.mem_append.mpr (Or.inl hr))) eφ E he,
          ihq (fun r hr => hsig r (List.mem_append.mpr (Or.inr hr))) eφ E he]
  | impl p q ihp ihq =>
      intro hsig eφ E he
      show (Sat (combine Mφ Mψ P R sφ) E (guard P p) → Sat (combine Mφ Mψ P R sφ) E (guard P q))
          ↔ (Sat Mφ eφ p → Sat Mφ eφ q)
      rw [ihp (fun r hr => hsig r (List.mem_append.mpr (Or.inl hr))) eφ E he,
          ihq (fun r hr => hsig r (List.mem_append.mpr (Or.inr hr))) eφ E he]
  | all x p ih =>
      intro hsig eφ E he
      show (∀ d : Dφ ⊕ Dψ, Sat (combine Mφ Mψ P R sφ) (update E x d)
                (Form.impl (Form.atom P [x]) (guard P p)))
          ↔ (∀ a : Dφ, Sat Mφ (update eφ x a) p)
      constructor
      · intro H a
        have hatom : Sat (combine Mφ Mψ P R sφ) (update E x (Sum.inl a)) (Form.atom P [x]) := by
          show combine Mφ Mψ P R sφ P [(update E x (Sum.inl a)) x]
          rw [update_self]; exact (combine_P Mφ Mψ P R sφ [Sum.inl a]).mpr ⟨a, rfl⟩
        refine (ih hsig (update eφ x a) (update E x (Sum.inl a)) ?_).mp (H (Sum.inl a) hatom)
        intro y; by_cases hyx : y = x
        · subst hyx; rw [update_self, update_self]
        · rw [update_ne _ _ hyx, update_ne _ _ hyx]; exact he y
      · intro H d hatom
        have hd : combine Mφ Mψ P R sφ P [d] := by
          have h0 : combine Mφ Mψ P R sφ P [(update E x d) x] := hatom
          rwa [update_self] at h0
        obtain ⟨a, ha⟩ := (combine_P Mφ Mψ P R sφ [d]).mp hd
        have ha' : d = Sum.inl a := by simpa using ha
        subst ha'
        refine (ih hsig (update eφ x a) (update E x (Sum.inl a)) ?_).mpr (H a)
        intro y; by_cases hyx : y = x
        · subst hyx; rw [update_self, update_self]
        · rw [update_ne _ _ hyx, update_ne _ _ hyx]; exact he y
  | ex x p ih =>
      intro hsig eφ E he
      show (∃ d : Dφ ⊕ Dψ, Sat (combine Mφ Mψ P R sφ) (update E x d)
                (Form.conj (Form.atom P [x]) (guard P p)))
          ↔ (∃ a : Dφ, Sat Mφ (update eφ x a) p)
      constructor
      · rintro ⟨d, hatom, hg⟩
        have hd : combine Mφ Mψ P R sφ P [d] := by
          have h0 : combine Mφ Mψ P R sφ P [(update E x d) x] := hatom
          rwa [update_self] at h0
        obtain ⟨a, ha⟩ := (combine_P Mφ Mψ P R sφ [d]).mp hd
        have ha' : d = Sum.inl a := by simpa using ha
        subst ha'
        refine ⟨a, (ih hsig (update eφ x a) (update E x (Sum.inl a)) ?_).mp hg⟩
        intro y; by_cases hyx : y = x
        · subst hyx; rw [update_self, update_self]
        · rw [update_ne _ _ hyx, update_ne _ _ hyx]; exact he y
      · rintro ⟨a, H⟩
        refine ⟨Sum.inl a, ?_, (ih hsig (update eφ x a) (update E x (Sum.inl a)) ?_).mpr H⟩
        · show combine Mφ Mψ P R sφ P [(update E x (Sum.inl a)) x]
          rw [update_self]; exact (combine_P Mφ Mψ P R sφ [Sum.inl a]).mpr ⟨a, rfl⟩
        · intro y; by_cases hyx : y = x
          · subst hyx; rw [update_self, update_self]
          · rw [update_ne _ _ hyx, update_ne _ _ hyx]; exact he y

/-- **Right embedding.**  On the right injection, the combined structure satisfies
    `ψ^R` iff `Mψ` satisfies `ψ`. -/
theorem Sat_combine_right {Dφ Dψ} (Mφ : Struc Dφ) (Mψ : Struc Dψ) (P R : Sym) (sφ : List Sym)
    (hPR : P ≠ R) :
    ∀ (ψ : Form), (∀ r ∈ preds ψ, r ≠ P ∧ r ≠ R ∧ r ∉ sφ) →
      ∀ (eψ : Var → Dψ) (E : Var → Dφ ⊕ Dψ), (∀ y, E y = Sum.inr (eψ y)) →
        (Sat (combine Mφ Mψ P R sφ) E (guard R ψ) ↔ Sat Mψ eψ ψ) := by
  intro ψ
  induction ψ with
  | atom r args =>
      intro hsig eψ E he
      obtain ⟨hrP, hrR, hrS⟩ := hsig r (by simp [preds])
      show combine Mφ Mψ P R sφ r (args.map E) ↔ Mψ r (args.map eψ)
      have hmap : args.map E = (args.map eψ).map Sum.inr := by
        rw [List.map_map]; exact List.map_congr_left (fun y _ => he y)
      rw [hmap]; unfold combine; rw [if_neg hrP, if_neg hrR, if_neg hrS]
      constructor
      · rintro ⟨tψ, htψ, hM⟩; rw [map_inr_inj htψ]; exact hM
      · intro hM; exact ⟨args.map eψ, rfl, hM⟩
  | fls => intro _ _ _ _; exact Iff.rfl
  | neg p ih =>
      intro hsig eψ E he
      show (¬ Sat (combine Mφ Mψ P R sφ) E (guard R p)) ↔ (¬ Sat Mψ eψ p)
      rw [ih hsig eψ E he]
  | conj p q ihp ihq =>
      intro hsig eψ E he
      show (Sat (combine Mφ Mψ P R sφ) E (guard R p) ∧ Sat (combine Mφ Mψ P R sφ) E (guard R q))
          ↔ (Sat Mψ eψ p ∧ Sat Mψ eψ q)
      rw [ihp (fun r hr => hsig r (List.mem_append.mpr (Or.inl hr))) eψ E he,
          ihq (fun r hr => hsig r (List.mem_append.mpr (Or.inr hr))) eψ E he]
  | disj p q ihp ihq =>
      intro hsig eψ E he
      show (Sat (combine Mφ Mψ P R sφ) E (guard R p) ∨ Sat (combine Mφ Mψ P R sφ) E (guard R q))
          ↔ (Sat Mψ eψ p ∨ Sat Mψ eψ q)
      rw [ihp (fun r hr => hsig r (List.mem_append.mpr (Or.inl hr))) eψ E he,
          ihq (fun r hr => hsig r (List.mem_append.mpr (Or.inr hr))) eψ E he]
  | impl p q ihp ihq =>
      intro hsig eψ E he
      show (Sat (combine Mφ Mψ P R sφ) E (guard R p) → Sat (combine Mφ Mψ P R sφ) E (guard R q))
          ↔ (Sat Mψ eψ p → Sat Mψ eψ q)
      rw [ihp (fun r hr => hsig r (List.mem_append.mpr (Or.inl hr))) eψ E he,
          ihq (fun r hr => hsig r (List.mem_append.mpr (Or.inr hr))) eψ E he]
  | all x p ih =>
      intro hsig eψ E he
      show (∀ d : Dφ ⊕ Dψ, Sat (combine Mφ Mψ P R sφ) (update E x d)
                (Form.impl (Form.atom R [x]) (guard R p)))
          ↔ (∀ b : Dψ, Sat Mψ (update eψ x b) p)
      constructor
      · intro H b
        have hatom : Sat (combine Mφ Mψ P R sφ) (update E x (Sum.inr b)) (Form.atom R [x]) := by
          show combine Mφ Mψ P R sφ R [(update E x (Sum.inr b)) x]
          rw [update_self]; exact (combine_R Mφ Mψ P R sφ hPR [Sum.inr b]).mpr ⟨b, rfl⟩
        refine (ih hsig (update eψ x b) (update E x (Sum.inr b)) ?_).mp (H (Sum.inr b) hatom)
        intro y; by_cases hyx : y = x
        · subst hyx; rw [update_self, update_self]
        · rw [update_ne _ _ hyx, update_ne _ _ hyx]; exact he y
      · intro H d hatom
        have hd : combine Mφ Mψ P R sφ R [d] := by
          have h0 : combine Mφ Mψ P R sφ R [(update E x d) x] := hatom
          rwa [update_self] at h0
        obtain ⟨b, hb⟩ := (combine_R Mφ Mψ P R sφ hPR [d]).mp hd
        have hb' : d = Sum.inr b := by simpa using hb
        subst hb'
        refine (ih hsig (update eψ x b) (update E x (Sum.inr b)) ?_).mpr (H b)
        intro y; by_cases hyx : y = x
        · subst hyx; rw [update_self, update_self]
        · rw [update_ne _ _ hyx, update_ne _ _ hyx]; exact he y
  | ex x p ih =>
      intro hsig eψ E he
      show (∃ d : Dφ ⊕ Dψ, Sat (combine Mφ Mψ P R sφ) (update E x d)
                (Form.conj (Form.atom R [x]) (guard R p)))
          ↔ (∃ b : Dψ, Sat Mψ (update eψ x b) p)
      constructor
      · rintro ⟨d, hatom, hg⟩
        have hd : combine Mφ Mψ P R sφ R [d] := by
          have h0 : combine Mφ Mψ P R sφ R [(update E x d) x] := hatom
          rwa [update_self] at h0
        obtain ⟨b, hb⟩ := (combine_R Mφ Mψ P R sφ hPR [d]).mp hd
        have hb' : d = Sum.inr b := by simpa using hb
        subst hb'
        refine ⟨b, (ih hsig (update eψ x b) (update E x (Sum.inr b)) ?_).mp hg⟩
        intro y; by_cases hyx : y = x
        · subst hyx; rw [update_self, update_self]
        · rw [update_ne _ _ hyx, update_ne _ _ hyx]; exact he y
      · rintro ⟨b, H⟩
        refine ⟨Sum.inr b, ?_, (ih hsig (update eψ x b) (update E x (Sum.inr b)) ?_).mpr H⟩
        · show combine Mφ Mψ P R sφ R [(update E x (Sum.inr b)) x]
          rw [update_self]; exact (combine_R Mφ Mψ P R sφ hPR [Sum.inr b]).mpr ⟨b, rfl⟩
        · intro y; by_cases hyx : y = x
          · subst hyx; rw [update_self, update_self]
          · rw [update_ne _ _ hyx, update_ne _ _ hyx]; exact he y

theorem SatS_conj_rel_forward (P R : Sym) (φ ψ : Form) (hφ : fv φ = []) (hψ : fv ψ = []) :
    SatS (Form.conj (rel P φ) (rel R ψ)) → SatS φ ∧ SatS ψ := by
  rintro ⟨D, M, e, hP, hR⟩
  exact ⟨SatS_rel_forward P φ hφ ⟨D, M, e, hP⟩, SatS_rel_forward R ψ hψ ⟨D, M, e, hR⟩⟩

theorem SatS_conj_rel_backward (P R : Sym) (φ ψ : Form)
    (hφ : fv φ = []) (hψ : fv ψ = []) (hPR : P ≠ R)
    (hPφ : P ∉ preds φ) (hRφ : R ∉ preds φ) (hPψ : P ∉ preds ψ) (hRψ : R ∉ preds ψ)
    (hdisj : ∀ r ∈ preds φ, r ∉ preds ψ) :
    SatS φ ∧ SatS ψ → SatS (Form.conj (rel P φ) (rel R ψ)) := by
  rintro ⟨⟨Dφ, Mφ, eφ, hφsat⟩, ⟨Dψ, Mψ, eψ, hψsat⟩⟩
  refine ⟨Dφ ⊕ Dψ, combine Mφ Mψ P R (preds φ), fun _ => Sum.inl (eφ 0), ?_, ?_⟩
  · -- Sat (rel P φ): witness inl (eφ 0)
    refine ⟨Sum.inl (eφ 0), ?_, ?_⟩
    · show combine Mφ Mψ P R (preds φ) P
            [(update (fun _ => Sum.inl (eφ 0)) 0 (Sum.inl (eφ 0))) 0]
      rw [update_self]; exact (combine_P Mφ Mψ P R (preds φ) [Sum.inl (eφ 0)]).mpr ⟨eφ 0, rfl⟩
    · have hsig : ∀ r ∈ preds φ, r ≠ P ∧ r ≠ R ∧ r ∈ preds φ :=
        fun r hr => ⟨fun h => hPφ (h ▸ hr), fun h => hRφ (h ▸ hr), hr⟩
      have hemb : Sat (combine Mφ Mψ P R (preds φ)) (fun y => Sum.inl (eφ y)) (guard P φ) :=
        (Sat_combine_left Mφ Mψ P R (preds φ) φ hsig eφ (fun y => Sum.inl (eφ y))
          (fun _ => rfl)).mpr hφsat
      have hclosed : fv (guard P φ) = [] := by rw [fv_guard]; exact hφ
      exact (Sat_fv_congr (combine Mφ Mψ P R (preds φ)) (guard P φ)
        (e := fun y => Sum.inl (eφ y))
        (e' := update (fun _ => Sum.inl (eφ 0)) 0 (Sum.inl (eφ 0)))
        (fun x hx => absurd (hclosed ▸ hx) (by simp))).mp hemb
  · -- Sat (rel R ψ): witness inr (eψ 0)
    refine ⟨Sum.inr (eψ 0), ?_, ?_⟩
    · show combine Mφ Mψ P R (preds φ) R
            [(update (fun _ => Sum.inl (eφ 0)) 0 (Sum.inr (eψ 0))) 0]
      rw [update_self]; exact (combine_R Mφ Mψ P R (preds φ) hPR [Sum.inr (eψ 0)]).mpr ⟨eψ 0, rfl⟩
    · have hsig : ∀ r ∈ preds ψ, r ≠ P ∧ r ≠ R ∧ r ∉ preds φ :=
        fun r hr => ⟨fun h => hPψ (h ▸ hr), fun h => hRψ (h ▸ hr), fun h => hdisj r h hr⟩
      have hemb : Sat (combine Mφ Mψ P R (preds φ)) (fun y => Sum.inr (eψ y)) (guard R ψ) :=
        (Sat_combine_right Mφ Mψ P R (preds φ) hPR ψ hsig eψ (fun y => Sum.inr (eψ y))
          (fun _ => rfl)).mpr hψsat
      have hclosed : fv (guard R ψ) = [] := by rw [fv_guard]; exact hψ
      exact (Sat_fv_congr (combine Mφ Mψ P R (preds φ)) (guard R ψ)
        (e := fun y => Sum.inr (eψ y))
        (e' := update (fun _ => Sum.inl (eφ 0)) 0 (Sum.inr (eψ 0)))
        (fun x hx => absurd (hclosed ▸ hx) (by simp))).mp hemb

/-- **The relativisation repair.**  Two relativised sentences over fresh,
    distinct unary predicates and disjoint signatures have a joint model iff each
    is satisfiable — the first-order replacement for `sat_conj_disjoint`. -/
theorem SatS_conj_rel_iff (P R : Sym) (φ ψ : Form)
    (hφ : fv φ = []) (hψ : fv ψ = []) (hPR : P ≠ R)
    (hPφ : P ∉ preds φ) (hRφ : R ∉ preds φ) (hPψ : P ∉ preds ψ) (hRψ : R ∉ preds ψ)
    (hdisj : ∀ r ∈ preds φ, r ∉ preds ψ) :
    SatS (Form.conj (rel P φ) (rel R ψ)) ↔ (SatS φ ∧ SatS ψ) :=
  ⟨SatS_conj_rel_forward P R φ ψ hφ hψ,
   SatS_conj_rel_backward P R φ ψ hφ hψ hPR hPφ hRφ hPψ hRψ hdisj⟩

/-! ### First-order consequence as a monotone base

  The erotetic relations are reused from `Erotetic.Parametric` instantiated at
  first-order multiple-conclusion consequence, so the boundary theorems
  (Props 5.1, 5.2) come for free; only the first-order *satisfiability* facts
  (the repair above) are new. -/

/-- First-order multiple-conclusion consequence: every model of all of `X`
    satisfies some member of `Y`, over every structure. -/
def foEnt (X Y : List Form) : Prop :=
  ∀ (D : Type) (M : Struc D) (e : Var → D), (∀ x ∈ X, Sat M e x) → ∃ y ∈ Y, Sat M e y

/-- First-order consequence is monotone in its conclusion list. -/
def foMC : Parametric.MC Form where
  Ent := foEnt
  mono := by
    intro Z Y Y' h hsub D M e hZ
    obtain ⟨y, hy, hSy⟩ := h D M e hZ
    exact ⟨y, hsub y hy, hSy⟩

theorem foMC_Ent (X Y : List Form) : foMC.Ent X Y = foEnt X Y := rfl

/-- `M` with the predicate `d` reinterpreted as the empty relation. -/
def falseExt {D} (M : Struc D) (d : Sym) : Struc D :=
  fun r t => if r = d then False else M r t

theorem falseExt_apply_self {D} (M : Struc D) (d : Sym) (t : List D) :
    ¬ falseExt M d d t := by show ¬ (if d = d then False else M d t); rw [if_pos rfl]; exact not_false

theorem falseExt_apply_ne {D} (M : Struc D) (d : Sym) {r : Sym} (h : r ≠ d) :
    M r = falseExt M d r := by
  funext t; show M r t = (if r = d then False else M r t); rw [if_neg h]

/-- **Fresh nullary predicate.**  A fresh `0`-ary predicate `d` is *not* a
    first-order consequence of `Z` exactly when `Z` has a model (set `d` false in
    it).  The first-order analogue of `Reductions.not_entails_fresh_var`. -/
theorem not_foEnt_fresh (Z : List Form) (d : Sym) (hd : ∀ z ∈ Z, d ∉ preds z) :
    ¬ foEnt Z [Form.atom d []] ↔ SatList Z := by
  constructor
  · intro h
    rcases Classical.em (SatList Z) with hsat | hns
    · exact hsat
    · exact absurd (fun D M e hZ => absurd ⟨D, M, e, hZ⟩ hns) h
  · rintro ⟨D, M, e, hmodel⟩ hfo
    have hmodel' : ∀ z ∈ Z, Sat (falseExt M d) e z := fun z hz =>
      (Sat_preds_congr e z (fun r hr => falseExt_apply_ne M d (fun h => hd z hz (h ▸ hr)))).mp
        (hmodel z hz)
    obtain ⟨y, hy, hSy⟩ := hfo D (falseExt M d) e hmodel'
    rw [List.mem_singleton] at hy; subst hy
    exact falseExt_apply_self M d [] hSy

/-- A common model of `[A∧B, A]` is exactly a model of `A∧B`. -/
theorem satList_pair_conj (A B : Form) :
    SatList [Form.conj A B, A] ↔ SatS (Form.conj A B) := by
  constructor
  · rintro ⟨D, M, e, h⟩; exact ⟨D, M, e, h (Form.conj A B) (by simp)⟩
  · rintro ⟨D, M, e, h⟩
    refine ⟨D, M, e, fun z hz => ?_⟩
    rcases Parametric.mem_pair.mp hz with rfl | rfl
    · exact h
    · exact h.1

/-- A symbol distinct from `P` and not in `φ`'s signature is not in `φ̃`'s. -/
theorem not_mem_preds_rel (P : Sym) (φ : Form) {d : Sym} (hdP : d ≠ P) (hdφ : d ∉ preds φ) :
    d ∉ preds (rel P φ) := by
  intro h
  simp only [rel, preds, List.mem_append, List.mem_singleton] at h
  rcases h with h | h
  · exact hdP h
  · rcases mem_preds_guard P h with h' | h'
    · exact hdP h'
    · exact hdφ h'

/-! ### The first-order strong-EI reduction (Proposition 6.8)

  `Sat-Unsat ≤ Imˢ` over first-order logic.  With `d, e` fresh nullary predicates
  and `P, R` fresh, distinct unary predicates over signatures disjoint from
  `φ, ψ` and each other, the instance `Q = ?{d,e}`, `X = {φ̃}`,
  `Q₁ = ?{d, e, φ̃ ∧ ψ̃}` (the relativised gadget) has `Imˢ(Q, X, Q₁)` iff `φ` is
  satisfiable and `ψ` is unsatisfiable.  This is the strong-EI case of
  Proposition 6.8 — the one relation whose propositional reduction does *not*
  lift verbatim — mechanized via the relativisation repair `SatS_conj_rel_iff`. -/
theorem reduce_strong_correct_fo (φ ψ : Form) (P R d e : Sym)
    (hφ : fv φ = []) (hψ : fv ψ = [])
    (hPR : P ≠ R) (hde : d ≠ e)
    (hPφ : P ∉ preds φ) (hRφ : R ∉ preds φ) (hPψ : P ∉ preds ψ) (hRψ : R ∉ preds ψ)
    (hdP : d ≠ P) (hdR : d ≠ R) (hdφ : d ∉ preds φ) (hdψ : d ∉ preds ψ)
    (heP : e ≠ P) (heR : e ≠ R) (heφ : e ∉ preds φ) (heψ : e ∉ preds ψ)
    (hdisj : ∀ r ∈ preds φ, r ∉ preds ψ) :
    Parametric.StrongEI foMC [rel P φ] [Form.atom d [], Form.atom e []]
        [Form.atom d [], Form.atom e [], Form.conj (rel P φ) (rel R ψ)]
      ↔ (SatS φ ∧ ¬ SatS ψ) := by
  -- the `d, e` premise lists used below are `d, e`-fresh
  have hfreshd : ∀ z ∈ [Form.conj (rel P φ) (rel R ψ), rel P φ], d ∉ preds z := by
    intro z hz
    rcases Parametric.mem_pair.mp hz with rfl | rfl
    · simp only [preds, List.mem_append, not_or]
      exact ⟨not_mem_preds_rel P φ hdP hdφ, not_mem_preds_rel R ψ hdR hdψ⟩
    · exact not_mem_preds_rel P φ hdP hdφ
  have hfreshe : ∀ z ∈ [Form.conj (rel P φ) (rel R ψ), rel P φ], e ∉ preds z := by
    intro z hz
    rcases Parametric.mem_pair.mp hz with rfl | rfl
    · simp only [preds, List.mem_append, not_or]
      exact ⟨not_mem_preds_rel P φ heP heφ, not_mem_preds_rel R ψ heR heψ⟩
    · exact not_mem_preds_rel P φ heP heφ
  -- the two defeater conjuncts: `φ̃` is unentailed by `d` (resp. `e`) iff `φ` is sat
  have hEd : ¬ foEnt [rel P φ] [Form.atom d []] ↔ SatS φ := by
    rw [not_foEnt_fresh [rel P φ] d (fun z hz => by
          rw [List.mem_singleton] at hz; subst hz; exact not_mem_preds_rel P φ hdP hdφ),
        satList_singleton, SatS_rel_iff P φ hφ hPφ]
  have hEe : ¬ foEnt [rel P φ] [Form.atom e []] ↔ SatS φ := by
    rw [not_foEnt_fresh [rel P φ] e (fun z hz => by
          rw [List.mem_singleton] at hz; subst hz; exact not_mem_preds_rel P φ heP heφ),
        satList_singleton, SatS_rel_iff P φ hφ hPφ]
  -- the regular relation collapses to "`φ̃ ∧ ψ̃` unsatisfiable", i.e. `¬(φ sat ∧ ψ sat)`
  have hReg : Parametric.RegEI foMC [rel P φ] [Form.atom d [], Form.atom e []]
        [Form.atom d [], Form.atom e [], Form.conj (rel P φ) (rel R ψ)]
      ↔ ¬ (SatS φ ∧ SatS ψ) := by
    unfold Parametric.RegEI
    simp only [foMC_Ent]
    constructor
    · rintro ⟨_, hbwd⟩ hsat
      obtain ⟨c, hc, hentc⟩ := hbwd (Form.conj (rel P φ) (rel R ψ)) (by simp)
      have hex : SatList [Form.conj (rel P φ) (rel R ψ), rel P φ] :=
        (satList_pair_conj (rel P φ) (rel R ψ)).mpr
          ((SatS_conj_rel_iff P R φ ψ hφ hψ hPR hPφ hRφ hPψ hRψ hdisj).mpr hsat)
      rcases Parametric.mem_pair.mp hc with rfl | rfl
      · exact (not_foEnt_fresh _ d hfreshd).mpr hex hentc
      · exact (not_foEnt_fresh _ e hfreshe).mpr hex hentc
    · intro hns
      refine ⟨?_, ?_⟩
      · intro a ha
        rcases Parametric.mem_pair.mp ha with rfl | rfl
        · intro D M g hv; exact ⟨Form.atom d [], by simp, hv (Form.atom d []) (by simp)⟩
        · intro D M g hv; exact ⟨Form.atom e [], by simp, hv (Form.atom e []) (by simp)⟩
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact ⟨Form.atom d [], by simp,
            fun D M g hv => ⟨Form.atom d [], by simp, hv (Form.atom d []) (by simp)⟩⟩
        · exact ⟨Form.atom e [], by simp,
            fun D M g hv => ⟨Form.atom e [], by simp, hv (Form.atom e []) (by simp)⟩⟩
        · refine ⟨Form.atom d [], by simp, ?_⟩
          rcases Classical.em (foEnt [Form.conj (rel P φ) (rel R ψ), rel P φ]
              [Form.atom d []]) with hc | hnc
          · exact hc
          · exact absurd ((SatS_conj_rel_iff P R φ ψ hφ hψ hPR hPφ hRφ hPψ hRψ hdisj).mp
              ((satList_pair_conj (rel P φ) (rel R ψ)).mp
                ((not_foEnt_fresh _ d hfreshd).mp hnc))) hns
  -- assemble through the parametric Proposition 5.2 at the first-order base
  have hde' : (Form.atom d [] : Form) ≠ Form.atom e [] := by
    intro h; injection h with hd _; exact hde hd
  rw [Parametric.binary_strong foMC [rel P φ] (Form.atom d []) (Form.atom e [])
        [Form.atom d [], Form.atom e [], Form.conj (rel P φ) (rel R ψ)] hde']
  simp only [foMC_Ent]
  rw [hReg, hEd, hEe]
  constructor
  · rintro ⟨hns, hsφ, _⟩; exact ⟨hsφ, fun hsψ => hns ⟨hsφ, hsψ⟩⟩
  · rintro ⟨hsφ, hnsψ⟩; exact ⟨fun h => hnsψ h.2, hsφ, hsφ⟩

/-! ### Non-vacuity sanity checks

  The semantics is meaningful: satisfiability is a non-trivial predicate, models
  have nonempty domains, and consequence is non-degenerate.  (Build-checked.) -/

/-- A nullary predicate is satisfiable (interpret it as the full relation). -/
example : SatS (Form.atom 0 []) := ⟨Unit, fun _ _ => True, fun _ => (), trivial⟩

/-- Falsum is unsatisfiable. -/
example : ¬ SatS Form.fls := by rintro ⟨_, _, _, h⟩; exact h

/-- A witnessed existential is satisfiable. -/
example : SatS (Form.ex 0 (Form.atom 0 [0])) :=
  ⟨Unit, fun _ _ => True, fun _ => (), (), trivial⟩

/-- Consequence is reflexive. -/
example : foEnt [Form.atom 0 []] [Form.atom 0 []] :=
  fun _ _ _ hv => ⟨Form.atom 0 [], by simp, hv (Form.atom 0 []) (by simp)⟩

/-- A fresh nullary predicate is not valid. -/
example : ¬ foEnt [] [Form.atom 0 []] :=
  (not_foEnt_fresh [] 0 (by intro _ hz; cases hz)).mpr
    ⟨Unit, fun _ _ => True, fun _ => (), by intro _ hz; cases hz⟩

/-- Relativisation genuinely transforms a quantified formula. -/
example : rel 7 (Form.all 0 (Form.atom 0 [0])) ≠ Form.all 0 (Form.atom 0 [0]) := by decide

end Erotetic.FirstOrder
