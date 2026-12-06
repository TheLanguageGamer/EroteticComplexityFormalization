/-
  Freshness infrastructure: the variables occurring in a formula, the
  coincidence lemma (`eval` depends only on those variables), and pointwise
  valuation update.  This is what the reduction-correctness proofs need to
  reason about the "fresh" variables introduced by the reductions.
-/
import Erotetic.Core

namespace Erotetic

/-- The list of variables occurring in a formula. -/
def vars {V} : Formula V → List V
  | .var x    => [x]
  | .tru      => []
  | .fls      => []
  | .neg p    => vars p
  | .conj p q => vars p ++ vars q
  | .disj p q => vars p ++ vars q
  | .impl p q => vars p ++ vars q
  | .iff  p q => vars p ++ vars q

/-- **Coincidence lemma.**  Valuations agreeing on the variables of `p` agree on
    the value of `p`. -/
theorem eval_congr {V} {v w : V → Bool} :
    ∀ p : Formula V, (∀ x ∈ vars p, v x = w x) → eval v p = eval w p := by
  intro p
  induction p with
  | var x => intro h; exact h x (by simp [vars])
  | tru => intro _; rfl
  | fls => intro _; rfl
  | neg p ih => intro h; simp only [eval]; rw [ih h]
  | conj p q ihp ihq =>
      intro h; simp only [eval]
      rw [ihp (fun x hx => h x (List.mem_append.mpr (Or.inl hx))),
          ihq (fun x hx => h x (List.mem_append.mpr (Or.inr hx)))]
  | disj p q ihp ihq =>
      intro h; simp only [eval]
      rw [ihp (fun x hx => h x (List.mem_append.mpr (Or.inl hx))),
          ihq (fun x hx => h x (List.mem_append.mpr (Or.inr hx)))]
  | impl p q ihp ihq =>
      intro h; simp only [eval]
      rw [ihp (fun x hx => h x (List.mem_append.mpr (Or.inl hx))),
          ihq (fun x hx => h x (List.mem_append.mpr (Or.inr hx)))]
  | iff p q ihp ihq =>
      intro h; simp only [eval]
      rw [ihp (fun x hx => h x (List.mem_append.mpr (Or.inl hx))),
          ihq (fun x hx => h x (List.mem_append.mpr (Or.inr hx)))]

/-- Pointwise update of a valuation. -/
def upd {V} [DecidableEq V] (v : V → Bool) (x : V) (b : Bool) : V → Bool :=
  fun y => if y = x then b else v y

theorem upd_self {V} [DecidableEq V] (v : V → Bool) (x : V) (b : Bool) :
    upd v x b x = b := by unfold upd; exact if_pos rfl

theorem upd_ne {V} [DecidableEq V] (v : V → Bool) {x y : V} (b : Bool) (h : y ≠ x) :
    upd v x b y = v y := by unfold upd; exact if_neg h

/-- Updating at a variable not occurring in `p` does not change `eval ... p`. -/
theorem eval_upd_not_mem {V} [DecidableEq V] (v : V → Bool) (x : V) (b : Bool)
    (p : Formula V) (hx : x ∉ vars p) : eval (upd v x b) p = eval v p := by
  apply eval_congr
  intro y hy
  exact upd_ne v b (fun h => hx (h ▸ hy))

/-! ### Renaming variables

  `mapVars f` applies `f` to every variable occurrence.  `eval` commutes with
  renaming (precomposing the valuation with `f`), and the variable set is the
  image.  The reduction packaging uses this to place a formula over a disjoint
  signature — a variable shift over `ℕ`. -/

/-- Apply `f` to every variable of a formula. -/
def mapVars {V W} (f : V → W) : Formula V → Formula W
  | .var x    => .var (f x)
  | .tru      => .tru
  | .fls      => .fls
  | .neg p    => .neg (mapVars f p)
  | .conj p q => .conj (mapVars f p) (mapVars f q)
  | .disj p q => .disj (mapVars f p) (mapVars f q)
  | .impl p q => .impl (mapVars f p) (mapVars f q)
  | .iff  p q => .iff  (mapVars f p) (mapVars f q)

/-- `eval` commutes with renaming. -/
theorem eval_mapVars {V W} (f : V → W) (w : W → Bool) :
    ∀ p : Formula V, eval w (mapVars f p) = eval (fun x => w (f x)) p := by
  intro p
  induction p with
  | var x => rfl
  | tru => rfl
  | fls => rfl
  | neg p ih => simp only [mapVars, eval, ih]
  | conj p q ihp ihq => simp only [mapVars, eval, ihp, ihq]
  | disj p q ihp ihq => simp only [mapVars, eval, ihp, ihq]
  | impl p q ihp ihq => simp only [mapVars, eval, ihp, ihq]
  | iff p q ihp ihq => simp only [mapVars, eval, ihp, ihq]

/-- The variables of a renamed formula are the image of the originals. -/
theorem vars_mapVars {V W} (f : V → W) :
    ∀ p : Formula V, vars (mapVars f p) = (vars p).map f := by
  intro p
  induction p with
  | var x => rfl
  | tru => rfl
  | fls => rfl
  | neg p ih => simp only [mapVars, vars, ih]
  | conj p q ihp ihq => simp only [mapVars, vars, ihp, ihq, List.map_append]
  | disj p q ihp ihq => simp only [mapVars, vars, ihp, ihq, List.map_append]
  | impl p q ihp ihq => simp only [mapVars, vars, ihp, ihq, List.map_append]
  | iff p q ihp ihq => simp only [mapVars, vars, ihp, ihq, List.map_append]

end Erotetic
