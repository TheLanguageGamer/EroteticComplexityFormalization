/-
  D2 — a sound, complete, and independent axiomatic characterisation of strong
  erotetic implication (and, paralleling Wiśniewski 2016, of evocation).

  In subset-lemma normal form the relations are conjunctions of named clauses:

  * evocation `E(X,Q)` = `EPresupp ∧ EOpen` (presupposition and openness);
  * strong EI `Imˢ(Q,X,Q1)` = `SForward ∧ SBackward ∧ SDefeater` (the clauses
    I1, I2, I3 of §3, with I2/I3 in the `dQ∖{a}` form of Lemma 2.1).

  **Soundness & completeness** (`evokes_characterization`,
  `strongEI_characterization`) say these clause sets pin the relations down
  exactly — for strong EI this is the subset lemma (B1(a)), so the axiomatisation
  is base-independent.

  **Independence** is the new content: no clause follows from the others.  For
  each clause we exhibit a finite monotone base and a question triple where the
  *other* clauses hold but that clause fails (`*_independent`, all `decide`-
  checked).  So the axiom sets are minimal.

  Declaratives in the witnesses are their *regions* (lists of points), making
  `DecidableEq` free and every base relation decidable.
-/
import Erotetic.Necessity

namespace Erotetic.Parametric

variable {D : Type} [DecidableEq D]

/-! ### The axioms -/

/-- Evocation axiom **E1** — soundness/presupposition: `X ⊢mc dQ`. -/
@[reducible] def EPresupp (C : MC D) (X dQ : List D) : Prop := C.Ent X dQ

/-- Evocation axiom **E2** — openness: `X` settles no single answer. -/
@[reducible] def EOpen (C : MC D) (X dQ : List D) : Prop := ∀ a ∈ dQ, ¬ C.Ent X [a]

/-- Strong-EI axiom **I1** — forward soundness: each answer of `Q` secures `Q1`. -/
@[reducible] def SForward (C : MC D) (X dQ dQ1 : List D) : Prop :=
  ∀ a ∈ dQ, C.Ent (a :: X) dQ1

/-- Strong-EI axiom **I2** — backward narrowing (`dQ∖{a}` form): each answer of
    `Q1` rules out an answer of `Q`. -/
@[reducible] def SBackward (C : MC D) (X dQ dQ1 : List D) : Prop :=
  ∀ b ∈ dQ1, ∃ a ∈ dQ, C.Ent (b :: X) (rem a dQ)

/-- Strong-EI axiom **I3** — defeater/openness (`dQ∖{a}` form): `X` settles no
    proper part of `Q`.  Depends only on `(Q, X)`. -/
@[reducible] def SDefeater (C : MC D) (X dQ : List D) : Prop :=
  ∀ a ∈ dQ, ¬ C.Ent X (rem a dQ)

/-! ### Soundness and completeness -/

omit [DecidableEq D] in
/-- **Evocation characterisation** (Wiśniewski 2016, parametric): `E` is exactly
    presupposition together with openness. -/
theorem evokes_characterization (C : MC D) (X dQ : List D) :
    Evokes C X dQ ↔ EPresupp C X dQ ∧ EOpen C X dQ := Iff.rfl

/-- **Strong-EI characterisation** (parametric): `Imˢ` is exactly forward,
    backward, and defeater.  Sound and complete by the subset lemma (B1(a)). -/
theorem strongEI_characterization (C : MC D) (X dQ dQ1 : List D)
    (hnd : dQ.Nodup) (hlen : 2 ≤ dQ.length) :
    StrongEI C X dQ dQ1 ↔ SForward C X dQ dQ1 ∧ SBackward C X dQ dQ1 ∧ SDefeater C X dQ :=
  strongEI_iff_dec C X dQ dQ1 hnd hlen

/-! ### A finite base for the independence witnesses

  A declarative *is* its region (the points where it holds); `Ent X Y` says every
  point verifying all of `X` verifies some member of `Y`. -/

@[reducible] def regBase (pts : List Nat) : MC (List Nat) where
  Ent X Y := ∀ pt ∈ pts, (∀ d ∈ X, pt ∈ d) → ∃ e ∈ Y, pt ∈ e
  mono := by
    intro Z Y Y' h hsub pt hpt hZ
    obtain ⟨e, he, hre⟩ := h pt hpt hZ
    exact ⟨e, hsub e he, hre⟩

/-! ### Independence of the strong-EI axioms

  Each witness is a finite monotone base where two clauses hold and the third
  fails, so no clause is implied by the others. -/

/-- **I1 is independent.**  Over `{0,1,2}` with `Q = ?{ {0,2}, {1} }`,
    `Q1 = ?{ {0}, {1} }`: I2 and I3 hold but I1 fails (the answer `{0,2}` does not
    secure `Q1` — point `2` verifies no answer of `Q1`). -/
theorem sForward_independent :
    SBackward (regBase [0, 1, 2]) [] [[0, 2], [1]] [[0], [1]] ∧
    SDefeater (regBase [0, 1, 2]) [] [[0, 2], [1]] ∧
    ¬ SForward (regBase [0, 1, 2]) [] [[0, 2], [1]] [[0], [1]] := by decide

/-- **I2 is independent.**  Over `{0,1,2}` with `Q = ?{ {0}, {1} }`,
    `Q1 = ?{ {0,1}, {2} }`: I1 and I3 hold but I2 fails (the answer `{0,1}` of
    `Q1` narrows `Q` to neither `{0}` nor `{1}`). -/
theorem sBackward_independent :
    SForward (regBase [0, 1, 2]) [] [[0], [1]] [[0, 1], [2]] ∧
    SDefeater (regBase [0, 1, 2]) [] [[0], [1]] ∧
    ¬ SBackward (regBase [0, 1, 2]) [] [[0], [1]] [[0, 1], [2]] := by decide

/-- **I3 is independent.**  Over `{0,1}` with `Q = Q1 = ?{ {0}, {0,1} }`: I1 and
    I2 hold but I3 fails (`∅` already settles `dQ∖{ {0} } = { {0,1} }`, since
    `{0,1}` covers every point). -/
theorem sDefeater_independent :
    SForward (regBase [0, 1]) [] [[0], [0, 1]] [[0], [0, 1]] ∧
    SBackward (regBase [0, 1]) [] [[0], [0, 1]] [[0], [0, 1]] ∧
    ¬ SDefeater (regBase [0, 1]) [] [[0], [0, 1]] := by decide

/-! ### Independence of the evocation axioms (paralleling Wiśniewski 2016) -/

/-- **E2 (openness) is independent.**  Over `{0,1}` with `Q = ?{ {0,1}, {0} }`:
    E1 holds but E2 fails (`∅` already settles the answer `{0,1}`). -/
theorem eOpen_independent :
    EPresupp (regBase [0, 1]) [] [[0, 1], [0]] ∧
    ¬ EOpen (regBase [0, 1]) [] [[0, 1], [0]] := by decide

/-- **E1 (presupposition) is independent.**  Over `{0,1,2}` with
    `Q = ?{ {0}, {1} }`: E2 holds but E1 fails (point `2` verifies no answer). -/
theorem ePresupp_independent :
    EOpen (regBase [0, 1, 2]) [] [[0], [1]] ∧
    ¬ EPresupp (regBase [0, 1, 2]) [] [[0], [1]] := by decide

end Erotetic.Parametric
