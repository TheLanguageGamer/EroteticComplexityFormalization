/-
  Erotetic: a Lean 4 formalization of the semantic core of Inferential
  Erotetic Logic (propositional case).  Self-contained (Lean core only).

  * `Erotetic.Core`        — semantics, `⊨mc`, the subset lemma, the erotetic
                             relations, and the binary boundary theorems.
  * `Erotetic.Semantics`   — variable occurrences, the coincidence lemma,
                             valuation update, and renaming (the freshness and
                             disjoint-signature infrastructure).
  * `Erotetic.Reductions`  — correctness of the three reductions (validity → `Im`,
                             SAT-UNSAT → `E`, and SAT-UNSAT → `Imˢ`).
  * `Erotetic.Parametric`  — B1(a): the subset lemma and boundary theorems over
                             an abstract monotone consequence relation.
  * `Erotetic.NonClassical`— B2: the base-independence of the binary collapse and
                             evocation governed by the disjunction property.
  * `Erotetic.Composition` — A1: the restricted erotetic cut and its maximal side
                             condition `RegNarrow` (sufficiency).
  * `Erotetic.Necessity`   — A1: non-transitivity of strong EI and the tightness
                             of `RegNarrow`, over a concrete finite base.
  * `Erotetic.CutReduction`— A1: the syntactic elimination of the restricted cut,
                             reducing it to base cuts by rewriting derivations.
  * `Erotetic.Conservativity`— A2: conservativity, harmony, and analyticity of the
                             erotetic layer over the base calculus.
  * `Erotetic.Adequacy`    — B1(b): a sound-and-complete base lifts to `SEI`
                             capturing `Im`/`Imˢ`/`E` (Theorem 3.1, parametric).
  * `Erotetic.Decidability`— B1(c) floor: a decidable base consequence makes the
                             erotetic relations decidable (via B1(a), B1(b)).
  * `Erotetic.Difference`  — §6.4: the d.r.e. gadgets (`FSAT-UNSAT ≤ₘ E`, `≤ₘ Imˢ`,
                             and `FVal ≤ₘ Im` as total reductions) and the
                             relativisation lemma (d.r.e. membership/hardness
                             transfer along reductions); `E` and `Imˢ` d.r.e.-complete.
  * `Erotetic.FirstOrder`  — §6.4, Prop 6.8 (strong-EI case): a self-contained
                             relational first-order semantics and the
                             **relativisation repair** — `φ̃ = ∃x (P x ∧ φ^P)` makes a
                             disjoint union of models exist, the first-order
                             replacement for the (FO-false) `sat_conj_disjoint` —
                             assembling the first-order `Sat-Unsat ≤ Imˢ` reduction.
  * `Erotetic.Transfer`    — Theorem 5.2: the parametric transfer theorem over an
                             abstract class `𝒦` closed under bounded Boolean
                             combinations — `Im, Imʳ ∈ 𝒦`, `E, Imˢ ∈ 𝒦 ∧ co-𝒦` —
                             with the decidable floor as an instance.
  * `Erotetic.Duality`     — Proposition 2.3: `⊨mc` as a single validity check and
                             (dually) a single unsatisfiability check.
  * `Erotetic.Inquisitive` — D1: evocation as a sound-but-open inquisitive issue,
                             and erotetic implication as inquisitive dependency.
  * `Erotetic.Axioms`      — D2: a sound, complete, and independent clause
                             axiomatisation of `Imˢ` (and `E`).

  See `../docs/complexity-and-metatheory.md` for the prose statements.
-/
import Erotetic.Core
import Erotetic.Semantics
import Erotetic.Reductions
import Erotetic.Parametric
import Erotetic.NonClassical
import Erotetic.Composition
import Erotetic.Necessity
import Erotetic.CutReduction
import Erotetic.Conservativity
import Erotetic.Adequacy
import Erotetic.Decidability
import Erotetic.Difference
import Erotetic.FirstOrder
import Erotetic.Transfer
import Erotetic.Duality
import Erotetic.Inquisitive
import Erotetic.Axioms
