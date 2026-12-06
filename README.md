# Lean formalization

A self-contained **Lean 4** (no Mathlib) formalization of the semantic core of
the metatheory in [`../docs/complexity-and-metatheory.md`](../docs/complexity-and-metatheory.md).
Everything here is machine-checked; the theorems contain no `sorry` and depend
only on the standard axioms (`propext`, `Quot.sound`, and — where a positive fact
is extracted from negative hypotheses — `Classical.choice`).

## Build

```bash
# one-time: install the Lean toolchain manager
curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y
# then
cd lean && lake build
```

`lake build` pins Lean via [`lean-toolchain`](lean-toolchain) and needs no
dependencies (Lean core only), so it builds in a second or two.

## Modules

- **`Erotetic.Core`** — semantics, single-/multiple-conclusion entailment, the
  subset lemma, the erotetic relations, and the binary boundary theorems.
- **`Erotetic.Semantics`** — the variables of a formula, the coincidence lemma
  (`eval` depends only on those variables), valuation update, and variable
  renaming (`mapVars`): the freshness/disjoint-signature infrastructure the
  reductions need.
- **`Erotetic.Reductions`** — correctness of the three complexity reductions:
  validity → `Im` (Prop 6.3), SAT-UNSAT → `E` (Prop 6.4), and SAT-UNSAT → `Imˢ`
  (Prop 6.5), the last via a disjoint-signature model-combination lemma.
- **`Erotetic.Parametric`** — B1(a): the subset lemma and boundary theorems over
  an *abstract* monotone consequence relation, with classical logic as an instance.
- **`Erotetic.NonClassical`** — B2: the binary collapse is base-independent
  (refuting the conjecture), and evocation-from-`∅` is governed by the
  disjunction property.
- **`Erotetic.Composition`** — A1 (sufficiency): the forward clause composes
  unconditionally, strong EI composes through a regular (or binary) intermediate
  question, and — the maximal side condition — through any intermediate that is
  `RegNarrow` (every narrowing to a proper subset is a narrowing to a singleton),
  a property of the intermediate question alone.
- **`Erotetic.Necessity`** — A1 (necessity): strong EI is non-transitive over a
  concrete finite monotone base (`|dP| = 3`), on precisely the intermediate that
  fails `RegNarrow` — so the maximal side condition cannot be relaxed.
- **`Erotetic.CutReduction`** — A1 (syntactic): a derivation-level `Base` calculus
  interface (the admissible rules of `G3cp`, i.e. Fact 2), the `(⇒ˢ)` rule as a
  derivation predicate, and the restricted erotetic cut eliminated by **rewriting
  derivations** — reduced to base cuts via a multiplicative multi-cut — parametric
  over the base and recovering the semantic cut at the semantic base.
- **`Erotetic.Conservativity`** — A2: `SEI` as an inductive two-judgement
  derivability relation, proving the erotetic layer is **conservative** over `G`
  (no new declarative sequents), **harmonious** (an erotetic judgement is
  equivalent to exactly its grounds — Theorem 3.1 at the semantic base), and
  **analytic** (premises stay within the conclusion's vocabulary).
- **`Erotetic.Adequacy`** — B1(b): parametric soundness & completeness. A base
  proof system sound and complete for `⊢mc` lifts to `SEI` capturing `Im`, `Imˢ`,
  and `E` — Theorem 3.1 base-independent, via the subset lemma (B1(a)).
- **`Erotetic.Decidability`** — B1(c)'s decidability floor: a decidable base
  consequence makes the `SEI` judgements and the relations `Evokes`/`EI`/`StrongEI`
  decidable, the transfer routing through B1(a) (the subset lemma is what makes
  the proper-subset clauses decidable at all) and B1(b).
- **`Erotetic.Difference`** — §6.4: the **d.r.e. gadgets** and the **relativisation
  lemma**. The semantic reductions of `Reductions` are turned into total many-one
  reductions `FSAT-UNSAT ≤ₘ E` and `≤ₘ Imˢ` and `FVal ≤ₘ Im, Imʳ` (fresh atoms,
  and a disjoint signature for `Imˢ`, computed over `ℕ`), witnessing that the
  defeasible relations are d.r.e.-*hard*; an abstract r.e. class `𝒞` (the oracle)
  carries the one closure property the argument uses — downward closure under `≤ₘ`
  — from which d.r.e. membership and hardness **transfer along reductions**
  (`dre_pull`, `DReComplete.of_reduction`), the evocation gadget is shown to treat
  its inputs as **black boxes** (`gad_black_box`), and both `E` and `Imˢ` are
  d.r.e.-complete *relative to the base*.
  Identifying `𝒞 = Σ⁰₁` (Church–Turing) and the completeness of `FSAT-UNSAT`
  (Ershov 1968) are the cited inputs, taken as hypotheses.
- **`Erotetic.FirstOrder`** — §6.4, **Proposition 6.8 (strong-EI case)**: the one
  reduction whose propositional form does *not* lift verbatim to first-order
  logic. Over a self-contained **relational first-order semantics** (predicates
  of any arity, no functions/constants/equality; structures, assignments, and a
  `Sat` relation, all Lean-core), it mechanizes the **relativisation repair**:
  the propositional model-combination `Reductions.sat_conj_disjoint` is *false*
  over first-order logic (a cardinality clash — two satisfiable disjoint-signature
  sentences can lack a joint model), so each sentence is relativised to a fresh
  unary predicate, `φ̃ = ∃x (P x ∧ φ^P)`. The two repair lemmas are
  `SatS_rel_iff` (relativisation preserves satisfiability, via a restriction lemma
  to the `P`-sub-structure) and `SatS_conj_rel_iff` (two relativised sentences
  over disjoint signatures have a joint model — built on the **disjoint union** of
  the two models, with `P`, `R` naming the two parts). Reusing the *parametric*
  erotetic relations (`Parametric.binary_strong` at a first-order consequence
  base) assembles `reduce_strong_correct_fo`: the first-order `Sat-Unsat ≤ Imˢ`
  reduction's semantic core. This syntactic repair is a *different* lemma from the
  recursion-theoretic relativisation lemma of `Difference.lean`.
- **`Erotetic.Transfer`** — **Theorem 5.2**, the parametric transfer theorem made
  one theorem. An abstract class `CClass` closed under pullback, conjunction, and
  bounded quantification; over the *total* rule-form judgements (`ImSEI`/`ESEI`/
  `StrongSEI`, which are exactly the subset-lemma normal forms) it proves
  `Im, Imʳ ∈ 𝒦` and `E, Imˢ ∈ 𝒦 ∧ co-𝒦` from a single hypothesis "the base check
  is in `𝒦`" — the four memberships **axiom-free**. The decidable floor is an
  instance (`decidableCClass`), re-deriving evocation's decidability through the
  unified route; `Decidability.lean` (`𝒦 = decidable`) and `Difference.lean`
  (`𝒦 = re`, where `𝒦 ∧ co-𝒦` is `d.r.e.`) are the other instances.
- **`Erotetic.Duality`** — **Proposition 2.3**: the base check `X ⊨mc Y` is a
  single validity test `⊨ (⋀X → ⋁Y)` and, dually, a single unsatisfiability test
  `¬ sat(⋀X ∧ ⋀¬y)` — the reading that makes every relation a Boolean combination
  of single-formula validity/sat checks.
- **`Erotetic.Inquisitive`** — D1: an inquisitive-semantics reading. Evocation is
  a *sound but open issue* (state supports the presupposition but does not resolve
  the question), and regular erotetic implication is inquisitive question
  *dependency* — both as exact correspondences over the state semantics.
- **`Erotetic.Axioms`** — D2: a sound, complete, and **independent** clause
  axiomatisation of `Imˢ` (and `E`). Soundness/completeness is the subset lemma
  (base-independent); each clause is shown irredundant by a finite `decide`-checked
  witness where the others hold but it fails.

| Lean name | Report result |
|---|---|
| `mcEntails_iff_valid`, `mcEntails_iff_unsat` | **Proposition 2.3** — `⊨mc` as a validity / an unsatisfiability check |
| `subset_lemma` | **Lemma 2.1** (the subset characterisation) |
| `Transfer.imSEI_mem`, `regEI_mem` | **Theorem 5.2** — `Im, Imʳ ∈ 𝒦` over any bounded-Boolean-closed `𝒦` (*axiom-free*) |
| `Transfer.eSEI_diff`, `strongSEI_diff` | **Theorem 5.2** — `E, Imˢ ∈ 𝒦 ∧ co-𝒦` (*axiom-free*) |
| `Transfer.decidableCClass`, `evokes_decidable` | the decidable floor as an instance of the transfer theorem |
| `strong_clause_iff` | strong-EI defeater characterisation (cor. of 2.1) |
| `binary_full_eq_regular`, `binary_strong` | **Propositions 5.1, 5.2** |
| `eval_congr` | coincidence lemma |
| `eval_upd_not_mem` | updating a fresh variable preserves `eval` |
| `reduce_validity_correct` | **Proposition 6.3** core: `Im(?{a,b},∅,?{a,b∧φ}) ↔ φ` valid |
| `reduce_evocation_correct` | **Proposition 6.4** core: `E(X,?{d,e}) ↔ (φ sat ∧ ψ unsat)` |
| `sat_conj_disjoint`, `reduce_strong_correct` | **Proposition 6.5** core: disjoint-signature model-combination ⟹ `Imˢ ↔ (φ sat ∧ ψ unsat)` |
| `Difference.su_reduces_evokes` | **the d.r.e. gadget** — `FSAT-UNSAT ≤ₘ E` as a total reduction (Prop 6.8) |
| `Difference.su_reduces_strongEI` | the strong-EI gadget — `FSAT-UNSAT ≤ₘ Imˢ` (Prop 6.5/6.8), via the `ℕ`-shift `mapVars` |
| `Difference.valid_reduces_im`, `valid_reduces_regIm` | monotone-side gadget — `FVal ≤ₘ Im, Imʳ` (Prop 6.3/6.8) |
| `FirstOrder.SatS_rel_iff` | **Prop 6.8 repair** — relativisation preserves first-order satisfiability (`φ̃` ↔ `φ`) |
| `FirstOrder.SatS_conj_rel_iff` | **Prop 6.8 repair** — disjoint-signature relativised sentences have a joint model (the FO replacement for `sat_conj_disjoint`) |
| `FirstOrder.reduce_strong_correct_fo` | **Proposition 6.8 (strong-EI case)** — the first-order `Sat-Unsat ≤ Imˢ` reduction over a real FO semantics |
| `Difference.REClass.dre_pull`, `DReComplete.of_reduction` | **relativisation lemma** — d.r.e. membership/hardness transfer along `≤ₘ` |
| `Difference.gad_black_box` | the gadget treats its inputs as black boxes (the §6.4 "transfers verbatim") |
| `Difference.evokes_dre`, `evokes_dreComplete` | **Theorem 6.9** (evocation half): d.r.e.-complete relative to the base `𝒞` |
| `Difference.strongEI_dre`, `strongEI_dreComplete` | **Theorem 6.9** (strong-EI half): `Imˢ` d.r.e.-complete relative to `𝒞` |
| `Parametric.MC`, `Parametric.subset_lemma` | **B1(a)** — subset lemma over any monotone `⊢mc` |
| `Parametric.binary_full_eq_regular`, `Parametric.binary_strong` | B1(a) — Props 5.1/5.2 base-independent |
| `Parametric.cplMC`, `Parametric.subset_lemma_cpl` | classical logic as an instance of the parametric theory |
| `Parametric.SoundComplete`, `Parametric.strongSEI_iff_StrongEI` | **B1(b)** — a sound-complete base lifts to `SEI ⊢ X;Q⇒ˢQ1 ↔ Imˢ` (Theorem 3.1, base-independent) |
| `Parametric.imSEI_iff_EI`, `Parametric.eSEI_iff_Evokes` | B1(b) for `Im` and `E` (the latter *axiom-free*) |
| `Parametric.StrongEI.decidable`, `Parametric.Evokes.decidable` | B1(c) floor — decidable base ⟹ decidable relations (via B1(a)/B1(b)) |
| `evokes_iff_open_issue`, `evokes_whether_iff` | **D1** — evocation = a sound but open inquisitive issue |
| `inqEntails_iff` | D1 — regular EI's backward clause = inquisitive question-entailment (dependency) |
| `strongEI_characterization`, `evokes_characterization` | **D2** — sound + complete clause axiomatisation of `Imˢ` / `E` |
| `sForward_independent`, `sBackward_independent`, `sDefeater_independent` | D2 — the three `Imˢ` clauses are mutually independent (minimal) |
| `Parametric.binary_collapse_base_independent` | B2 — Prop 5.1 holds over any monotone base (conjecture refuted) |
| `Parametric.no_evocation_from_empty` | B2 — disjunction property ⟹ nothing evoked from `∅` (*axiom-free*) |
| `Parametric.cpl_not_disjunctionProperty`, `modelMC_disjunctionProperty` | classical lacks DP; single-state bases have it |
| `forward_compose` | A1 — the forward clause (I1) composes unconditionally |
| `strong_cut` | A1 — restricted erotetic cut: regular right step ⟹ strong EI composes |
| `strong_cut_binary` | A1 — binary intermediate `\|dP\|=2` ⟹ composition (Thm 4.1 witness has 3) |
| `RegNarrow`, `regNarrow_strong_cut` | A1 — the **maximal side condition** `C(P)` (on `P`,`X` alone) and its sufficiency |
| `ei_regNarrow_regEI`, `binary_regNarrow` | A1 — `RegNarrow` makes every EI out of `P` regular; binary ⟹ `RegNarrow` |
| `strong_ei_not_transitive` | A1 necessity — strong EI non-transitive over a 3-point monotone base (`\|dP\|=3`) |
| `Parametric.RegNarrow`, `Parametric.C3_not_regNarrow` | A1 necessity — the witness `P` fails `RegNarrow`: the side condition is tight (*axiom-free*) |
| `Base`, `Base.mc_cut` | A1 syntactic — base-calculus interface (Fact 2) and the multiplicative multi-cut (terminating measure) |
| `strong_seq_cut` | A1 syntactic — restricted erotetic cut eliminated by derivation surgery, reduced to base cuts |
| `regNarrow_strong_cut_via_seq` | A1 syntactic — instantiating at `semBase` recovers the semantic `regNarrow_strong_cut` |
| `SEIDrv`, `sei_conservative` | A2 — `SEI` derivability; conservativity (declarative fragment = `G`, *axiom-free*) |
| `erot_iff`, `erotS_iff` | A2 — harmony: an erotetic judgement is equivalent to exactly its grounds (*axiom-free*) |
| `erotS_semBase_iff` | A2 — Theorem 3.1 (strong case) reassembled in the calculus: derivable iff `Imˢ` holds |
| `erotS_analytic` | A2 — analyticity: `(⇒ˢ)` premises mention only the conclusion's vocabulary |

The two reduction theorems mechanize the *semantic content* of coNP-hardness (of
erotetic implication) and DP-hardness (of evocation): the constructed instance
holds iff the source validity / SAT-UNSAT problem does.  The polynomial-time and
completeness wrapping is argued on paper.

`Erotetic.Parametric` is the **B1(a)** parametric metatheorem: the subset lemma
and the boundary theorems are proved over an abstract `MC` structure that carries
*only* a multiple-conclusion relation and a monotonicity field — so they invoke
no axioms beyond `propext`/`Quot.sound` (no `Classical`), making precise that
these results are independent of classical propositional logic, which re-enters
solely as the instance `cplMC`.

Inspect the trust base with, e.g.:

```bash
echo 'import Erotetic
#print axioms Erotetic.reduce_evocation_correct' | lake env lean --stdin
```

## Scope (still verified in Python only)

- **The arithmetical/Boolean hierarchy itself** (the concrete classes coNP,
  `Σ⁰₁`, NEXPTIME) — still out of scope without a computability/complexity
  library. `Erotetic.Transfer` mechanizes **Theorem 5.2** (the transfer theorem)
  and `Erotetic.Difference` the *structure* of §6.4 — many-one reductions, the
  difference class `𝒞 ∧ co-𝒞`, the d.r.e. gadgets, and the relativisation lemma —
  over an **abstract** class `𝒞`. Pinning `𝒞 = coNP` / `Σ⁰₁` / `NEXPTIME` and the
  completeness of the canonical problems `FVAL`, `FSAT-UNSAT` (Church–Turing,
  Gödel completeness, Ershov 1968) are taken as cited hypotheses, exactly as
  `Fact 2` (Gentzen) is for the cut-elimination layer.

`Erotetic.Necessity` decides `StrongEI` on the finite witness by replacing its
subset quantifiers with the `rem`-characterisations of the subset lemma, so
**non-transitivity of strong EI** (Theorem 4.1) is now mechanized in core (no
`Fintype` enumeration needed).

The classical base calculus `G` (G3cp) is taken as **Fact 2** (Gentzen): its
cut admissibility and structural rules are packaged abstractly as the
`CutReduction.Base` interface and instantiated by the semantic base, so the
*erotetic* cut reduction is fully mechanized while a from-scratch Lean proof of
Fact 2 over the eight-connective language remains a separate, classical
proof-theory project. The base calculus is also verified operationally in Python
(`erotetic/calculus.py`).
