# Substructural Metainferential Truth (`ST_n` / `TS_n`) & Transparent Truth Revenge Boundaries

[![Live Pages](https://img.shields.io/badge/GitHub%20Pages-Live%20Report-38bdf8?style=flat-square&logo=github)](https://jrobert1430-cyber.github.io/substructural-metainferential-truth/)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25070926.svg)](https://doi.org/10.5281/zenodo.25070926)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0%20(Init--only)-4ade80?style=flat-square)](lean/SubstructuralTruth.lean)

Standalone, `Init`-only **Lean 4.36.0** formalization and zero-dependency Python verifier establishing the exact metainferential and proof-theoretic boundaries of **Strict-Tolerant (`ST_n` / `TS_n`)** and **Contraction-Free (`CF_T`)** transparent truth theories.

> [!IMPORTANT]
> **Plain-English Bottom Line:** You can keep classical logic's non-paradoxical laws *and* a fully transparent truth predicate (`T(⌜φ⌝) ⊣⊢ φ`), but you cannot keep *both* unrestricted transitivity (**Cut**) and unrestricted reuse (**Contraction**) at the same semantic level without collapsing into triviality (`⊢ ⊥`). Alternating Strict-Tolerant levels (`ST_{n+1} = TS_n / ST_n`) recovers classical metainferences up to level `n` while pushing Cut failure strictly to `n + 1`, and internalizing validity collapses unconditionally across *all* semantic value spaces unless Capture is kept tolerant.

![Overview](figures/overview.svg)

## Repository Architecture

| Path | Role | Dependencies |
| --- | --- | --- |
| [`lean/SubstructuralTruth.lean`](lean/SubstructuralTruth.lean) | Complete `Init`-only formalization (1,891 lines, 41 audited theorems) | Lean `v4.36.0` (`Init` only) |
| [`verify.py`](verify.py) | Independent verifier for K3/L3, `ST_1..ST_4`, 45-config Nmatrix check, proof trees, & `#print axioms` | Python stdlib + Lean `v4.36.0` |
| [`scripts/pillar_a_metainferential_z3.py`](scripts/pillar_a_metainferential_z3.py) | Level-1 control matrix, `ST_1..ST_4` witness suite, & Z3 search over `N = 3, 4, 5` matrices/Nmatrices | `z3-solver` (optional) |
| [`scripts/pillar_b_sequent_truth.py`](scripts/pillar_b_sequent_truth.py) | Standalone Pillar B checker for `ST_T`, `CF_T`, and all 4 explosion collapse proof trees | Python stdlib |
| [`figures/overview.svg`](figures/overview.svg) | Architecture & boundary summary graphic (mirrored at [`docs/overview.svg`](docs/overview.svg)) | None |

## Philosophical Explication (In Words)

Semantic paradoxes such as the Liar ($\lambda \dashv\vdash \neg T\ulcorner \lambda \urcorner$) and Curry's paradox ($\kappa \dashv\vdash (T\ulcorner \kappa \urcorner \to \bot)$) do not merely test truth-table assignments; they probe the structural architecture of logical consequence itself. The formal results in `lean/SubstructuralTruth.lean` isolate three conceptual laws governing substructural escapes from Tarski's undefinability boundary:

1. **Strict Assertion vs. Tolerant Non-Denial & the Ascending Cut Escape:**
   In Ripley's Strict-Tolerant (`ST`) framework, validity drops the demand that premises and conclusions be held to a single semantic standard: a valid inference forbids *strictly* asserting all premises (`= T`) while *strictly* denying all conclusions (`= F`), allowing conclusions to hold merely *tolerantly* (`≠ F`, i.e., non-refuted). Its dual, Tolerant-Strict (`TS`), raises the bar from premises (`≠ F`) to conclusions (`= T`) and consequently validates *no* constant-free level-1 inferences at all (`ts1_empty_pure`). Because Strong Kleene connectives are monotone in the information ordering, lowering the standard across the turnstile makes `ST_1` coincide identically with classical logic `CL` on every paradox-free sequent (`st_cl_coincidence_all_levels`), while turning the indeterminate middle value `M` into a one-way paradox absorber. Yet classicality is never recovered for free: transitivity (*Cut*) fails at level 2 because a merely tolerant conclusion cannot be promoted into a strict premise. Iterating the Barrio–Pailos–Szmuc alternation (`ST_{n+1} = TS_n / ST_n`) recovers every classical level-`n` metainference (including level-`n` Meta-Cut), but only by enforcing an **Ascending Cut Escape / Strict-Promotion Barrier**: transitivity and Meta-Explosion fail again at level `n + 1` in `ST_n / ST_n` (`st_hierarchy_strict_separation_all_n`, `st_metacut_separation_all_n`), and with a transparent Liar they fail *globally* at every finite stratum (`global_liar_hierarchy_separation_all_n`).

2. **Why Level-Collapsed Internal Validity Rekindles Universal Revenge:**
   A natural response to non-transitivity is to internalize the validity predicate $\mathrm{Val}(A, B)$ inside the object language. Theorem `level_collapsed_val_impossible` shows that revenge does not depend on 3-valuedness, truth-functionality, or determinism: over *any* semantic value space $V$ (including arbitrary non-deterministic Nmatrices of any cardinality), if an internal validity operator obeys **level-collapsed Strict Capture** (reflecting `ST`-valid inferences into the *strict* set $S$) alongside **ST-Detachment** (Modus Ponens from strict premises) and admits a Beall–Murzi Validity-Curry fixed point ($c \in \mathrm{Val}(c, \bot)$), contradiction follows unconditionally. Conversely, `stratified_val_consistent` shows that revenge dissolves the moment Capture is kept **tolerant** (landing in $T$ rather than $S$): refusing to promote a merely tolerant validity claim into a strict premise preserves both non-triviality and consistency even in the presence of a Validity-Curry fixed point.

3. **The Structural Duality Between Non-Transitivity (`ST_T`) and Resource-Sensitivity (`CF_T`):**
   Evaluating both paradigms over the *exact same* self-referential object language (`Form`, `Name`, `Name.decode`) reveals an exact symmetry between the two Gentzen structural rules driving paradox:
   - **Non-transitive `ST_T` (Ripley 2012)** retains unrestricted Contraction (and full classical completeness over the $T$-free fragment, `stDeriv_conservative_over_CL`), allowing both $\vdash \lambda$ and $\lambda \vdash$ to be derived while blocking their chaining into $\vdash \bot$ by dropping Cut (`stDeriv_non_explosion`, vs. `stDerivCut_liar_explosion` / `stDerivCut_curry_explosion`).
   - **Resource-sensitive `CF_T` (multiplicative affine fragment of Zardini 2011)** takes the orthogonal path: it retains **unrestricted Cut (transitivity)**, Modus Ponens, and multiplicative Excluded Middle (`p ⅋ ¬p`), blocking both the Liar and negation-free Curry by dropping Contraction. Its soundness is governed by an exact integer Łukasiewicz potential (`cfDeriv_sound`), which exposes a sharp **multiplicity-2 barrier** (`cfDeriv_multiplicity_boundary`): transparent truth derivations naturally consume *two* copies of a paradoxical sentence (`L, L ⊢`, `⊢ L, L`, and `K, K ⊢` are all provable), whereas single-copy sequents (`L ⊢`, `⊢ L`, `K ⊢`) carry insufficient potential (`1 < 2`) and are strictly unprovable—starving Cut of the single-copy premises needed to derive $\vdash \bot$. Restoring Contraction immediately collapses this barrier via either negation-free Curry or the Liar (`cfDerivContr_curry_explosion`, `cfDerivContr_liar_explosion`).

## Core Machine-Checked Results (`lean/SubstructuralTruth.lean`)

Compiled with `ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean -DwarningAsError=true lean/SubstructuralTruth.lean` (`Init`-only, `0` Mathlib imports, `0` `sorry`, `0` custom axioms, `0` `native_decide`; all 41 audited theorems depend strictly on `⊆ {propext, Quot.sound}` — not even `Classical.choice`):

### Pillar A — Recursive Metainferential Hierarchy (`ST_n` / `TS_n`) & Internal Validity Revenge
1. **Universal Classical Coincidence (`st_cl_coincidence_all_levels`):** For *every* finite metainferential level `n : Nat`, recursive `ST_n` validity over Strong Kleene `K3` coincides identically with classical `CL_n` validity on all paradox-free metainferences (proved via mutual induction on `K3.infoLe` classical refinement).
2. **Pure Propositional `TS_1` Emptiness (`ts1_empty_pure`):** Over the constant-free language, `TS_1` validates **zero** level-1 sequents (`¬ validTS 1 (Γ, Δ)`), including failure of Identity (`control_ts1_fails_id`).
3. **Strict Infinite Hierarchy Separation (`st_hierarchy_strict_separation_all_n`, `st_metacut_separation_all_n`):** For *every* finite level `k = n + 1 ≥ 1`, recursively constructed Meta-Explosion (`witnessExplosion n`) and Meta-Cut (`witnessMetaCut n`) witnesses are valid in `CL_{n+2}` and `ST_{n+2}` (`= TS_{n+1}/ST_{n+1}`) while **failing** in local `ST_{n+1}/ST_{n+1}` (specialized concretely at levels 2, 3, and 4 in `sep_level2_cut_st1_vs_st2`, `sep_level3_metacut_st2_vs_st3`, `sep_level4_metametacut_st3_vs_st4`).
4. **Global Transparent-Truth Separation (`global_liar_hierarchy_separation_all_n`):** With an explicit transparent Liar (`Form.T .liar`), both `posMeta n (.T .liar)` and `negMeta n (.T .liar)` are *globally* valid in `ST_{n+1} + T` while `botMeta n` is globally invalid, separating global `ST_{n+1}/ST_{n+1}` from `ST_{n+2}` at every finite level `k = n + 1 ≥ 1`.
5. **Universal Internal Validity Revenge Impossibility (`level_collapsed_val_impossible`) vs. Stratified Immunity (`stratified_val_consistent`):** Over *any* truth-value space `V` (deterministic matrix or non-deterministic Nmatrix of arbitrary cardinality), an internal validity operator combining level-collapsed Strict Capture, ST-Detachment, and a Validity-Curry fixed point (`c ∈ Val(c, ⊥)`) is unconditionally inconsistent (`→ False`). Conversely, keeping Capture stratified into Tolerant (`K3.isTol`) while Detachment requires Strict (`K3.isStrict`) is provably consistent and non-trivial (`k3Imp .T .T` strict, `k3Imp .T .F` non-tolerant) on `K3` even with an explicit Validity-Curry fixed point `M`.

### Pillar B — Dual Substructural Transparent Truth Sequent Calculi
Over a single self-referential object language (`Form`, `Name`, `Name.decode`) with uniform Transparent Truth (`T-L`, `T-R`), full quotation `Name.quote φ`, explicit fixed-point Liar `Name.liar` (`T(liar) ⊣⊢ ¬T(liar)`), and explicit fixed-point Curry `Name.curry` (`T(curry) ⊣⊢ (T(curry) → ⊥)`):

1. **Cut-Free Strict-Tolerant Transparent Truth (`STDeriv`, Ripley 2012):**
   - **Non-Explosion (`stDeriv_non_explosion`):** `¬ STDeriv [] [] ∧ ¬ STDeriv [] [.bot]` even with Liar and Curry present.
   - **Full Classical Completeness & Conservativity (`stDeriv_classical_complete`, `stDeriv_conservative_over_CL`):** On the `T`-free fragment, `STDeriv Γ Δ ↔ validCL 1 (Γ, Δ)`.
   - **Sharp Cut Collapse (`stDerivCut_liar_explosion`, `stDerivCut_curry_explosion`):** Adding unrestricted `Cut` derives `⊢` and `⊢ ⊥` via *either* the Transparent Liar or Negation-Free Transparent Curry.
   - **Anti-Vacuity Witnesses:** `stDeriv_lem_witness`, `stDeriv_truth_lem_witness`, `stDeriv_liar_pos`, `stDeriv_liar_neg`, `stDeriv_liar_self_neg`, `stDeriv_curry_pos`, `stDeriv_curry_neg`.

2. **Contraction-Free Multiplicative Transparent Truth WITH Unrestricted Cut (`CFDeriv`, multiplicative fragment of Zardini 2011):**
   - **Multiplicative Fragment Scope:** `CFDeriv` formalizes the **multiplicative** connective fragment (`⊗`, `⅋`, `⊸`, interpreted by exact integer Łukasiewicz strong connectives on `L3 = {0, 1, 2}`), omitting the additive lattice connectives (`&`, `⊕`) of full Zardini (2011) `IKT`.
   - **Exact Integer Łukasiewicz MV Potential Soundness (`cfDeriv_sound`):** Every derivable sequent preserves the exact integer potential `l3Potential v Γ Δ = ∑(2 - v(γ)) + ∑v(δ) ≥ 2` on `L3 = {0, 1, 2}` — *with unrestricted multiplicative Cut*!
   - **Non-Explosion (`cfDeriv_non_explosion`):** `¬ CFDeriv [] [] ∧ ¬ CFDeriv [] [.bot]` even with Cut, Liar, and Curry.
   - **Exact Multiplicity-2 Resource Barrier (`cfDeriv_multiplicity_boundary`):** Double-copy `L, L ⊢`, `⊢ L, L`, and `K, K ⊢` are derivable, while single-copy `L ⊢`, `⊢ L`, and `K ⊢` are unprovable (blocking Cut to `⊢`).
   - **Sharp Contraction Collapse (`cfDerivContr_curry_explosion`, `cfDerivContr_liar_explosion`):** Adding Contraction derives `⊢` and `⊢ ⊥` via Negation-Free Transparent Curry (or Liar).
   - **Anti-Vacuity Witnesses:** `cfDeriv_lem_witness` (**multiplicative LEM** `⊢ p ⅋ ¬p`, contrasting with additive `p ⊕ ¬p` which fails in `Ł₃` at `v(p) = 1`), `cfDeriv_truth_lem_witness`, `cfDeriv_modus_ponens_witness`, `cfDeriv_cut_transitivity_witness`.

## Assumptions, Verification & How to Challenge / Reproduce

### Assumptions & Formalization Scope
- **Kernel & Axiom Basis:** All 41 audited Lean theorems compile under `ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0` using only Lean's `Init` library (`⊆ {propext, Quot.sound}`, without `Classical.choice`, `Mathlib`, `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `partial`, or `admit`).
- **Explicit Diagonal Fixed Points:** `Form`/`Name`/`Name.decode` models quotation (`Name.quote φ`) alongside explicit diagonal fixed-point names (`Name.liar`, `Name.curry`) rather than Gödel numbering over arithmetic.
- **Multiplicative `CF_T` Fragment:** `CFDeriv` isolates the multiplicative connectives (`⊗`, `⅋`, `⊸`) interpreted over `L3 = {0, 1, 2}` (`M = 2`), omitting the additive lattice connectives (`&`, `⊕`) of full Zardini (2011) `IKT`.
- **What Would Falsify or Break These Claims:**
  1. Finding any `#print axioms` dependency outside `{propext, Quot.sound}` or any forbidden token in [`lean/SubstructuralTruth.lean`](lean/SubstructuralTruth.lean).
  2. Constructing an N-valued matrix/Nmatrix (`0 ∉ T`, `(N - 1) ∈ S`, `S ⊆ T`) with level-collapsed Strict Capture, ST-Detachment, and a Validity-Curry fixed point (`c ∈ Val(c, ⊥)`) that passes Z3/Python exhaustion (`verify.py` / `scripts/pillar_a_metainferential_z3.py`).
  3. Exhibiting a valid derivation in `STDeriv` or `CFDeriv` (without Cut or Contraction, respectively) reaching `[] ⊢ []` or `[] ⊢ [.bot]`, or violating `l3Potential ≥ 2` in `CFDeriv`.

### Reproduce Locally

```bash
# 1. Zero-dependency verification (checks K3/L3 algebras, ST_1..ST_4, 45-config Nmatrix exhaustion,
#    proof trees, AND Lean 4.36.0 compilation + #print axioms hygiene):
python3 verify.py

# 2. Direct Lean 4.36.0 check (standalone file, no Lake build required):
ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean -DwarningAsError=true lean/SubstructuralTruth.lean

# 3. Standalone Pillar B proof-tree & potential verifier (Python stdlib only):
python3 scripts/pillar_b_sequent_truth.py

# 4. Optional Z3 exploration over N = 3, 4, 5 matrices & Nmatrices (requires z3-solver):
python3 scripts/pillar_a_metainferential_z3.py
```

## Practical Significance

- **Metainferential Cut-Promotion Guard:** `level_collapsed_val_impossible` and `st_metacut_separation_all_n` show that chaining tolerant/partial verification results across multi-hop Cut dependencies requires promoting intermediates to strict verification (or stratifying levels) to prevent silent soundness collapse.
- **Even-Denominator Grid Parity & Threshold-Clamped Invariants:** While acyclic contraction-free Cut soundness holds on any finite integer Łukasiewicz grid `G_M = {0, ..., M}`, cyclic negation/Curry fixed points (`2x = M`) strictly require an even denominator (`M = 2k`). Furthermore, across the full multiplicative calculus `CFDeriv`, `S(Γ ⊢ Δ) ≥ M` acts as a threshold-clamped inductive invariant (due to truncation in `conjL`/`disjR`/`impR`), whereas linear Petri-net semi-invariants (`w^T Δ ≤ 0`) apply strictly to the non-clamping unary linear fragment.

## References

- Barrio, E. A., Pailos, F., & Szmuc, D. (2020). *A Hierarchy of Classical and Paraconsistent Logics*. Journal of Philosophical Logic, 49(1), 93–120.
- Barrio, E. A., Rosenblatt, L., & Tajer, D. (2015). *The Logics of Strict-Tolerant Logic*. Journal of Philosophical Logic, 44(5), 551–571.
- Cobreros, P., Égré, P., Ripley, D., & van Rooij, R. (2012/2013). *Tolerant, Classical, Strict* (JPL 41:347–385) & *Reaching Transparent Truth* (Mind 122:841–866).
- Pailos, F., & Da Ré, B. (2023). *Metainferential Logics*. Springer Trends in Logic, Vol. 61.
- Ripley, D. (2012). *Conservatively Extending Classical Logic with Transparent Truth*. Review of Symbolic Logic, 5(2), 354–378.
- Zardini, E. (2011). *Truth without Contra(di)ction*. Review of Symbolic Logic, 4(4), 498–535.
