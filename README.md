# Counterexamples to the Dividing-Edge Conjecture for Every Size from Six Compartments Onward (Lean 4)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Overview

Pure-kernel Lean 4 (`v4.35.0` + targeted Mathlib imports) formalization refuting Conjecture 2.20
of Patrick Chan, Katherine Johnston, Anne Shiu, Aleksandra Sobieska, and Clare Spinner
(*"Identifiability of Linear Compartmental Models: The Impact of Removing Leaks and Edges"*,
`arXiv:2102.04417v2`, p. 8) for every number of compartments `n = 6 + k ≥ 6`, and proving a
general complex field-degree sufficient condition explaining when deleting a dividing edge must
destroy generic local identifiability.

`Solution.lean` and the audited library modules under `DividingEdgeCounterexample/` prove all
`5/5` compared statements (`C1`–`C5`) with `0 sorry`, `0 native_decide`, `0` external
hypotheses, and Lean's three standard axioms `{propext, Quot.sound, Classical.choice}` only.
Independent Palomar Comparator verification of `Solution.lean` against `Challenge.lean` runs in
the Palomar submission pipeline after submission; `Challenge.lean` intentionally holds the
standalone theorem specifications with `sorry` placeholders by design of the Comparator
interface.

## Five compared statements

C4 and C5 are the two main theorems. C1 and C2 are supporting lemmas and C3
is a supporting proposition. The specification groups all five for comparison.
The dossier counts 48 named definitions shared by the specification and solution,
comprising 43 definitions, four abbreviations and one structure.

1. **Connectivity, Parameter Counts, and Polynomial Degrees (`CommutatorDiv.lean`, `C1`):**
   - `strong_connectivity_and_polynomial_degrees`: For every `k : ℕ` (`n = 6 + k ≥ 6`) and every
     valid attachment sequence `atts : Fin k → Attachment` (each attaching from a pair of
     distinct base vertices `{src1, src2} ∉ {{B, O}, {S, T}}` and returning to `U` or `V`), both
     the parent graph `parentEdges atts` and the `U → T`-deleted graph `deletedEdges atts` are
     loopless and strongly connected; both maps have `3n - 4` coefficient slots, with
     `3n - 4` parent parameters and `3n - 5` parameters after deletion; `D(s) = det(sI - A)` is monic of degree `n`; and both input numerators
     `N_U(s), N_V(s)` have degree at most `n - 3`.
2. **Dividing-Edge Divisibility (`CommutatorDiv.lean`, `C2`):**
   - `t_divides_parent_jacobian_det`: For every `n = 6 + k ≥ 6` and every valid attachment
     sequence `atts`, the rate `t = X (Sum.inl 13)` of edge `U → T` divides `parentJacobianDet atts`
     in `MvPolynomial (ParentParam k) ℚ` via a generic commutator similarity kernel at `t = 0`.
3. **Exact Base `n = 6` Integer Certificates (`BaseCert.lean`, `C3`):**
   - `base_n6_exact_certificates`: At `(a,b,c,d,e,f₁,g,h,i,j,k,l,m) = (1,2,...,13)`, certifies
     `det J(1) = 3294539184163110864814080`, `det J(0) = 0`, `[t] det J(t) = 1049771711452209337073664`,
     and `baseDeletedMinorDet = 68174022364970876928` via exact integer triangular factorizations
     and a rank-1 dual-number Jacobian certificate.
4. **Counterexample Family for All `n ≥ 6` (`AttachmentInd.lean`, `C4`):**
   - `counterexample_family_all_n_ge_6`: For every `n = 6 + k ≥ 6` and every valid attachment
     sequence, proves `parentJacobianDet atts ≠ 0`, every parent slot is nonconstant, parent
     generic rank is `3n - 4`, `t` divides `parentJacobianDet atts` with exact multiplicity `1`,
     deleted generic rank is `3n - 5` (including on any superset of nonconstant deleted slots),
     and both parent and deleted real coefficient maps are locally injective outside closed
     zero-measure exceptional sets (densely on both `ℝ^m` and the strictly positive orthants
     `PosOrthant`).
5. **Field-Degree Bound and Rank-Deficient Unidentifiability (`DegreeBound.lean`, `RealGeneric.lean`, `C5`):**
   - `dividing_edge_field_degree_bound`: For every square complex polynomial map
     `F : Fin (q + 1) → ℂ[x, t]` with `det J_F ≠ 0`, `t^r ∣ det J_F`, and
     `genRank (deletedPolyJacobian F) = q`, proves `ℂ(x, t) / ℂ(F)` and `ℂ(x) / ℂ(G)` are finite
     with `[ℂ(x, t) : ℂ(F)] ≥ (r + 1) [ℂ(x) : ℂ(G)]`; deduces that a rational inverse
     (`ℂ(F) = ℂ(x, t)`) with `t ∣ det J_F` forces `genRank (deletedPolyJacobian F) < q`; and
     proves that every rank-deficient real polynomial map `G` (`genRank J_G < q`) has infinite
     fibers in `ℝ^q` and fails local injectivity outside a closed zero-measure exceptional set on
     both `ℝ^q` and `PosOrthant (Fin q)`.

## Verification

- `lake build DividingEdgeCounterexample Challenge Solution DividingEdgeCounterexample.Sanity`
- `lake env lean DividingEdgeCounterexample/Verify.lean` (checks the 218 explicitly queried
  declarations, including all five compared theorems, for standard axioms only)
- `DividingEdgeCounterexample/Sanity.lean` tests all trusted definitions in `Challenge.lean`
  (affirmative and negative named theorems), provides concrete instantiation checks
  (`inst_C1`–`inst_C5`), and provides canonical hypothesis-satisfiability witnesses (`hyp_*`) for
  the outer-binder-carrying compared theorems (`C1`, `C2`, `C4`; `C3` and `C5` are binder-free).
- `DividingEdgeCounterexample/BARRIERS.md` records scope boundaries (`0` outside-Lean barriers).

## Prior Work and Antecedents

- **Patrick Chan, Katherine Johnston, Anne Shiu, Aleksandra Sobieska, and Clare Spinner**, *"Identifiability of Linear Compartmental Models: The Impact of Removing Leaks and Edges"* (`https://arxiv.org/abs/2102.04417`, `arXiv:2102.04417v2`, p. 8) — Read Sections 2 and 4 of arXiv:2102.04417v2. Conjecture 2.20 allows multiple inputs.
- **Elizabeth Gross, Nicolette Meshkat, and Anne Shiu**, *"Identifiability of linear compartmental models: the singular locus"* (`https://arxiv.org/abs/1709.10013`, 2022, `DOI:10.48550/arxiv.1709.10013, DOI:10.1016/j.aam.2021.102268`) — Read Section 3 of arXiv:1709.10013v3. Theorem 3.1 assumes a single input and output at the same compartment. Example 3.3 removes two edges. Question 3.4 asks about one deletion under that theorem’s hypotheses.
- **Natali Gogishvili**, *"Database for identifiability properties of linear compartmental models"* (`https://arxiv.org/abs/2406.16132`, 2024) — Read Section 5 of arXiv:2406.16132v1. The counterexamples remove a leak.
- **Nicolette Meshkat and Anne Shiu**, *"Structural Identifiability of Compartmental Models: Recent Progress and Future Directions"* (`https://arxiv.org/abs/2507.04496`, 2025) — Read Section 5 of arXiv:2507.04496v1. Tables 2 and 3 survey identifiable graph classes.
- **Saber Ahmed, Natasha Crepeau, Paul R. Dessauer Jr., Alexis Edozie, Odalys Garcia-Lopez, Tanisha Grimsley, Jordy Lopez Garcia, Viridiana Neri, and Anne Shiu**, *"Identifiability of Directed-Cycle and Catenary Linear Compartmental Models"* (`https://arxiv.org/abs/2412.05283`, *SIAM J. Appl. Dyn. Syst.* 2026, `DOI:10.1137/25m1728636`) — Read Section 4 of arXiv:2412.05283v3. The singular-locus hyperplanes concern directed cycles.
- **Elizabeth Gross, Heather Harrington, Nicolette Meshkat, and Anne Shiu**, *"Linear Compartmental Models: Input-Output Equations and Operations That Preserve Identifiability"* (`https://doi.org/10.1137/18m1204826`, *SIAM J. Appl. Math.* 2019) — Read Propositions 2.3 and 2.14 of arXiv:1808.00335v2 on the determinantal input-output equation and the generic rank criterion.

## Degree convention

In the comment above C5 in `Challenge.lean`, p denotes the parent dimension q + 1. The declaration uses q for the number of surviving variables. Its strict rank bound is rank J_G < q. For the classical valuation inequality see [The Stacks Project](https://stacks.math.columbia.edu/tag/0EXQ).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
