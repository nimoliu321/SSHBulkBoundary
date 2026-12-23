# Artifact Evaluation Guide (`SSHBulkBoundary`)

This guide enables reviewers and Artifact Evaluation Committees (AEC) to reproduce the complete Lean 4 verification and map every theorem in the paper 1-to-1 to its formal Lean 4 declaration.

## 1. Quick Verification (< 3 minutes with Mathlib4 cache)

Requirements: `elan` (Lean 4 toolchain manager; reads `lean-toolchain` = `leanprover/lean4:v4.37.1`), `git`, and internet access for fetching the precompiled Mathlib4 `.olean` cache.

```bash
# 1. Fetch precompiled Mathlib4 artifacts (~2-4 GB)
lake exe cache get

# 2. Build all modules (Basic, Bulk, Boundary, BulkBoundary, FiniteChain, Examples)
lake build

# 3. Verify zero sorry / admit / custom axioms
grep -rnE '\bsorry\b|\badmit\b|^axiom ' SSHBulkBoundary.lean SSHBulkBoundary/

# 4. Run programmatic axiom audit (fails if any theorem uses axioms outside {propext, Classical.choice, Quot.sound})
lake env lean scripts/axiom_audit.lean
```

Expected output of step 4 ends with:
`Axiom audit PASSED for all 36 headline theorems.`

## 2. Paper-to-Lean 4 Theorem Mapping

| Paper Reference | Formal Lean 4 Declaration | Source File |
| :--- | :--- | :--- |
| Definition 3.1 ($H_{v,w}$) | `SSHBulkBoundary.BoundedHoppings`, `disorderedHamiltonian`, `sshHamiltonian` | `SSHBulkBoundary/Basic.lean` |
| Theorem 3.2(1) (Self-adjointness) | `SSHBulkBoundary.disorderedHamiltonian_isSymmetric` | `SSHBulkBoundary/Basic.lean` |
| Theorem 3.2(2–3) (Chiral symmetry) | `SSHBulkBoundary.chiralOp_sq`, `chiral_anticommute`, `chiral_conjugation` | `SSHBulkBoundary/Basic.lean` |
| Theorem 3.2(4) (Spectral symmetry) | `SSHBulkBoundary.spectral_symmetry` | `SSHBulkBoundary/Basic.lean` |
| Proposition 3.3 ($\ell^2$ operator lower bounds) | `SSHBulkBoundary.sshHamiltonian_trivial_norm_ge`, `sshHamiltonian_trivial_spectral_gap`, `sshHamiltonian_bulk_gap_of_ampA_zero` | `SSHBulkBoundary/Basic.lean` |
| Proposition 4.1 (Bloch wave & matrix gap) | `SSHBulkBoundary.bloch_plane_wave_relation`, `blochHamiltonian_chiral`, `blochHamiltonian_sq`, `spectral_gap_pos` | `SSHBulkBoundary/Bulk.lean` |
| Definition 4.2 (Winding number) | `SSHBulkBoundary.windingIntegral`, `windingNumber` | `SSHBulkBoundary/Bulk.lean` |
| Theorem 4.3(1) (Circle integral) | `SSHBulkBoundary.star_windingIntegral_eq_circleIntegral` | `SSHBulkBoundary/Bulk.lean` |
| Theorem 4.3(2) ($\nu \in \{0, 1\}$) | `SSHBulkBoundary.windingNumber_of_lt`, `windingNumber_of_gt` | `SSHBulkBoundary/Bulk.lean` |
| Theorem 5.1(1) (Edge mode & decay $\xi$) | `SSHBulkBoundary.normalizedEdgeZeroMode_norm`, `edgeZeroMode_exp_decay`, `finrank_ker_of_lt` | `SSHBulkBoundary/Boundary.lean` |
| Theorem 5.1(2) (Trivial absence) | `SSHBulkBoundary.ker_eq_bot_of_gt`, `finrank_ker_of_gt` | `SSHBulkBoundary/Boundary.lean` |
| Theorem 5.2 (Bulk-Boundary & Index) | `SSHBulkBoundary.bulk_boundary_correspondence`, `bulk_boundary_correspondence_real`, `bulk_boundary_correspondence_chiral_index` | `SSHBulkBoundary/BulkBoundary.lean` |
| Lemma 6.1 (Backward vanishing) | `SSHBulkBoundary.ampB_eq_zero_of_prod_tendsto_zero`, `ampB_eq_zero_of_v_ne_zero` | `SSHBulkBoundary/Boundary.lean` |
| Theorem 6.2(1) (Exact $\ell^2$ criterion, $\psi_B \equiv 0$) | `SSHBulkBoundary.disordered_ker_finrank_eq_one`, `disordered_ker_finrank_eq_zero` | `SSHBulkBoundary/BulkBoundary.lean` |
| Theorem 6.2(2) (Uniform/perturbative) | `SSHBulkBoundary.disorder_stability_uniform`, `disorder_stability_perturbation` | `SSHBulkBoundary/BulkBoundary.lean` |
| Theorem 6.2(3–4) (Lyapunov average) | `SSHBulkBoundary.disorder_stability_lyapunov`, `disorder_trivial_lyapunov` | `SSHBulkBoundary/BulkBoundary.lean` |
| Proposition 7.1 (Finite-chain kernel) | `SSHBulkBoundary.finite_finrank_ker_dimerized`, `finite_ker_eq_bot_of_v_ne_zero` | `SSHBulkBoundary/FiniteChain.lean` |
| Theorem 7.2(1) (Hybridization coupling) | `SSHBulkBoundary.norm_hybridization_coupling` | `SSHBulkBoundary/FiniteChain.lean` |
| Theorem 7.2(2) ($0 < E_0 \le |w| e^{-L/\xi}$) | `SSHBulkBoundary.exists_hybridized_eigenpair_exp_small` | `SSHBulkBoundary/FiniteChain.lean` |
| Theorem 7.2(3) (Finite trivial gap) | `SSHBulkBoundary.finite_trivial_norm_ge`, `finite_trivial_spectral_gap` | `SSHBulkBoundary/FiniteChain.lean` |
| Remark 6.3 / Section 8 (Witnesses & counterexample) | `SSHBulkBoundary.Examples.alternatingDisorder_finrank_eq_one`, `counterexample_two_zero_modes`, and `example`s | `SSHBulkBoundary/Examples.lean` |
