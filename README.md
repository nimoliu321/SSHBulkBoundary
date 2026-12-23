# SSHBulkBoundary: Machine-Checked Bulk-Boundary Correspondence for the 1D SSH Model in Lean 4

[![Lean 4 CI & Axiom Audit](https://github.com/nimoliu321/SSHBulkBoundary/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/nimoliu321/SSHBulkBoundary/actions/workflows/lean_action_ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25578139.svg)](https://doi.org/10.5281/zenodo.25578139)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Complete, machine-verified, AI-assisted formalization in **Lean 4 (`v4.37.1`, aligned with `leanprover-community/physlib`)** of the topological phase structure, bulk-boundary correspondence, chiral-symmetric disorder stability, and finite-chain exponential hybridization of the 1D Su–Schrieffer–Heeger (SSH) tight-binding model.

## Repository Contents

| Path | Description |
| :--- | :--- |
| `SSHBulkBoundary/Basic.lean` | **Milestone 1:** $\ell^2(\mathbb{N}, \mathbb{C}^2)$ Hilbert space, Pauli matrices, boundedness & self-adjointness of $H_{v,w}$ (uniform & disordered), chiral operator $\Gamma = I \otimes \sigma_z$, $\Gamma H \Gamma = -H$, spectral symmetry ($E \leftrightarrow -E$), and infinite-dimensional $\ell^2$ operator norm lower bounds (uniform hoppings). |
| `SSHBulkBoundary/Bulk.lean` | **Milestone 2:** Bulk Bloch Hamiltonian $H(k) = \mathbf{d}(k)\cdot\boldsymbol{\sigma}$, real-space Bloch plane-wave relation, open bulk matrix gap for $\|v\| \neq \|w\|$, and non-circular Cauchy-integral evaluation of the winding number $\nu(v, w) \in \{0, 1\}$. |
| `SSHBulkBoundary/Boundary.lean` | **Milestone 3:** Kernel recurrence equations, explicit normalized edge zero mode with localization length $\xi = 1/\ln(\|w\|/\|v\|)$, uniqueness ($\dim\ker H = 1$) for $\|v\| < \|w\|$, and absence ($\ker H = \bot$) for $\|v\| > \|w\|$. |
| `SSHBulkBoundary/BulkBoundary.lean` | **Milestone 4:** Bulk-boundary correspondence ($\dim_{\mathbb{C}} \ker H_{v,w} = \nu(v, w)$), chiral index theorem, exact $\ell^2$ disorder criterion (under $\psi_B \equiv 0$, e.g. $v_n \neq 0$), uniform/perturbative stability, and Lyapunov-average disorder robustness. |
| `SSHBulkBoundary/FiniteChain.lean` | **Milestone 5:** Finite open SSH chain $H_L$ on $\mathbb{C}^L \otimes \mathbb{C}^2$, kernel dichotomy ($\dim\ker H_L = 2$ at $v=0$ vs. $\ker H_L = \bot$ for $v \neq 0$), exact hybridization coupling, spectral-theorem upper bound $0 < E_0 \le \|w\| e^{-L/\xi}$, and uniform trivial-phase gap $\|E\| \ge \|v\| - \|w\|$. |
| `SSHBulkBoundary/Examples.lean` | Concrete non-vacuity witnesses (clean phases, alternating strong disorder, $L=10$ chain) and machine-verified $v_0 = 0$ counterexample showing sharpness of the $\psi_B \equiv 0$ condition. |
| `blueprint/blueprint.tex`, `blueprint.pdf` | `leanblueprint`-compatible mathematical blueprint and dependency map. |
| `paper/paper.tex`, `paper/paper.pdf`, `paper/references.bib` | Complete publication-ready manuscript targeting CPP / ITP / JFR / arXiv (`math-ph`, `cond-mat.mes-hall`). |
| `PHYSLIB_PR.md` | Upstream integration guide and PR template for `leanprover-community/physlib`. |

## Building & Verifying

```bash
lake exe cache get
lake build
```

All **36 headline theorems** (out of 156 public / 181 total lemmas and theorems, 2,902 LOC) are programmatically audited by `lake env lean scripts/axiom_audit.lean` and depend exclusively on `[propext, Classical.choice, Quot.sound]`, with **0 errors** and **0 `sorry`s**.
