# Upstream Integration Guide: `leanprover-community/physlib`

This repository is engineered for frictionless upstream integration into **`leanprover-community/physlib`** (the successor to `HEPLean/PhysLean`) as a topological condensed matter module.

## 1. Toolchain Alignment
- **Lean 4:** `leanprover/lean4:v4.37.1` (exact match with `physlib` `master`)
- **Mathlib4:** `rev = "v4.37.1"` (exact match with `physlib` `master`)
- **Minimal imports:** Each file imports only the exact Mathlib modules it requires (no monolithic `import Mathlib`), compatible with Physlib's `check_file_imports` and `redundant_imports` linters.

## 2. Recommended Entry Point & Target Directory Layout in `physlib`
`physlib` already provides a `CondensedMatter/Topology` directory (alongside `PhyslibAlpha.CondensedMatter.TightBindingChain`). For AI-assisted contributions, **`PhyslibAlpha`** is the recommended entry point with a lighter review process before later promotion to core `Physlib`:

```
PhyslibAlpha/CondensedMatter/Topology/SSH/   (later promotable to Physlib/CondensedMatter/Topology/SSH/)
├── Basic.lean           -- SSHSpace, Pauli matrices, disordered/uniform H, self-adjointness, chiral symmetry, uniform l² bounds
├── Bulk.lean            -- Bloch Hamiltonian H(k), plane-wave relation, matrix gap, Cauchy winding number ν ∈ {0, 1}
├── Boundary.lean        -- Kernel recurrences, explicit edge zero mode, decay length ξ, dim ker H ∈ {0, 1}
├── BulkBoundary.lean    -- Bulk-boundary correspondence, chiral index, uniform & Lyapunov disorder stability
├── FiniteChain.lean     -- Finite open chain H_L, exact coupling, 0 < E₀ ≤ |w|e^(-L/ξ), trivial gap
└── Examples.lean        -- Concrete non-vacuity witnesses & v₀ = 0 sharpness counterexample
```

## 3. Ready-to-Use Pull Request Description

> ### Title
> `feat(CondensedMatter/Topology): formal verification of 1D SSH bulk-boundary correspondence, disorder stability, and finite-chain hybridization`
>
> ### Summary
> Adds a verified 1D Su–Schrieffer–Heeger (SSH) topological insulator module under `PhyslibAlpha/CondensedMatter/Topology/SSH/` (AI-assisted formalization using Gemini Neon at High effort, fully kernel-checked):
> - Boundedness, self-adjointness, chiral symmetry $\Gamma H \Gamma = -H$, and spectral symmetry ($E \leftrightarrow -E$) on $\ell^2(\mathbb{N}, \mathbb{C}^2)$ for arbitrary bounded complex site-dependent hoppings $v_n, w_n$, plus $\ell^2$ operator norm lower bounds for uniform hoppings.
> - Bulk Bloch Hamiltonian $H(k) = \mathbf{d}(k)\cdot\boldsymbol{\sigma}$, real-space plane-wave relation, open bulk matrix gap for $|v| \neq |w|$, and non-circular Cauchy-integral evaluation of the winding number $\nu(v, w) \in \{0, 1\}$.
> - Exact boundary zero-mode classification ($\dim_{\mathbb{C}} \ker H_{v,w} = \nu(v, w)$) and chiral index theorem.
> - Exact $\ell^2$ disorder criterion (under $\psi_B \equiv 0$, e.g. $v_n \neq 0$), uniform/perturbative stability, Lyapunov-average topological stability ($\frac{1}{n}\sum_{j<n} \ln |v_j/w_j| \le \gamma < 0$), and a machine-verified $v_0 = 0$ counterexample demonstrating sharpness.
> - Finite open chain kernel dichotomy, exact hybridization coupling, spectral-theorem upper bound $0 < E_0 \le |w| e^{-L/\xi}$, and uniform trivial-phase gap $|E| \ge |v| - |w|$.
>
> ### Verification
> - `lake build` succeeds with 0 errors and 0 `sorry`s (2,902 LOC; 156 public / 181 total lemmas & theorems).
> - Programmatic axiom audit (`scripts/axiom_audit.lean`) passes on all **36 headline theorems**: depends only on `[propext, Classical.choice, Quot.sound]`.
> - Archival Zenodo DOI: `10.5281/zenodo.25578139`.

## 4. Upstream Steps Before Opening the PR
1. Fork `https://github.com/leanprover-community/physlib` and copy `SSHBulkBoundary/*.lean` into `PhyslibAlpha/CondensedMatter/Topology/SSH/` (updating the namespace `SSHBulkBoundary` → `PhyslibAlpha.CondensedMatter.Topology.SSH` and imports).
2. Add `module` header / `public` annotations if required by Physlib's module-system lint rules.
3. Run Physlib's Alpha linter suite (`lake exe runPhyslibAlphaLinters`) and open the PR!
