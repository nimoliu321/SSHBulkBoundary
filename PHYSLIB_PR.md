# Upstream Integration Guide: `leanprover-community/physlib`

This repository is engineered for frictionless upstream integration into **`leanprover-community/physlib`** (the successor to `HEPLean/PhysLean`) as its first **Topological Condensed Matter** module.

## 1. Toolchain Alignment
- **Lean 4:** `leanprover/lean4:v4.37.1` (exact match with `physlib` `master`)
- **Mathlib4:** `rev = "v4.37.1"` (exact match with `physlib` `master`)
- **Minimal imports:** Each file imports only the exact Mathlib modules it requires (no monolithic `import Mathlib`), compatible with Physlib's `check_file_imports` and `redundant_imports` linters.

## 2. Proposed Target Module Layout in `physlib`
Complements the existing `PhyslibAlpha.CondensedMatter.TightBindingChain` module:

```
Physlib/CondensedMatter/Topological/SSH/
├── Basic.lean           -- SSHSpace, Pauli matrices, disordered/uniform H, self-adjointness, chiral symmetry
├── Bulk.lean            -- Bloch Hamiltonian H(k), spectral gap, Cauchy-integral winding number ν ∈ {0, 1}
├── Boundary.lean        -- Kernel recurrences, explicit edge zero mode, decay length ξ, dim ker H ∈ {0, 1}
├── BulkBoundary.lean    -- Bulk-boundary correspondence, chiral index, uniform & Lyapunov disorder stability
└── FiniteChain.lean     -- Finite open chain H_L, exact hybridization coupling, 0 < E₀ ≤ |w|e^(-L/ξ), trivial gap
```

## 3. Ready-to-Use Pull Request Description

> ### Title
> `feat(CondensedMatter): formal verification of 1D SSH bulk-boundary correspondence, disorder stability, and finite-chain hybridization`
>
> ### Summary
> Adds the first topological condensed matter module to `Physlib`, formalizing the 1D Su–Schrieffer–Heeger (SSH) tight-binding model on both the half-infinite chain $\ell^2(\mathbb{N}, \mathbb{C}^2)$ and finite open chains $\mathbb{C}^L \otimes \mathbb{C}^2$:
> - Boundedness, self-adjointness, chiral symmetry $\Gamma H \Gamma = -H$, and spectral symmetry ($E \leftrightarrow -E$) for arbitrary bounded complex site-dependent hoppings $v_n, w_n$.
> - Bulk Bloch Hamiltonian $H(k) = \mathbf{d}(k)\cdot\boldsymbol{\sigma}$, open spectral gap for $|v| \neq |w|$, and non-circular Cauchy-integral evaluation of the winding number $\nu(v, w) \in \{0, 1\}$.
> - Exact boundary zero-mode classification ($\dim_{\mathbb{C}} \ker H_{v,w} = \nu(v, w)$) and chiral index theorem.
> - Exact $\ell^2$ disorder criterion, uniform/perturbative stability, and Lyapunov-average topological stability ($\frac{1}{n}\sum_{j<n} \ln |v_j/w_j| \le \gamma < 0$).
> - Finite open chain kernel dichotomy, exact hybridization coupling, spectral-theorem bound $0 < E_0 \le |w| e^{-L/\xi}$, and uniform trivial-phase gap $|E| \ge |v| - |w|$.
>
> ### Verification
> - `lake build` succeeds with 0 errors and 0 `sorry`s.
> - `#print axioms` audited across all 23 headline theorems: depends only on `[propext, Classical.choice, Quot.sound]`.

## 4. Upstream Steps Before Opening the PR
1. Fork `https://github.com/leanprover-community/physlib` and copy `SSHBulkBoundary/*.lean` into `Physlib/CondensedMatter/Topological/SSH/` (updating the namespace `SSHBulkBoundary` → `Physlib.CondensedMatter.Topological.SSH` and imports).
2. Add `module` header / `public` annotations if required by Physlib's module-system lint rules.
3. Run Physlib's linter suite (`lake exe lint_all`) and open the PR!
