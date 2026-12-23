import SSHBulkBoundary.Basic
import SSHBulkBoundary.Boundary
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Milestone 5: Finite Open SSH Chain & Exponential Hybridization Bound ($0 < E_0 \le |w| e^{-L/\xi}$)

This file formalizes the finite open 1D SSH chain of $L$ unit cells on
$\mathcal{H}_L = \mathbb{C}^L \otimes \mathbb{C}^2 \cong \ell^2(\operatorname{Fin} L \times \operatorname{Fin} 2)$:
* Self-adjointness (`finiteSSHOp_isSymmetric`) and chiral symmetry $\Gamma_L H_L \Gamma_L = -H_L$
  (`finiteChiral_conjugation`, `finite_spectral_symmetry`).
* Exact kernel dichotomy:
  - Dimerized limit ($v = 0, w \neq 0, L \ge 1$): $\dim_{\mathbb{C}} \ker H_L = 2$ (strictly
    localized left and right edge zero modes).
  - Nonzero intracell hopping ($v \neq 0$): $\ker H_L = \{0\}$ (no exact zero mode exists on a
    finite chain; edge modes must hybridize away from $E = 0$).
* Truncated left and right edge states $|\psi_L\rangle, |\psi_R\rangle$, exact residual norm
  $\|H_L \hat\psi_L\| \le |w|\,e^{-L/\xi}$, and exact hybridization matrix element
  $|\langle \hat\psi_R | H_L | \hat\psi_L \rangle| =
  \frac{|w|(1 - |v/w|^2)}{1 - |v/w|^{2L}} e^{-L/\xi}$.
* **Spectral-theorem upper bound (`exists_hybridized_eigenpair_exp_small`)**:
  For every $L \ge 1$ and $0 < |v| < |w|$, $H_L$ possesses an exact chiral-partner pair of
  orthogonal eigenstates $\phi_\pm$ with $H_L \phi_\pm = \pm E_0 \phi_\pm$ and
  $0 < E_0 \le |w|\,|v/w|^L = |w|\,e^{-L/\xi}$ (strict positivity plus exponential upper bound;
  a matching exponential lower bound on $E_0$ is not proved here).
* **Trivial-phase finite-chain gap (`finite_trivial_spectral_gap`)**:
  For $|v| > |w|$, every state satisfies $(|v| - |w|)\|\psi\| \le \|H_L \psi\|$, so every
  eigenvalue of $H_L$ satisfies $|E| \ge |v| - |w| > 0$ (no in-gap states for any $L$).
-/

noncomputable section

open scoped InnerProductSpace

namespace SSHBulkBoundary

/-! ### Helper for shifted finite sums on `Fin L` -/

private lemma sum_dite_shift {α : Type*} [AddCommMonoid α] (L : ℕ) (f : Fin L → Fin L → α) :
    (∑ n : Fin L, if h : 0 < n.val then f ⟨n.val - 1, by omega⟩ n else 0) =
    (∑ m : Fin L, if h : m.val + 1 < L then f m ⟨m.val + 1, h⟩ else 0) := by
  cases L with
  | zero => simp
  | succ L' =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Fin.val_succ,
      Nat.succ_pos, Nat.add_sub_cancel, Fin.val_castSucc, Nat.add_lt_add_iff_right, Fin.is_lt,
      Fin.val_last, lt_self_iff_false, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1

/-! ### Finite-Chain Hilbert Space, Hamiltonian, and Chiral Symmetry -/

/-- Single-particle Hilbert space $\mathcal{H}_L = \mathbb{C}^L \otimes \mathbb{C}^2$ of a
finite open SSH chain with $L$ unit cells. Index `(n, 0)` is sublattice $A$ and `(n, 1)` is
sublattice $B$ at unit cell `n : Fin L`. -/
abbrev FiniteSSHSpace (L : ℕ) := EuclideanSpace ℂ (Fin L × Fin 2)

lemma finiteSSHSpace_finrank (L : ℕ) :
    Module.finrank ℂ (FiniteSSHSpace L) = 2 * L := by
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Raw componentwise action of the finite open SSH Hamiltonian $H_L(v, w)$. -/
def finiteSSHFun (L : ℕ) (v w : ℂ) (ψ : FiniteSSHSpace L) : Fin L × Fin 2 → ℂ :=
  fun p =>
    match p.2 with
    | ⟨0, _⟩ =>
      v * ψ (p.1, 1) +
        if h : 0 < p.1.val then star w * ψ (⟨p.1.val - 1, by omega⟩, 1) else 0
    | ⟨1, _⟩ =>
      star v * ψ (p.1, 0) +
        if h : p.1.val + 1 < L then w * ψ (⟨p.1.val + 1, h⟩, 0) else 0

/-- The finite open SSH tight-binding Hamiltonian $H_L(v, w) : \mathcal{H}_L \to_{\mathbb{C}} \mathcal{H}_L$. -/
def finiteSSHOp (L : ℕ) (v w : ℂ) : FiniteSSHSpace L →ₗ[ℂ] FiniteSSHSpace L where
  toFun ψ := WithLp.toLp 2 (finiteSSHFun L v w ψ)
  map_add' φ ψ := by
    ext ⟨n, s⟩
    fin_cases s <;> simp [finiteSSHFun]
    · split_ifs <;> ring
    · split_ifs <;> ring
  map_smul' c ψ := by
    ext ⟨n, s⟩
    fin_cases s <;> simp [finiteSSHFun]
    · split_ifs <;> ring
    · split_ifs <;> ring

@[simp] lemma finiteSSHOp_apply_A {L : ℕ} (v w : ℂ) (ψ : FiniteSSHSpace L) (n : Fin L) :
    finiteSSHOp L v w ψ (n, 0) =
      v * ψ (n, 1) +
        if h : 0 < n.val then star w * ψ (⟨n.val - 1, by omega⟩, 1) else 0 := rfl

@[simp] lemma finiteSSHOp_apply_B {L : ℕ} (v w : ℂ) (ψ : FiniteSSHSpace L) (n : Fin L) :
    finiteSSHOp L v w ψ (n, 1) =
      star v * ψ (n, 0) +
        if h : n.val + 1 < L then w * ψ (⟨n.val + 1, h⟩, 0) else 0 := rfl

lemma finite_inner_eq {L : ℕ} (φ ψ : FiniteSSHSpace L) :
    ⟪φ, ψ⟫_ℂ = ∑ n : Fin L, (star (φ (n, 0)) * ψ (n, 0) + star (φ (n, 1)) * ψ (n, 1)) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  congr 1 with n
  simp [Fin.sum_univ_two, mul_comm]

lemma finite_norm_sq_eq {L : ℕ} (ψ : FiniteSSHSpace L) :
    ‖ψ‖ ^ 2 = ∑ n : Fin L, (‖ψ (n, 0)‖ ^ 2 + ‖ψ (n, 1)‖ ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  congr 1 with n
  simp [Fin.sum_univ_two]

/-- Self-adjointness of the finite open SSH Hamiltonian: $\langle H_L \phi, \psi \rangle =
\langle \phi, H_L \psi \rangle$. -/
theorem finiteSSHOp_isSymmetric (L : ℕ) (v w : ℂ) :
    (finiteSSHOp L v w).IsSymmetric := by
  intro φ ψ
  rw [finite_inner_eq, finite_inner_eq]
  have hL :
      (∑ n : Fin L, (star (finiteSSHOp L v w φ (n, 0)) * ψ (n, 0) +
        star (finiteSSHOp L v w φ (n, 1)) * ψ (n, 1))) =
      (∑ n : Fin L, (star v * star (φ (n, 1)) * ψ (n, 0) + v * star (φ (n, 0)) * ψ (n, 1))) +
      (∑ n : Fin L, (if h : 0 < n.val then w * star (φ (⟨n.val - 1, by omega⟩, 1)) * ψ (n, 0) else 0)) +
      (∑ n : Fin L, (if h : n.val + 1 < L then star w * star (φ (⟨n.val + 1, h⟩, 0)) * ψ (n, 1) else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [finiteSSHOp_apply_A, finiteSSHOp_apply_B]
    split_ifs <;> simp only [star_add, star_mul', star_star, add_zero] <;> ring
  have hR :
      (∑ n : Fin L, (star (φ (n, 0)) * finiteSSHOp L v w ψ (n, 0) +
        star (φ (n, 1)) * finiteSSHOp L v w ψ (n, 1))) =
      (∑ n : Fin L, (star v * star (φ (n, 1)) * ψ (n, 0) + v * star (φ (n, 0)) * ψ (n, 1))) +
      (∑ n : Fin L, (if h : n.val + 1 < L then w * star (φ (n, 1)) * ψ (⟨n.val + 1, h⟩, 0) else 0)) +
      (∑ n : Fin L, (if h : 0 < n.val then star w * star (φ (n, 0)) * ψ (⟨n.val - 1, by omega⟩, 1) else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [finiteSSHOp_apply_A, finiteSSHOp_apply_B]
    split_ifs <;> ring
  rw [hL, hR]
  have hs1 := sum_dite_shift L (fun m n => w * star (φ (m, 1)) * ψ (n, 0))
  have hs2 := (sum_dite_shift L (fun m n => star w * star (φ (n, 0)) * ψ (m, 1))).symm
  rw [hs1, hs2]

/-- Chiral symmetry operator $\Gamma_L = I_L \otimes \sigma_z$ on the finite open SSH chain. -/
def finiteChiralOp (L : ℕ) : FiniteSSHSpace L →ₗ[ℂ] FiniteSSHSpace L where
  toFun ψ := WithLp.toLp 2 fun p => if p.2 = 0 then ψ p else -ψ p
  map_add' φ ψ := by
    ext ⟨n, s⟩
    fin_cases s
    · simp
    · simp; ring
  map_smul' c ψ := by
    ext ⟨n, s⟩
    fin_cases s <;> simp [mul_neg]

@[simp] lemma finiteChiralOp_apply_A {L : ℕ} (ψ : FiniteSSHSpace L) (n : Fin L) :
    finiteChiralOp L ψ (n, 0) = ψ (n, 0) := rfl

@[simp] lemma finiteChiralOp_apply_B {L : ℕ} (ψ : FiniteSSHSpace L) (n : Fin L) :
    finiteChiralOp L ψ (n, 1) = -ψ (n, 1) := rfl

@[simp] lemma finiteChiralOp_sq_apply {L : ℕ} (ψ : FiniteSSHSpace L) :
    finiteChiralOp L (finiteChiralOp L ψ) = ψ := by
  ext ⟨n, s⟩
  fin_cases s
  · exact finiteChiralOp_apply_A _ _
  · change -(-ψ (n, 1)) = ψ (n, 1); ring

lemma finiteChiralOp_norm {L : ℕ} (ψ : FiniteSSHSpace L) :
    ‖finiteChiralOp L ψ‖ = ‖ψ‖ := by
  have hsq : ‖finiteChiralOp L ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [finite_norm_sq_eq, finite_norm_sq_eq]
    congr 1 with n
    simp
  nlinarith [norm_nonneg (finiteChiralOp L ψ), norm_nonneg ψ]

lemma finiteChiralOp_ne_zero {L : ℕ} {ψ : FiniteSSHSpace L} (hψ : ψ ≠ 0) :
    finiteChiralOp L ψ ≠ 0 := by
  intro h
  apply hψ
  have := congrArg (finiteChiralOp L) h
  simpa using this

/-- Chiral anticommutation on the finite open chain: $\Gamma_L H_L + H_L \Gamma_L = 0$. -/
theorem finiteChiral_anticommute (L : ℕ) (v w : ℂ) (ψ : FiniteSSHSpace L) :
    finiteChiralOp L (finiteSSHOp L v w ψ) + finiteSSHOp L v w (finiteChiralOp L ψ) = 0 := by
  ext ⟨n, s⟩
  fin_cases s
  · change finiteChiralOp L (finiteSSHOp L v w ψ) (n, 0) +
        finiteSSHOp L v w (finiteChiralOp L ψ) (n, 0) = 0
    simp only [finiteChiralOp_apply_A, finiteSSHOp_apply_A, finiteChiralOp_apply_B]
    split_ifs <;> ring
  · change finiteChiralOp L (finiteSSHOp L v w ψ) (n, 1) +
        finiteSSHOp L v w (finiteChiralOp L ψ) (n, 1) = 0
    simp only [finiteChiralOp_apply_B, finiteSSHOp_apply_B, finiteChiralOp_apply_A]
    split_ifs <;> ring

/-- Finite-chain chiral symmetry: $\Gamma_L H_L \Gamma_L = -H_L$. -/
theorem finiteChiral_conjugation (L : ℕ) (v w : ℂ) (ψ : FiniteSSHSpace L) :
    finiteChiralOp L (finiteSSHOp L v w (finiteChiralOp L ψ)) = -finiteSSHOp L v w ψ := by
  have h := finiteChiral_anticommute L v w (finiteChiralOp L ψ)
  rw [finiteChiralOp_sq_apply] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Finite-chain spectral symmetry: $H_L \psi = E \psi \implies H_L(\Gamma_L\psi) = -E(\Gamma_L\psi)$. -/
theorem finite_spectral_symmetry (L : ℕ) (v w : ℂ) {ψ : FiniteSSHSpace L} {E : ℂ}
    (heig : finiteSSHOp L v w ψ = E • ψ) :
    finiteSSHOp L v w (finiteChiralOp L ψ) = (-E) • finiteChiralOp L ψ := by
  have h := finiteChiral_anticommute L v w ψ
  rw [heig, map_smul] at h
  rw [eq_neg_of_add_eq_zero_right h, neg_smul]

/-! ### Exact Finite-Chain Kernel Dichotomy -/

/-- Whenever $v \neq 0$, the finite open SSH Hamiltonian is invertible ($\ker H_L = \{0\}$):
no exact zero-energy state exists on a finite chain, so the two edge modes must hybridize. -/
theorem finite_ker_eq_bot_of_v_ne_zero (L : ℕ) {v w : ℂ} (hv : v ≠ 0) :
    LinearMap.ker (finiteSSHOp L v w) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ψ hψ
  rw [LinearMap.mem_ker] at hψ
  have hB : ∀ (k : ℕ) (hk : k < L), ψ (⟨k, hk⟩, 1) = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 := congrArg (fun φ : FiniteSSHSpace L => φ (⟨0, hk⟩, 0)) hψ
      simp only [finiteSSHOp_apply_A, lt_self_iff_false, ↓reduceDIte, add_zero,
        PiLp.zero_apply] at h0
      exact (mul_eq_zero.1 h0).resolve_left hv
    | succ k ih =>
      intro hk
      have hk' : k < L := by omega
      have hstep := congrArg (fun φ : FiniteSSHSpace L => φ (⟨k + 1, hk⟩, 0)) hψ
      simp only [finiteSSHOp_apply_A, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel,
        PiLp.zero_apply] at hstep
      rw [ih hk', mul_zero, add_zero] at hstep
      exact (mul_eq_zero.1 hstep).resolve_left hv
  have hA : ∀ (d : ℕ) (hd : d < L), ψ (⟨L - 1 - d, by omega⟩, 0) = 0 := by
    intro d
    induction d with
    | zero =>
      intro hd
      have hlast := congrArg (fun φ : FiniteSSHSpace L => φ (⟨L - 1, by omega⟩, 1)) hψ
      have hnot : ¬ (L - 1 + 1 < L) := by omega
      simp only [finiteSSHOp_apply_B, hnot, ↓reduceDIte, add_zero, PiLp.zero_apply] at hlast
      have hsv : star v ≠ 0 := by simpa using hv
      simpa using (mul_eq_zero.1 hlast).resolve_left hsv
    | succ d ih =>
      intro hd
      have hd' : d < L := by omega
      have hlt : L - 1 - (d + 1) + 1 < L := by omega
      have hstep := congrArg (fun φ : FiniteSSHSpace L => φ (⟨L - 1 - (d + 1), by omega⟩, 1)) hψ
      simp only [finiteSSHOp_apply_B, hlt, ↓reduceDIte, PiLp.zero_apply] at hstep
      have hidx : (⟨L - 1 - (d + 1) + 1, hlt⟩ : Fin L) = ⟨L - 1 - d, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx, ih hd', mul_zero, add_zero] at hstep
      have hsv : star v ≠ 0 := by simpa using hv
      exact (mul_eq_zero.1 hstep).resolve_left hsv
  ext ⟨n, s⟩
  fin_cases s
  · have hd : L - 1 - n.val < L := by omega
    have hidx : (⟨L - 1 - (L - 1 - n.val), by omega⟩ : Fin L) = n := by
      ext; dsimp; omega
    simpa [hidx] using hA (L - 1 - n.val) hd
  · exact hB n.val n.isLt

/-- In the fully dimerized limit ($v = 0, w \neq 0$) on any chain of length $L \ge 1$, the
zero-mode space has exact dimension $2$ (one left edge mode at $(0, A)$ and one right edge
mode at $(L-1, B)$). -/
theorem finite_finrank_ker_dimerized {L : ℕ} (hL : 0 < L) {w : ℂ} (hw : w ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (finiteSSHOp L 0 w)) = 2 := by
  let idx0 : Fin L := ⟨0, hL⟩
  let idxLast : Fin L := ⟨L - 1, by omega⟩
  let eL : FiniteSSHSpace L :=
    WithLp.toLp 2 fun p => if p = (idx0, (0 : Fin 2)) then 1 else 0
  let eR : FiniteSSHSpace L :=
    WithLp.toLp 2 fun p => if p = (idxLast, (1 : Fin 2)) then 1 else 0
  have heL_ker : eL ∈ LinearMap.ker (finiteSSHOp L 0 w) := by
    rw [LinearMap.mem_ker]
    ext ⟨n, s⟩
    fin_cases s
    · change finiteSSHOp L 0 w eL (n, 0) = 0
      simp only [finiteSSHOp_apply_A, zero_mul, zero_add]
      split_ifs with h
      · simp [eL]
      · rfl
    · change finiteSSHOp L 0 w eL (n, 1) = 0
      simp only [finiteSSHOp_apply_B, star_zero, zero_mul, zero_add]
      split_ifs with h
      · have hne : (⟨n.val + 1, h⟩, (0 : Fin 2)) ≠ (idx0, (0 : Fin 2)) := by
          intro heq
          have := congrArg (fun p : Fin L × Fin 2 => p.1.val) heq
          simp [idx0] at this
        simp [eL, hne]
      · rfl
  have heR_ker : eR ∈ LinearMap.ker (finiteSSHOp L 0 w) := by
    rw [LinearMap.mem_ker]
    ext ⟨n, s⟩
    fin_cases s
    · change finiteSSHOp L 0 w eR (n, 0) = 0
      simp only [finiteSSHOp_apply_A, zero_mul, zero_add]
      split_ifs with h
      · have hne : (⟨n.val - 1, by omega⟩, (1 : Fin 2)) ≠ (idxLast, (1 : Fin 2)) := by
          intro heq
          have := congrArg (fun p : Fin L × Fin 2 => p.1.val) heq
          dsimp [idxLast] at this
          omega
        simp [eR, hne]
      · rfl
    · change finiteSSHOp L 0 w eR (n, 1) = 0
      simp only [finiteSSHOp_apply_B, star_zero, zero_mul, zero_add]
      split_ifs with h
      · simp [eR]
      · rfl
  have hker_eq : LinearMap.ker (finiteSSHOp L 0 w) =
      Submodule.span ℂ ({eL, eR} : Set (FiniteSSHSpace L)) := by
    ext ψ
    constructor
    · intro hψ
      rw [LinearMap.mem_ker] at hψ
      have hψ_eq : ψ = ψ (idx0, 0) • eL + ψ (idxLast, 1) • eR := by
        ext ⟨n, s⟩
        fin_cases s
        · change ψ (n, 0) = ψ (idx0, 0) * eL (n, 0) + ψ (idxLast, 1) * eR (n, 0)
          by_cases hn0 : n.val = 0
          · have hn : n = idx0 := Fin.ext hn0
            rw [hn]
            simp [eL, eR]
          · have hprev : n.val - 1 + 1 < L := by omega
            have heq := congrArg (fun φ : FiniteSSHSpace L => φ (⟨n.val - 1, by omega⟩, 1)) hψ
            simp only [finiteSSHOp_apply_B, star_zero, zero_mul, zero_add, hprev, ↓reduceDIte,
              PiLp.zero_apply] at heq
            have hidx : (⟨n.val - 1 + 1, hprev⟩ : Fin L) = n := by ext; dsimp; omega
            rw [hidx] at heq
            have hzero : ψ (n, 0) = 0 := (mul_eq_zero.1 heq).resolve_left hw
            have hneL : (n, (0 : Fin 2)) ≠ (idx0, 0) := by
              intro h; exact hn0 (congrArg (fun p : Fin L × Fin 2 => p.1.val) h)
            simp [eL, eR, hzero, hneL]
        · change ψ (n, 1) = ψ (idx0, 0) * eL (n, 1) + ψ (idxLast, 1) * eR (n, 1)
          by_cases hnL : n.val = L - 1
          · have hn : n = idxLast := Fin.ext hnL
            rw [hn]
            simp [eL, eR]
          · have hnext : 0 < n.val + 1 := Nat.succ_pos _
            have hlt : n.val + 1 < L := by omega
            have heq := congrArg (fun φ : FiniteSSHSpace L => φ (⟨n.val + 1, hlt⟩, 0)) hψ
            simp only [finiteSSHOp_apply_A, zero_mul, zero_add, hnext, ↓reduceDIte,
              Nat.add_sub_cancel, PiLp.zero_apply] at heq
            have hsw : star w ≠ 0 := by simpa using hw
            have hzero : ψ (n, 1) = 0 := (mul_eq_zero.1 heq).resolve_left hsw
            have hneR : (n, (1 : Fin 2)) ≠ (idxLast, 1) := by
              intro h; exact hnL (congrArg (fun p : Fin L × Fin 2 => p.1.val) h)
            simp [eL, eR, hzero, hneR]
      rw [hψ_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · intro hψ
      refine Submodule.span_le.2 ?_ hψ
      intro x hx
      rcases hx with rfl | rfl
      · exact heL_ker
      · exact heR_ker
  rw [hker_eq]
  have hind : LinearIndependent ℂ ![eL, eR] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun φ : FiniteSSHSpace L => φ (idx0, 0)) hc
    have h1 := congrArg (fun φ : FiniteSSHSpace L => φ (idxLast, 1)) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
    have heL0 : eL (idx0, 0) = 1 := by simp [eL]
    have heR0 : eR (idx0, 0) = 0 := by simp [eR]
    have heL1 : eL (idxLast, 1) = 0 := by simp [eL]
    have heR1 : eR (idxLast, 1) = 1 := by simp [eR]
    rw [heL0, heR0, mul_one, mul_zero, add_zero] at h0
    rw [heL1, heR1, mul_zero, mul_one, zero_add] at h1
    fin_cases i
    · exact h0
    · exact h1
  have hrange : Set.range ![eL, eR] = ({eL, eR} : Set (FiniteSSHSpace L)) := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  rw [← hrange, finrank_span_eq_card hind, Fintype.card_fin]

/-! ### Truncated Left & Right Edge Modes and Exact Hybridization Matrix Element -/

/-- Truncated left edge state $|\psi_L\rangle \in \mathcal{H}_L$, localized near $n = 0$ on
sublattice $A$: $(\psi_L)_{n,A} = (-\overline{v}/w)^n$, $(\psi_L)_{n,B} = 0$. -/
def leftEdgeMode (L : ℕ) (v w : ℂ) : FiniteSSHSpace L :=
  WithLp.toLp 2 fun p => if p.2 = 0 then (-(star v) / w) ^ p.1.val else 0

/-- Truncated right edge state $|\psi_R\rangle \in \mathcal{H}_L$, localized near $n = L - 1$
on sublattice $B$: $(\psi_R)_{n,A} = 0$, $(\psi_R)_{n,B} = (-v/\overline{w})^{L - 1 - n}$. -/
def rightEdgeMode (L : ℕ) (v w : ℂ) : FiniteSSHSpace L :=
  WithLp.toLp 2 fun p => if p.2 = 1 then (-v / star w) ^ (L - 1 - p.1.val) else 0

@[simp] lemma leftEdgeMode_A (L : ℕ) (v w : ℂ) (n : Fin L) :
    leftEdgeMode L v w (n, 0) = (-(star v) / w) ^ n.val := rfl

@[simp] lemma leftEdgeMode_B (L : ℕ) (v w : ℂ) (n : Fin L) :
    leftEdgeMode L v w (n, 1) = 0 := rfl

@[simp] lemma rightEdgeMode_A (L : ℕ) (v w : ℂ) (n : Fin L) :
    rightEdgeMode L v w (n, 0) = 0 := rfl

@[simp] lemma rightEdgeMode_B (L : ℕ) (v w : ℂ) (n : Fin L) :
    rightEdgeMode L v w (n, 1) = (-v / star w) ^ (L - 1 - n.val) := rfl

lemma inner_left_right_eq_zero (L : ℕ) (v w : ℂ) :
    ⟪leftEdgeMode L v w, rightEdgeMode L v w⟫_ℂ = 0 := by
  rw [finite_inner_eq]
  simp

lemma norm_sq_leftEdgeMode_sum (L : ℕ) (v w : ℂ) :
    ‖leftEdgeMode L v w‖ ^ 2 = ∑ n ∈ Finset.range L, ((‖v‖ / ‖w‖) ^ 2) ^ n := by
  rw [finite_norm_sq_eq]
  simp only [leftEdgeMode_A, leftEdgeMode_B, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
  rw [Fin.sum_univ_eq_sum_range (fun n => ‖(-(star v) / w) ^ n‖ ^ 2)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [norm_pow, norm_div, norm_neg, norm_star, ← pow_mul, mul_comm n 2, pow_mul]

lemma norm_sq_leftEdgeMode_ge_one {L : ℕ} (hL : 0 < L) (v w : ℂ) :
    1 ≤ ‖leftEdgeMode L v w‖ ^ 2 := by
  rw [norm_sq_leftEdgeMode_sum]
  have hmem : (0 : ℕ) ∈ Finset.range L := Finset.mem_range.2 hL
  have hle := Finset.single_le_sum (f := fun n => ((‖v‖ / ‖w‖) ^ 2) ^ n)
    (fun n _ => pow_nonneg (sq_nonneg _) n) hmem
  simpa using hle

lemma leftEdgeMode_ne_zero {L : ℕ} (hL : 0 < L) (v w : ℂ) :
    leftEdgeMode L v w ≠ 0 := by
  intro h0
  have h1 := norm_sq_leftEdgeMode_ge_one hL v w
  rw [h0, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at h1
  linarith

lemma norm_sq_leftEdgeMode_eq (L : ℕ) {v w : ℂ} (h : ‖v‖ < ‖w‖) :
    ‖leftEdgeMode L v w‖ ^ 2 = (1 - (‖v‖ / ‖w‖) ^ (2 * L)) / (1 - (‖v‖ / ‖w‖) ^ 2) := by
  rw [norm_sq_leftEdgeMode_sum]
  have hwpos : 0 < ‖w‖ := (norm_nonneg v).trans_lt h
  have hrlt : ‖v‖ / ‖w‖ < 1 := (div_lt_one hwpos).2 h
  have hrnn : 0 ≤ ‖v‖ / ‖w‖ := div_nonneg (norm_nonneg v) hwpos.le
  have hr2_ne : (‖v‖ / ‖w‖) ^ 2 ≠ 1 := by nlinarith
  rw [geom_sum_eq hr2_ne, ← pow_mul]
  rw [← neg_sub (1 : ℝ) ((‖v‖ / ‖w‖) ^ (2 * L)), ← neg_sub (1 : ℝ) ((‖v‖ / ‖w‖) ^ 2),
    neg_div_neg_eq]

lemma norm_rightEdgeMode_eq_left (L : ℕ) (v w : ℂ) :
    ‖rightEdgeMode L v w‖ = ‖leftEdgeMode L v w‖ := by
  have hsq : ‖rightEdgeMode L v w‖ ^ 2 = ‖leftEdgeMode L v w‖ ^ 2 := by
    rw [finite_norm_sq_eq, norm_sq_leftEdgeMode_sum]
    have hsum : (∑ n : Fin L, (‖rightEdgeMode L v w (n, 0)‖ ^ 2 + ‖rightEdgeMode L v w (n, 1)‖ ^ 2)) =
        ∑ n : Fin L, ((‖v‖ / ‖w‖) ^ 2) ^ (L - 1 - n.val) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [rightEdgeMode_A, rightEdgeMode_B, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        zero_add, norm_pow, norm_div, norm_neg, norm_star, ← pow_mul, mul_comm (L - 1 - n.val) 2,
        pow_mul]
    rw [hsum]
    refine Finset.sum_bij (fun (n : Fin L) _ => L - 1 - n.val) ?_ ?_ ?_ ?_
    · intro n _; exact Finset.mem_range.2 (by omega)
    · intro n₁ _ n₂ _ heq; ext; omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨⟨L - 1 - k, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro n _; rfl
  nlinarith [norm_nonneg (rightEdgeMode L v w), norm_nonneg (leftEdgeMode L v w)]

/-- Exact action of $H_L$ on the truncated left edge mode: vanishes everywhere except at the
right boundary site $(L - 1, B)$. -/
lemma finiteSSHOp_leftEdgeMode_A (L : ℕ) (v w : ℂ) (n : Fin L) :
    finiteSSHOp L v w (leftEdgeMode L v w) (n, 0) = 0 := by
  simp

lemma finiteSSHOp_leftEdgeMode_B (L : ℕ) {v w : ℂ} (hw : w ≠ 0) (n : Fin L) :
    finiteSSHOp L v w (leftEdgeMode L v w) (n, 1) =
      if n.val + 1 < L then 0 else star v * (-(star v) / w) ^ (L - 1) := by
  rw [finiteSSHOp_apply_B]
  split_ifs with h
  · simp only [leftEdgeMode_A, pow_succ]
    field_simp [hw]
    ring
  · have hn : n.val = L - 1 := by omega
    simp [leftEdgeMode_A, hn]

/-- Exact residual norm $\|H_L \psi_L\| = |w| \cdot |v/w|^L$. -/
theorem norm_apply_leftEdgeMode {L : ℕ} (hL : 0 < L) {v w : ℂ} (hw : w ≠ 0) :
    ‖finiteSSHOp L v w (leftEdgeMode L v w)‖ = ‖w‖ * (‖v‖ / ‖w‖) ^ L := by
  have hsq : ‖finiteSSHOp L v w (leftEdgeMode L v w)‖ ^ 2 = (‖w‖ * (‖v‖ / ‖w‖) ^ L) ^ 2 := by
    rw [finite_norm_sq_eq]
    have hterm : ∀ n : Fin L,
        ‖finiteSSHOp L v w (leftEdgeMode L v w) (n, 0)‖ ^ 2 +
          ‖finiteSSHOp L v w (leftEdgeMode L v w) (n, 1)‖ ^ 2 =
        if n = ⟨L - 1, by omega⟩ then ‖star v * (-(star v) / w) ^ (L - 1)‖ ^ 2 else 0 := by
      intro n
      rw [finiteSSHOp_leftEdgeMode_A, finiteSSHOp_leftEdgeMode_B L hw, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), zero_add]
      by_cases h : n.val + 1 < L
      · have hne : n ≠ ⟨L - 1, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp at this; omega
        simp only [h, hne, ↓reduceIte, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
      · have heq : n = ⟨L - 1, by omega⟩ := by ext; dsimp; omega
        simp only [h, ↓reduceIte]
        simp only [heq, ↓reduceIte]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hL_eq : L = (L - 1) + 1 := by omega
    have hwnz : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    have hpow : ‖w‖ * (‖v‖ / ‖w‖) ^ L = ‖v‖ * (‖v‖ / ‖w‖) ^ (L - 1) := by
      conv_lhs => rw [hL_eq, pow_succ]
      field_simp [hwnz]
    rw [hpow, norm_mul, norm_pow, norm_div, norm_neg, norm_star]
  have hrhs_nn : 0 ≤ ‖w‖ * (‖v‖ / ‖w‖) ^ L := by positivity
  nlinarith [norm_nonneg (finiteSSHOp L v w (leftEdgeMode L v w))]

/-- Normalized left edge mode $|\hat\psi_L\rangle = |\psi_L\rangle / \|\psi_L\|$. -/
def normLeftEdgeMode {L : ℕ} (_hL : 0 < L) (v w : ℂ) : FiniteSSHSpace L :=
  ((‖leftEdgeMode L v w‖ : ℂ)⁻¹) • leftEdgeMode L v w

/-- Normalized right edge mode $|\hat\psi_R\rangle = |\psi_R\rangle / \|\psi_R\|$. -/
def normRightEdgeMode {L : ℕ} (_hL : 0 < L) (v w : ℂ) : FiniteSSHSpace L :=
  ((‖rightEdgeMode L v w‖ : ℂ)⁻¹) • rightEdgeMode L v w

lemma norm_normLeftEdgeMode {L : ℕ} (hL : 0 < L) (v w : ℂ) :
    ‖normLeftEdgeMode hL v w‖ = 1 := by
  have hpos : 0 < ‖leftEdgeMode L v w‖ := norm_pos_iff.2 (leftEdgeMode_ne_zero hL v w)
  rw [normLeftEdgeMode, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    inv_mul_cancel₀ hpos.ne']

lemma norm_apply_normLeftEdgeMode_le {L : ℕ} (hL : 0 < L) {v w : ℂ} (hw : w ≠ 0) :
    ‖finiteSSHOp L v w (normLeftEdgeMode hL v w)‖ ≤ ‖w‖ * (‖v‖ / ‖w‖) ^ L := by
  have hge1 : 1 ≤ ‖leftEdgeMode L v w‖ := by
    have hsq := norm_sq_leftEdgeMode_ge_one hL v w
    nlinarith [norm_nonneg (leftEdgeMode L v w)]
  have hpos : 0 < ‖leftEdgeMode L v w‖ := lt_of_lt_of_le zero_lt_one hge1
  rw [normLeftEdgeMode, map_smul, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hpos.le, norm_apply_leftEdgeMode hL hw]
  have hinv_le : ‖leftEdgeMode L v w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
  have hnn : 0 ≤ ‖w‖ * (‖v‖ / ‖w‖) ^ L := by positivity
  calc ‖leftEdgeMode L v w‖⁻¹ * (‖w‖ * (‖v‖ / ‖w‖) ^ L)
      ≤ 1 * (‖w‖ * (‖v‖ / ‖w‖) ^ L) := mul_le_mul_of_nonneg_right hinv_le hnn
    _ = ‖w‖ * (‖v‖ / ‖w‖) ^ L := one_mul _

/-- Exact hybridization matrix element between the truncated left and right edge modes:
$\langle \psi_R, H_L \psi_L \rangle = \overline{v} (-\overline{v}/w)^{L-1}$. -/
theorem inner_right_apply_left {L : ℕ} (hL : 0 < L) {v w : ℂ} (hw : w ≠ 0) :
    ⟪rightEdgeMode L v w, finiteSSHOp L v w (leftEdgeMode L v w)⟫_ℂ =
      star v * (-(star v) / w) ^ (L - 1) := by
  rw [finite_inner_eq]
  have hterm : ∀ n : Fin L,
      star (rightEdgeMode L v w (n, 0)) * finiteSSHOp L v w (leftEdgeMode L v w) (n, 0) +
        star (rightEdgeMode L v w (n, 1)) * finiteSSHOp L v w (leftEdgeMode L v w) (n, 1) =
      if n = ⟨L - 1, by omega⟩ then star v * (-(star v) / w) ^ (L - 1) else 0 := by
    intro n
    rw [rightEdgeMode_A, finiteSSHOp_leftEdgeMode_A, finiteSSHOp_leftEdgeMode_B L hw,
      rightEdgeMode_B, star_zero, mul_zero, zero_add]
    by_cases h : n.val + 1 < L
    · have hne : n ≠ ⟨L - 1, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      simp only [h, hne, ↓reduceIte, mul_zero]
    · have heq : n = ⟨L - 1, by omega⟩ := by ext; dsimp; omega
      have hsub : L - 1 - n.val = 0 := by omega
      simp only [h, hsub, ↓reduceIte, pow_zero, star_one, one_mul]
      simp only [heq, ↓reduceIte]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact magnitude of the normalized hybridization coupling
$|\langle \hat\psi_R, H_L \hat\psi_L \rangle| = \frac{|w|(1 - |v/w|^2)}{1 - |v/w|^{2L}} |v/w|^L$. -/
theorem norm_hybridization_coupling {L : ℕ} (hL : 0 < L) {v w : ℂ} (h : ‖v‖ < ‖w‖) :
    ‖⟪normRightEdgeMode hL v w, finiteSSHOp L v w (normLeftEdgeMode hL v w)⟫_ℂ‖ =
      ‖w‖ * (1 - (‖v‖ / ‖w‖) ^ 2) / (1 - (‖v‖ / ‖w‖) ^ (2 * L)) * (‖v‖ / ‖w‖) ^ L := by
  have hwpos : 0 < ‖w‖ := (norm_nonneg v).trans_lt h
  have hw : w ≠ 0 := norm_pos_iff.1 hwpos
  have hnorm_pos : 0 < ‖leftEdgeMode L v w‖ := norm_pos_iff.2 (leftEdgeMode_ne_zero hL v w)
  rw [normRightEdgeMode, normLeftEdgeMode, norm_rightEdgeMode_eq_left, map_smul,
    inner_smul_left, inner_smul_right, inner_right_apply_left hL hw]
  simp only [norm_mul, Complex.norm_conj, norm_star, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hnorm_pos.le, norm_pow, norm_div, norm_neg]
  have hsq := norm_sq_leftEdgeMode_eq L h
  have hL_eq : L = (L - 1) + 1 := by omega
  have hrlt : ‖v‖ / ‖w‖ < 1 := (div_lt_one hwpos).2 h
  have hrnn : 0 ≤ ‖v‖ / ‖w‖ := div_nonneg (norm_nonneg v) hwpos.le
  have hden1 : 1 - (‖v‖ / ‖w‖) ^ 2 ≠ 0 := by nlinarith
  have hden2 : 1 - (‖v‖ / ‖w‖) ^ (2 * L) ≠ 0 := by
    have h2L : 0 < 2 * L := by omega
    have hpow_lt : (‖v‖ / ‖w‖) ^ (2 * L) < 1 := pow_lt_one₀ hrnn hrlt h2L.ne'
    linarith
  have hpow : ‖w‖ * (‖v‖ / ‖w‖) ^ L = ‖v‖ * (‖v‖ / ‖w‖) ^ (L - 1) := by
    conv_lhs => rw [hL_eq, pow_succ]
    field_simp [hwpos.ne']
  have hmul_inv : ‖leftEdgeMode L v w‖⁻¹ * (‖leftEdgeMode L v w‖⁻¹ * (‖v‖ * (‖v‖ / ‖w‖) ^ (L - 1))) =
      (‖leftEdgeMode L v w‖ ^ 2)⁻¹ * (‖v‖ * (‖v‖ / ‖w‖) ^ (L - 1)) := by
    ring
  rw [hmul_inv, hsq]
  have hrhs : ‖w‖ * (1 - (‖v‖ / ‖w‖) ^ 2) / (1 - (‖v‖ / ‖w‖) ^ (2 * L)) * (‖v‖ / ‖w‖) ^ L =
      (1 - (‖v‖ / ‖w‖) ^ 2) / (1 - (‖v‖ / ‖w‖) ^ (2 * L)) * (‖w‖ * (‖v‖ / ‖w‖) ^ L) := by
    ring
  rw [hrhs, hpow, inv_div]

/-! ### Spectral-Theorem Bound: Exponentially Small Hybridized Eigenpair $0 < E_0 \le |w| e^{-L/\xi}$ -/

/-- General spectral-theorem residual bound: for any symmetric operator $T$ on a
finite-dimensional inner product space and any unit vector $\psi$, there exists an exact
real eigenvalue $\lambda$ of $T$ with $|\lambda| \le \|T \psi\|$ and a nonzero eigenvector. -/
private lemma exists_eigenvalue_le_residual {L : ℕ}
    (T : FiniteSSHSpace L →ₗ[ℂ] FiniteSSHSpace L) (hT : T.IsSymmetric)
    (ψ : FiniteSSHSpace L) (hψ : ‖ψ‖ = 1) :
    ∃ (E : ℝ) (φ : FiniteSSHSpace L),
      φ ≠ 0 ∧ T φ = (E : ℂ) • φ ∧ |E| ≤ ‖T ψ‖ := by
  have hn : Module.finrank ℂ (FiniteSSHSpace L) = 2 * L := finiteSSHSpace_finrank L
  let b := hT.eigenvectorBasis hn
  let μ := hT.eigenvalues hn
  have hparseval_ψ : ∑ i : Fin (2 * L), ‖b.repr ψ i‖ ^ 2 = 1 := by
    have h1 : ‖b.repr ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by rw [b.repr.norm_map]
    rw [EuclideanSpace.norm_sq_eq] at h1
    rw [hψ, one_pow] at h1
    exact h1
  have hparseval_Tψ : ∑ i : Fin (2 * L), (μ i) ^ 2 * ‖b.repr ψ i‖ ^ 2 = ‖T ψ‖ ^ 2 := by
    have h1 : ‖b.repr (T ψ)‖ ^ 2 = ‖T ψ‖ ^ 2 := by rw [b.repr.norm_map]
    rw [EuclideanSpace.norm_sq_eq] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (hT.eigenvalues hn i) ^ 2 * ‖(hT.eigenvectorBasis hn).repr ψ i‖ ^ 2 =
      ‖(hT.eigenvectorBasis hn).repr (T ψ) i‖ ^ 2
    rw [hT.eigenvectorBasis_apply_self_apply hn ψ i, norm_mul, mul_pow,
      RCLike.norm_ofReal, sq_abs]
  have hex : ∃ i : Fin (2 * L), |μ i| ≤ ‖T ψ‖ := by
    by_contra hall
    push Not at hall
    have hgt_sq : ∀ i : Fin (2 * L), ‖T ψ‖ ^ 2 < (μ i) ^ 2 := fun i => by
      have hi := hall i
      have hsq_abs : ‖T ψ‖ ^ 2 < |μ i| ^ 2 := by nlinarith [norm_nonneg (T ψ)]
      rwa [sq_abs] at hsq_abs
    have hex_pos : ∃ i₀ : Fin (2 * L), 0 < ‖b.repr ψ i₀‖ ^ 2 := by
      by_contra hnone
      push Not at hnone
      have hzero : ∑ i : Fin (2 * L), ‖b.repr ψ i‖ ^ 2 = 0 :=
        Finset.sum_eq_zero (fun i _ => le_antisymm (hnone i) (sq_nonneg _))
      linarith
    rcases hex_pos with ⟨i₀, hi₀⟩
    have hlt : ∑ i : Fin (2 * L), ‖T ψ‖ ^ 2 * ‖b.repr ψ i‖ ^ 2 <
        ∑ i : Fin (2 * L), (μ i) ^ 2 * ‖b.repr ψ i‖ ^ 2 := by
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · exact mul_le_mul_of_nonneg_right (hgt_sq i).le (sq_nonneg _)
      · exact mul_lt_mul_of_pos_right (hgt_sq i₀) hi₀
    rw [← Finset.mul_sum, hparseval_ψ, mul_one, hparseval_Tψ] at hlt
    exact lt_irrefl _ hlt
  rcases hex with ⟨i, hi⟩
  refine ⟨μ i, b i, b.orthonormal.ne_zero i, hT.apply_eigenvectorBasis hn i, hi⟩

/-- **Finite-Chain Exponential Edge-State Hybridization**:
For every finite open SSH chain of length $L \ge 1$ in the topological phase $0 < |v| < |w|$,
the Hamiltonian $H_L(v, w)$ possesses an exact pair of nonzero chiral-partner eigenstates
$\phi_+, \phi_- = \Gamma_L \phi_+$ with strictly nonzero symmetric energies $\pm E_0$ satisfying
$$0 < E_0 \le |w| \left|\frac{v}{w}\right|^L = |w|\, e^{-L/\xi}, \qquad \xi = \frac{1}{\ln(|w|/|v|)}.$$ -/
theorem exists_hybridized_eigenpair_exp_small {L : ℕ} (hL : 0 < L) {v w : ℂ}
    (hv : v ≠ 0) (hlt : ‖v‖ < ‖w‖) :
    ∃ (E₀ : ℝ) (φ_plus φ_minus : FiniteSSHSpace L),
      0 < E₀ ∧
      E₀ ≤ ‖w‖ * Real.exp (-(L : ℝ) / localizationLength v w) ∧
      φ_plus ≠ 0 ∧ φ_minus ≠ 0 ∧
      φ_minus = finiteChiralOp L φ_plus ∧
      ⟪φ_plus, φ_minus⟫_ℂ = 0 ∧
      finiteSSHOp L v w φ_plus = (E₀ : ℂ) • φ_plus ∧
      finiteSSHOp L v w φ_minus = (-(E₀ : ℂ)) • φ_minus := by
  have hwpos : 0 < ‖w‖ := (norm_nonneg v).trans_lt hlt
  have hw : w ≠ 0 := norm_pos_iff.1 hwpos
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨E, φ, hφ_ne, hφ_eig, hE_le⟩ :=
    exists_eigenvalue_le_residual (finiteSSHOp L v w) (finiteSSHOp_isSymmetric L v w)
      (normLeftEdgeMode hL v w) (norm_normLeftEdgeMode hL v w)
  have hE_ne : E ≠ 0 := by
    intro hE0
    rw [hE0, Complex.ofReal_zero, zero_smul] at hφ_eig
    have hmem : φ ∈ LinearMap.ker (finiteSSHOp L v w) := hφ_eig
    rw [finite_ker_eq_bot_of_v_ne_zero L hv, Submodule.mem_bot] at hmem
    exact hφ_ne hmem
  have hres_le : ‖finiteSSHOp L v w (normLeftEdgeMode hL v w)‖ ≤
      ‖w‖ * Real.exp (-(L : ℝ) / localizationLength v w) := by
    have hexp_eq : (‖v‖ / ‖w‖) ^ L = Real.exp (-(L : ℝ) / localizationLength v w) := by
      rw [localizationLength, div_inv_eq_mul]
      have hlog : -(L : ℝ) * Real.log (‖w‖ / ‖v‖) = Real.log ((‖v‖ / ‖w‖) ^ L) := by
        rw [Real.log_pow, Real.log_div hwpos.ne' hvpos.ne', Real.log_div hvpos.ne' hwpos.ne']
        ring
      rw [hlog, Real.exp_log (pow_pos (div_pos hvpos hwpos) L)]
    rw [← hexp_eq]
    exact norm_apply_normLeftEdgeMode_le hL hw
  have hE_abs_le : |E| ≤ ‖w‖ * Real.exp (-(L : ℝ) / localizationLength v w) :=
    hE_le.trans hres_le
  have hortho : ∀ {a b : FiniteSSHSpace L} {lam : ℝ}, lam ≠ 0 →
      finiteSSHOp L v w a = (lam : ℂ) • a →
      finiteSSHOp L v w b = (-(lam : ℂ)) • b →
      ⟪a, b⟫_ℂ = 0 := by
    intro a b lam hlam ha hb
    have hsym := finiteSSHOp_isSymmetric L v w a b
    rw [ha, hb, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsym
    have h2 : (2 * (lam : ℂ)) * ⟪a, b⟫_ℂ = 0 := by linear_combination hsym
    have h2lam : (2 * (lam : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 hlam)
    exact (mul_eq_zero.1 h2).resolve_left h2lam
  rcases lt_or_gt_of_ne hE_ne with hE_neg | hE_pos
  · have hpos : 0 < -E := neg_pos.2 hE_neg
    have hle : -E ≤ ‖w‖ * Real.exp (-(L : ℝ) / localizationLength v w) := by
      rwa [abs_of_neg hE_neg] at hE_abs_le
    have hplus_eig : finiteSSHOp L v w (finiteChiralOp L φ) = ((-E : ℝ) : ℂ) • finiteChiralOp L φ := by
      have := finite_spectral_symmetry L v w hφ_eig
      simpa using this
    have hminus_eig : finiteSSHOp L v w (finiteChiralOp L (finiteChiralOp L φ)) =
        (-((-E : ℝ) : ℂ)) • finiteChiralOp L (finiteChiralOp L φ) := by
      simpa using hφ_eig
    exact ⟨-E, finiteChiralOp L φ, finiteChiralOp L (finiteChiralOp L φ), hpos, hle,
      finiteChiralOp_ne_zero hφ_ne, by simpa using hφ_ne, rfl,
      hortho hpos.ne' hplus_eig hminus_eig, hplus_eig, hminus_eig⟩
  · have hle : E ≤ ‖w‖ * Real.exp (-(L : ℝ) / localizationLength v w) := by
      rwa [abs_of_pos hE_pos] at hE_abs_le
    have hminus_eig : finiteSSHOp L v w (finiteChiralOp L φ) = (-(E : ℂ)) • finiteChiralOp L φ :=
      finite_spectral_symmetry L v w hφ_eig
    exact ⟨E, φ, finiteChiralOp L φ, hE_pos, hle, hφ_ne, finiteChiralOp_ne_zero hφ_ne, rfl,
      hortho hE_pos.ne' hφ_eig hminus_eig, hφ_eig, hminus_eig⟩

/-! ### Uniform Trivial-Phase Gap on Every Finite Chain ($|v| > |w|$) -/

/-- Decomposition of $H_L$ into intracell hopping $V_L$ (exact norm $|v|\|\psi\|$) and
intercell hopping $W_L$ (norm $\le |w|\|\psi\|$), yielding the uniform lower bound
$(|v| - |w|)\|\psi\| \le \|H_L \psi\|$ in the trivial phase $|v| > |w|$. -/
theorem finite_trivial_norm_ge (L : ℕ) {v w : ℂ} (ψ : FiniteSSHSpace L) :
    (‖v‖ - ‖w‖) * ‖ψ‖ ≤ ‖finiteSSHOp L v w ψ‖ := by
  let Vψ : FiniteSSHSpace L := WithLp.toLp 2 fun p =>
    match p.2 with
    | ⟨0, _⟩ => v * ψ (p.1, 1)
    | ⟨1, _⟩ => star v * ψ (p.1, 0)
  let Wψ : FiniteSSHSpace L := WithLp.toLp 2 fun p =>
    match p.2 with
    | ⟨0, _⟩ => if h : 0 < p.1.val then star w * ψ (⟨p.1.val - 1, by omega⟩, 1) else 0
    | ⟨1, _⟩ => if h : p.1.val + 1 < L then w * ψ (⟨p.1.val + 1, h⟩, 0) else 0
  have hdecomp : finiteSSHOp L v w ψ = Vψ + Wψ := by
    ext ⟨n, s⟩; fin_cases s <;> rfl
  have hnormV : ‖Vψ‖ = ‖v‖ * ‖ψ‖ := by
    have hsq : ‖Vψ‖ ^ 2 = (‖v‖ * ‖ψ‖) ^ 2 := by
      rw [mul_pow, finite_norm_sq_eq, finite_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      change ‖v * ψ (n, 1)‖ ^ 2 + ‖star v * ψ (n, 0)‖ ^ 2 = _
      simp only [norm_mul, norm_star, mul_pow]
      ring
    nlinarith [norm_nonneg Vψ, mul_nonneg (norm_nonneg v) (norm_nonneg ψ)]
  have hnormW : ‖Wψ‖ ≤ ‖w‖ * ‖ψ‖ := by
    have hsq : ‖Wψ‖ ^ 2 ≤ (‖w‖ * ‖ψ‖) ^ 2 := by
      rw [mul_pow, finite_norm_sq_eq, finite_norm_sq_eq, Finset.mul_sum, Finset.sum_add_distrib]
      have hA_le : (∑ n : Fin L, ‖Wψ (n, 0)‖ ^ 2) ≤ ∑ n : Fin L, ‖w‖ ^ 2 * ‖ψ (n, 1)‖ ^ 2 := by
        have hstep : (∑ n : Fin L, ‖Wψ (n, 0)‖ ^ 2) =
            ∑ n : Fin L, if h : 0 < n.val then ‖w‖ ^ 2 * ‖ψ (⟨n.val - 1, by omega⟩, 1)‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          change ‖if h : 0 < n.val then star w * ψ (⟨n.val - 1, by omega⟩, 1) else 0‖ ^ 2 = _
          split_ifs <;> simp [mul_pow]
        rw [hstep, sum_dite_shift L (fun m _ => ‖w‖ ^ 2 * ‖ψ (m, 1)‖ ^ 2)]
        refine Finset.sum_le_sum fun m _ => ?_
        split_ifs
        · exact le_rfl
        · positivity
      have hB_le : (∑ n : Fin L, ‖Wψ (n, 1)‖ ^ 2) ≤ ∑ n : Fin L, ‖w‖ ^ 2 * ‖ψ (n, 0)‖ ^ 2 := by
        have hstep : (∑ n : Fin L, ‖Wψ (n, 1)‖ ^ 2) =
            ∑ n : Fin L, if h : n.val + 1 < L then ‖w‖ ^ 2 * ‖ψ (⟨n.val + 1, h⟩, 0)‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          change ‖if h : n.val + 1 < L then w * ψ (⟨n.val + 1, h⟩, 0) else 0‖ ^ 2 = _
          split_ifs <;> simp [mul_pow]
        rw [hstep, ← sum_dite_shift L (fun _ n => ‖w‖ ^ 2 * ‖ψ (n, 0)‖ ^ 2)]
        refine Finset.sum_le_sum fun n _ => ?_
        split_ifs
        · exact le_rfl
        · positivity
      calc (∑ n : Fin L, ‖Wψ (n, 0)‖ ^ 2) + (∑ n : Fin L, ‖Wψ (n, 1)‖ ^ 2)
          ≤ (∑ n : Fin L, ‖w‖ ^ 2 * ‖ψ (n, 1)‖ ^ 2) + (∑ n : Fin L, ‖w‖ ^ 2 * ‖ψ (n, 0)‖ ^ 2) :=
            add_le_add hA_le hB_le
        _ = ∑ n : Fin L, ‖w‖ ^ 2 * (‖ψ (n, 0)‖ ^ 2 + ‖ψ (n, 1)‖ ^ 2) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun n _ => ?_; ring
    nlinarith [norm_nonneg Wψ, mul_nonneg (norm_nonneg w) (norm_nonneg ψ)]
  have hrev : ‖Vψ‖ - ‖Wψ‖ ≤ ‖Vψ + Wψ‖ := by
    have htri := norm_sub_norm_le Vψ (-Wψ)
    simpa [norm_neg] using htri
  rw [hdecomp]
  linarith [hrev, hnormV, hnormW]

/-- **Trivial-Phase Finite-Chain Spectral Gap**: For $|v| > |w|$, every eigenvalue $E$ of the
finite open chain $H_L$ (of arbitrary length $L$) satisfies $|E| \ge |v| - |w| > 0$. In
particular, no mid-gap edge states exist in the trivial phase. -/
theorem finite_trivial_spectral_gap (L : ℕ) {v w : ℂ}
    {E : ℂ} {ψ : FiniteSSHSpace L} (hψ : ψ ≠ 0) (heig : finiteSSHOp L v w ψ = E • ψ) :
    ‖v‖ - ‖w‖ ≤ ‖E‖ := by
  have hle := finite_trivial_norm_ge L (v := v) (w := w) ψ
  rw [heig, norm_smul] at hle
  exact le_of_mul_le_mul_right hle (norm_pos_iff.2 hψ)

end SSHBulkBoundary

end
