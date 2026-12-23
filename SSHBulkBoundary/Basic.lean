import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic

/-!
# Milestone 1: 1D SSH Tight-Binding Model & Chiral Symmetry

This file defines:
* The single-particle Hilbert space `SSHSpace := lp (fun _ : ℕ => EuclideanSpace ℂ (Fin 2)) 2`
  modeling a half-infinite dimerized chain with sublattices `A` (`0`) and `B` (`1`).
* The Pauli matrices `pauliX`, `pauliY`, `pauliZ` and their algebraic identities.
* The half-infinite SSH tight-binding Hamiltonian `disorderedHamiltonian` (for arbitrary bounded
  site-dependent hoppings `v_n, w_n : ℂ`) and its uniform specialization `sshHamiltonian v w`.
* Self-adjointness (`disorderedHamiltonian_isSymmetric`) and boundedness.
* The chiral symmetry operator `chiralOp` ($\Gamma = I \otimes \sigma_z$), anticommutation
  $\Gamma H \Gamma = -H$, and spectral symmetry ($E \leftrightarrow -E$).
-/

noncomputable section

open scoped InnerProductSpace ENNReal Matrix

namespace SSHBulkBoundary

/-! ### Unit-cell Hilbert space $\mathbb{C}^2$ -/

/-- The 2-dimensional internal (sublattice `A`/`B`) Hilbert space of a single unit cell. -/
abbrev CellVec := EuclideanSpace ℂ (Fin 2)

/-- Construct a unit-cell state vector from sublattice `A` and `B` amplitudes. -/
def cellVec (a b : ℂ) : CellVec := WithLp.toLp 2 ![a, b]

@[simp] lemma cellVec_zero (a b : ℂ) : cellVec a b 0 = a := rfl
@[simp] lemma cellVec_one (a b : ℂ) : cellVec a b 1 = b := rfl

lemma cellVec_ext {x y : CellVec} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma norm_sq_cellVec_eq (x : CellVec) : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

@[simp] lemma norm_sq_cellVec (a b : ℂ) : ‖cellVec a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [norm_sq_cellVec_eq]
  simp

lemma inner_cellVec_eq (x y : CellVec) :
    ⟪x, y⟫_ℂ = star (x 0) * y 0 + star (x 1) * y 1 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_two, mul_comm]

/-! ### Half-infinite chain Hilbert space $\ell^2(\mathbb{N}, \mathbb{C}^2)$ -/

/-- The single-particle Hilbert space $\ell^2(\mathbb{N}, \mathbb{C}^2)$ of the half-infinite
SSH chain. -/
abbrev SSHSpace := lp (fun _ : ℕ => CellVec) 2

/-- Sublattice `A` amplitude at unit cell `n`. -/
def ampA (ψ : SSHSpace) (n : ℕ) : ℂ := ψ n 0

/-- Sublattice `B` amplitude at unit cell `n`. -/
def ampB (ψ : SSHSpace) (n : ℕ) : ℂ := ψ n 1

@[simp] lemma ampA_zero (n : ℕ) : ampA 0 n = 0 := rfl
@[simp] lemma ampB_zero (n : ℕ) : ampB 0 n = 0 := rfl
@[simp] lemma ampA_add (φ ψ : SSHSpace) (n : ℕ) : ampA (φ + ψ) n = ampA φ n + ampA ψ n := rfl
@[simp] lemma ampB_add (φ ψ : SSHSpace) (n : ℕ) : ampB (φ + ψ) n = ampB φ n + ampB ψ n := rfl
@[simp] lemma ampA_smul (c : ℂ) (ψ : SSHSpace) (n : ℕ) : ampA (c • ψ) n = c * ampA ψ n := rfl
@[simp] lemma ampB_smul (c : ℂ) (ψ : SSHSpace) (n : ℕ) : ampB (c • ψ) n = c * ampB ψ n := rfl
@[simp] lemma ampA_neg (ψ : SSHSpace) (n : ℕ) : ampA (-ψ) n = -ampA ψ n := rfl
@[simp] lemma ampB_neg (ψ : SSHSpace) (n : ℕ) : ampB (-ψ) n = -ampB ψ n := rfl

lemma ssh_ext {φ ψ : SSHSpace} (hA : ∀ n, ampA φ n = ampA ψ n) (hB : ∀ n, ampB φ n = ampB ψ n) :
    φ = ψ := by
  ext n i
  fin_cases i
  · exact hA n
  · exact hB n

lemma summable_norm_sq_site (ψ : SSHSpace) : Summable (fun n => ‖ψ n‖ ^ 2) := by
  have h := lp.memℓp ψ
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at h
  simpa using h

lemma summable_norm_sq_ampA (ψ : SSHSpace) : Summable (fun n => ‖ampA ψ n‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) (summable_norm_sq_site ψ)
  rw [norm_sq_cellVec_eq]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma summable_norm_sq_ampB (ψ : SSHSpace) : Summable (fun n => ‖ampB ψ n‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) (summable_norm_sq_site ψ)
  rw [norm_sq_cellVec_eq]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma norm_sq_eq_tsum_site (ψ : SSHSpace) : ‖ψ‖ ^ 2 = ∑' n, ‖ψ n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ψ
  simpa using h

lemma norm_sq_eq_tsum (ψ : SSHSpace) :
    ‖ψ‖ ^ 2 = ∑' n, (‖ampA ψ n‖ ^ 2 + ‖ampB ψ n‖ ^ 2) := by
  rw [norm_sq_eq_tsum_site]
  congr 1 with n
  exact norm_sq_cellVec_eq (ψ n)

lemma ampA_norm_le (ψ : SSHSpace) (n : ℕ) : ‖ampA ψ n‖ ≤ ‖ψ‖ := by
  have h1 : ‖ampA ψ n‖ ≤ ‖ψ n‖ := by
    have hsq : ‖ampA ψ n‖ ^ 2 ≤ ‖ψ n‖ ^ 2 := by
      rw [norm_sq_cellVec_eq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    nlinarith [norm_nonneg (ampA ψ n), norm_nonneg (ψ n)]
  exact h1.trans (lp.norm_apply_le_norm (by norm_num) ψ n)

lemma ampB_norm_le (ψ : SSHSpace) (n : ℕ) : ‖ampB ψ n‖ ≤ ‖ψ‖ := by
  have h1 : ‖ampB ψ n‖ ≤ ‖ψ n‖ := by
    have hsq : ‖ampB ψ n‖ ^ 2 ≤ ‖ψ n‖ ^ 2 := by
      rw [norm_sq_cellVec_eq]
      exact le_add_of_nonneg_left (sq_nonneg _)
    nlinarith [norm_nonneg (ampB ψ n), norm_nonneg (ψ n)]
  exact h1.trans (lp.norm_apply_le_norm (by norm_num) ψ n)

lemma tendsto_ampA_zero (ψ : SSHSpace) :
    Filter.Tendsto (fun n => ‖ampA ψ n‖) Filter.atTop (nhds 0) := by
  have h := (summable_norm_sq_ampA ψ).tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr (fun n => ?_)
  simp [Real.sqrt_sq (norm_nonneg _)]

lemma tendsto_ampB_zero (ψ : SSHSpace) :
    Filter.Tendsto (fun n => ‖ampB ψ n‖) Filter.atTop (nhds 0) := by
  have h := (summable_norm_sq_ampB ψ).tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr (fun n => ?_)
  simp [Real.sqrt_sq (norm_nonneg _)]

/-! ### Pauli Matrices -/

/-- Pauli matrix $\sigma_x = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli matrix $\sigma_y = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Pauli matrix $\sigma_z = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

lemma pauliX_sq : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliY_sq : pauliY * pauliY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliZ_mul_pauliX_mul_pauliZ : pauliZ * pauliX * pauliZ = -pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliZ_mul_pauliY_mul_pauliZ : pauliZ * pauliY * pauliZ = -pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliX_conjTranspose : pauliXᴴ = pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX]

lemma pauliY_conjTranspose : pauliYᴴ = pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY]

lemma pauliZ_conjTranspose : pauliZᴴ = pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ]

/-! ### Bounded Hopping Parameters & Half-Infinite SSH Hamiltonian -/

/-- Bounded site-dependent intracell (`v`) and intercell (`w`) hopping amplitudes for a
(possibly disordered) 1D SSH chain. -/
structure BoundedHoppings where
  v : ℕ → ℂ
  w : ℕ → ℂ
  boundV : ℝ
  boundW : ℝ
  boundV_nonneg : 0 ≤ boundV
  boundW_nonneg : 0 ≤ boundW
  norm_v_le : ∀ n, ‖v n‖ ≤ boundV
  norm_w_le : ∀ n, ‖w n‖ ≤ boundW

/-- Uniform (translation-invariant) hopping amplitudes `v_n = v`, `w_n = w`. -/
def uniformHoppings (v w : ℂ) : BoundedHoppings where
  v := fun _ => v
  w := fun _ => w
  boundV := ‖v‖
  boundW := ‖w‖
  boundV_nonneg := norm_nonneg v
  boundW_nonneg := norm_nonneg w
  norm_v_le := fun _ => le_rfl
  norm_w_le := fun _ => le_rfl

/-- Raw site-wise action of the half-infinite SSH Hamiltonian. -/
def sshAction (h : BoundedHoppings) (ψ : SSHSpace) (n : ℕ) : CellVec :=
  cellVec
    (h.v n * ampB ψ n + match n with | 0 => 0 | k + 1 => star (h.w k) * ampB ψ k)
    (star (h.v n) * ampA ψ n + h.w n * ampA ψ (n + 1))

private lemma norm_add_sq_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : 0 ≤ (‖a‖ - ‖b‖) ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]

private lemma prev_norm_sq_le (h : BoundedHoppings) (ψ : SSHSpace) (n : ℕ) :
    ‖(match n with | 0 => (0 : ℂ) | k + 1 => star (h.w k) * ampB ψ k)‖ ^ 2 ≤
      h.boundW ^ 2 * (match n with | 0 => (0 : ℝ) | k + 1 => ‖ampB ψ k‖ ^ 2) := by
  cases n with
  | zero => simp
  | succ k =>
    simp only [norm_mul, norm_star, mul_pow]
    have hw : ‖h.w k‖ ^ 2 ≤ h.boundW ^ 2 := by
      nlinarith [h.norm_w_le k, norm_nonneg (h.w k), h.boundW_nonneg]
    exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)

private lemma sshAction_site_norm_sq_le (h : BoundedHoppings) (ψ : SSHSpace) (n : ℕ) :
    ‖sshAction h ψ n‖ ^ 2 ≤
      2 * h.boundV ^ 2 * ‖ψ n‖ ^ 2 +
      2 * h.boundW ^ 2 * ((match n with | 0 => (0 : ℝ) | k + 1 => ‖ampB ψ k‖ ^ 2) +
        ‖ampA ψ (n + 1)‖ ^ 2) := by
  rw [sshAction.eq_def, norm_sq_cellVec, norm_sq_cellVec_eq]
  have hA := norm_add_sq_le (h.v n * ampB ψ n)
    (match n with | 0 => 0 | k + 1 => star (h.w k) * ampB ψ k)
  have hB := norm_add_sq_le (star (h.v n) * ampA ψ n) (h.w n * ampA ψ (n + 1))
  have hv : ‖h.v n‖ ^ 2 ≤ h.boundV ^ 2 := by
    nlinarith [h.norm_v_le n, norm_nonneg (h.v n), h.boundV_nonneg]
  have hvn : ‖h.v n * ampB ψ n‖ ^ 2 ≤ h.boundV ^ 2 * ‖ampB ψ n‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right hv (sq_nonneg _)
  have hvns : ‖star (h.v n) * ampA ψ n‖ ^ 2 ≤ h.boundV ^ 2 * ‖ampA ψ n‖ ^ 2 := by
    rw [norm_mul, norm_star, mul_pow]
    exact mul_le_mul_of_nonneg_right hv (sq_nonneg _)
  have hw1 : ‖h.w n * ampA ψ (n + 1)‖ ^ 2 ≤ h.boundW ^ 2 * ‖ampA ψ (n + 1)‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    have hw : ‖h.w n‖ ^ 2 ≤ h.boundW ^ 2 := by
      nlinarith [h.norm_w_le n, norm_nonneg (h.w n), h.boundW_nonneg]
    exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  have hw0 := prev_norm_sq_le h ψ n
  have hAB : ‖ψ n 0‖ ^ 2 + ‖ψ n 1‖ ^ 2 = ‖ampA ψ n‖ ^ 2 + ‖ampB ψ n‖ ^ 2 := rfl
  rw [hAB]
  linarith

private lemma summable_prev_ampB (ψ : SSHSpace) :
    Summable (fun n : ℕ => match n with | 0 => (0 : ℝ) | k + 1 => ‖ampB ψ k‖ ^ 2) := by
  rw [← summable_nat_add_iff 1]
  exact summable_norm_sq_ampB ψ

private lemma tsum_prev_ampB (ψ : SSHSpace) :
    (∑' n : ℕ, match n with | 0 => (0 : ℝ) | k + 1 => ‖ampB ψ k‖ ^ 2) =
      ∑' n : ℕ, ‖ampB ψ n‖ ^ 2 := by
  rw [Summable.tsum_eq_zero_add (summable_prev_ampB ψ)]
  simp

private lemma summable_next_ampA (ψ : SSHSpace) :
    Summable (fun n : ℕ => ‖ampA ψ (n + 1)‖ ^ 2) :=
  (summable_nat_add_iff 1).2 (summable_norm_sq_ampA ψ)

private lemma tsum_next_ampA_le (ψ : SSHSpace) :
    (∑' n : ℕ, ‖ampA ψ (n + 1)‖ ^ 2) ≤ ∑' n : ℕ, ‖ampA ψ n‖ ^ 2 := by
  have h := Summable.tsum_eq_zero_add (summable_norm_sq_ampA ψ)
  linarith [sq_nonneg ‖ampA ψ 0‖]

private lemma memℓp_sshAction (h : BoundedHoppings) (ψ : SSHSpace) :
    Memℓp (sshAction h ψ) 2 := by
  apply memℓp_gen
  have hsum : Summable (fun n => ‖sshAction h ψ n‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (sshAction_site_norm_sq_le h ψ) ?_
    exact ((summable_norm_sq_site ψ).mul_left _).add
      (((summable_prev_ampB ψ).add (summable_next_ampA ψ)).mul_left _)
  simpa using hsum

/-- The SSH Hamiltonian as an algebraic linear map on `SSHSpace`. -/
def disorderedHamiltonianLinear (h : BoundedHoppings) : SSHSpace →ₗ[ℂ] SSHSpace where
  toFun ψ := ⟨sshAction h ψ, memℓp_sshAction h ψ⟩
  map_add' φ ψ := by
    apply ssh_ext <;> intro n
    · cases n <;> simp [ampA, ampB, sshAction, mul_add, add_assoc, add_left_comm, add_comm]
    · simp [ampA, ampB, sshAction, mul_add, add_assoc, add_left_comm, add_comm]
  map_smul' c ψ := by
    apply ssh_ext <;> intro n
    · cases n <;> simp [ampA, ampB, sshAction] <;> ring
    · simp [ampA, ampB, sshAction]; ring

private lemma disorderedHamiltonianLinear_norm_le (h : BoundedHoppings) (ψ : SSHSpace) :
    ‖disorderedHamiltonianLinear h ψ‖ ≤ (2 * (h.boundV + h.boundW)) * ‖ψ‖ := by
  have hC : 0 ≤ 2 * (h.boundV + h.boundW) := by linarith [h.boundV_nonneg, h.boundW_nonneg]
  have hsq : ‖disorderedHamiltonianLinear h ψ‖ ^ 2 ≤ ((2 * (h.boundV + h.boundW)) * ‖ψ‖) ^ 2 := by
    rw [norm_sq_eq_tsum_site]
    have hdom_sum : Summable (fun n =>
        2 * h.boundV ^ 2 * ‖ψ n‖ ^ 2 +
        2 * h.boundW ^ 2 * ((match n with | 0 => (0 : ℝ) | k + 1 => ‖ampB ψ k‖ ^ 2) +
          ‖ampA ψ (n + 1)‖ ^ 2)) :=
      ((summable_norm_sq_site ψ).mul_left _).add
        (((summable_prev_ampB ψ).add (summable_next_ampA ψ)).mul_left _)
    have hle1 : (∑' n, ‖sshAction h ψ n‖ ^ 2) ≤
        ∑' n, (2 * h.boundV ^ 2 * ‖ψ n‖ ^ 2 +
          2 * h.boundW ^ 2 * ((match n with | 0 => (0 : ℝ) | k + 1 => ‖ampB ψ k‖ ^ 2) +
            ‖ampA ψ (n + 1)‖ ^ 2)) :=
      Summable.tsum_le_tsum (sshAction_site_norm_sq_le h ψ)
        (summable_norm_sq_site (disorderedHamiltonianLinear h ψ)) hdom_sum
    have hcalc : (∑' n, (2 * h.boundV ^ 2 * ‖ψ n‖ ^ 2 +
          2 * h.boundW ^ 2 * ((match n with | 0 => (0 : ℝ) | k + 1 => ‖ampB ψ k‖ ^ 2) +
            ‖ampA ψ (n + 1)‖ ^ 2))) ≤ (2 * h.boundV ^ 2 + 2 * h.boundW ^ 2) * ‖ψ‖ ^ 2 := by
      rw [Summable.tsum_add ((summable_norm_sq_site ψ).mul_left _)
            (((summable_prev_ampB ψ).add (summable_next_ampA ψ)).mul_left _),
          tsum_mul_left, tsum_mul_left,
          Summable.tsum_add (summable_prev_ampB ψ) (summable_next_ampA ψ),
          tsum_prev_ampB ψ, ← norm_sq_eq_tsum_site]
      have hAB_sum : (∑' n, ‖ampB ψ n‖ ^ 2) + (∑' n, ‖ampA ψ n‖ ^ 2) = ‖ψ‖ ^ 2 := by
        rw [norm_sq_eq_tsum, Summable.tsum_add (summable_norm_sq_ampA ψ) (summable_norm_sq_ampB ψ),
          add_comm]
      have hnext := tsum_next_ampA_le ψ
      have hw_nonneg : 0 ≤ 2 * h.boundW ^ 2 := by positivity
      nlinarith
    have hfinal : (2 * h.boundV ^ 2 + 2 * h.boundW ^ 2) * ‖ψ‖ ^ 2 ≤
        ((2 * (h.boundV + h.boundW)) * ‖ψ‖) ^ 2 := by
      have hv := h.boundV_nonneg
      have hw := h.boundW_nonneg
      have h1 : 2 * h.boundV ^ 2 + 2 * h.boundW ^ 2 ≤ (2 * (h.boundV + h.boundW)) ^ 2 := by
        nlinarith
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    exact (hle1.trans hcalc).trans hfinal
  have hR : 0 ≤ (2 * (h.boundV + h.boundW)) * ‖ψ‖ := mul_nonneg hC (norm_nonneg ψ)
  nlinarith [norm_nonneg (disorderedHamiltonianLinear h ψ)]

/-- The bounded half-infinite SSH tight-binding Hamiltonian $H_{v,w} : \mathcal{H} \to_L \mathcal{H}$
for arbitrary bounded site-dependent hoppings `h`. -/
def disorderedHamiltonian (h : BoundedHoppings) : SSHSpace →L[ℂ] SSHSpace :=
  (disorderedHamiltonianLinear h).mkContinuous (2 * (h.boundV + h.boundW))
    (disorderedHamiltonianLinear_norm_le h)

/-- The uniform half-infinite SSH Hamiltonian with intracell hopping `v` and intercell
hopping `w`. -/
def sshHamiltonian (v w : ℂ) : SSHSpace →L[ℂ] SSHSpace :=
  disorderedHamiltonian (uniformHoppings v w)

@[simp] lemma disorderedHamiltonian_ampA_zero (h : BoundedHoppings) (ψ : SSHSpace) :
    ampA (disorderedHamiltonian h ψ) 0 = h.v 0 * ampB ψ 0 := by
  simp [disorderedHamiltonian, disorderedHamiltonianLinear, ampA, sshAction]

@[simp] lemma disorderedHamiltonian_ampA_succ (h : BoundedHoppings) (ψ : SSHSpace) (n : ℕ) :
    ampA (disorderedHamiltonian h ψ) (n + 1) =
      h.v (n + 1) * ampB ψ (n + 1) + star (h.w n) * ampB ψ n := by
  simp [disorderedHamiltonian, disorderedHamiltonianLinear, ampA, sshAction]

@[simp] lemma disorderedHamiltonian_ampB (h : BoundedHoppings) (ψ : SSHSpace) (n : ℕ) :
    ampB (disorderedHamiltonian h ψ) n =
      star (h.v n) * ampA ψ n + h.w n * ampA ψ (n + 1) := by
  simp [disorderedHamiltonian, disorderedHamiltonianLinear, ampB, sshAction]

@[simp] lemma sshHamiltonian_ampA_zero (v w : ℂ) (ψ : SSHSpace) :
    ampA (sshHamiltonian v w ψ) 0 = v * ampB ψ 0 :=
  disorderedHamiltonian_ampA_zero (uniformHoppings v w) ψ

@[simp] lemma sshHamiltonian_ampA_succ (v w : ℂ) (ψ : SSHSpace) (n : ℕ) :
    ampA (sshHamiltonian v w ψ) (n + 1) = v * ampB ψ (n + 1) + star w * ampB ψ n :=
  disorderedHamiltonian_ampA_succ (uniformHoppings v w) ψ n

@[simp] lemma sshHamiltonian_ampB (v w : ℂ) (ψ : SSHSpace) (n : ℕ) :
    ampB (sshHamiltonian v w ψ) n = star v * ampA ψ n + w * ampA ψ (n + 1) :=
  disorderedHamiltonian_ampB (uniformHoppings v w) ψ n

/-! ### Self-Adjointness (Symmetry) -/

private lemma summable_mul_of_l2 {a b : ℕ → ℂ}
    (ha : Summable (fun n => ‖a n‖ ^ 2)) (hb : Summable (fun n => ‖b n‖ ^ 2)) :
    Summable (fun n => a n * b n) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((ha.add hb).mul_left (1 / 2 : ℝ))
  rw [norm_mul]
  have hsq : 0 ≤ (‖a n‖ - ‖b n‖) ^ 2 := sq_nonneg _
  nlinarith

private lemma summable_bounded_mul_of_l2 {c a b : ℕ → ℂ} {M : ℝ}
    (hc : ∀ n, ‖c n‖ ≤ M)
    (ha : Summable (fun n => ‖a n‖ ^ 2)) (hb : Summable (fun n => ‖b n‖ ^ 2)) :
    Summable (fun n => c n * (a n * b n)) := by
  refine Summable.of_norm ?_
  have hab : Summable (fun n => ‖a n * b n‖) := (summable_mul_of_l2 ha hb).norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hab.mul_left M)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _)

/-- The disordered (and hence uniform) half-infinite SSH Hamiltonian is self-adjoint (symmetric)
on $\ell^2(\mathbb{N}, \mathbb{C}^2)$. -/
theorem disorderedHamiltonian_isSymmetric (h : BoundedHoppings) (φ ψ : SSHSpace) :
    ⟪disorderedHamiltonian h φ, ψ⟫_ℂ = ⟪φ, disorderedHamiltonian h ψ⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hAφ := summable_norm_sq_ampA φ
  have hBφ := summable_norm_sq_ampB φ
  have hAψ := summable_norm_sq_ampA ψ
  have hBψ := summable_norm_sq_ampB ψ
  have hstarAφ : Summable (fun n => ‖star (ampA φ n)‖ ^ 2) := by simpa using hAφ
  have hstarBφ : Summable (fun n => ‖star (ampB φ n)‖ ^ 2) := by simpa using hBφ
  have hprevBφ : Summable (fun n => ‖match n with | 0 => (0 : ℂ) | k + 1 => star (h.w k) * ampB φ k‖ ^ 2) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
      (hBφ.mul_left (h.boundW ^ 2))
    simp only [norm_mul, norm_star, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [h.norm_w_le k, norm_nonneg (h.w k), h.boundW_nonneg]) (sq_nonneg _)
  have hprevBψ : Summable (fun n => ‖match n with | 0 => (0 : ℂ) | k + 1 => star (h.w k) * ampB ψ k‖ ^ 2) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
      (hBψ.mul_left (h.boundW ^ 2))
    simp only [norm_mul, norm_star, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [h.norm_w_le k, norm_nonneg (h.w k), h.boundW_nonneg]) (sq_nonneg _)
  have hnextAφ : Summable (fun n => ‖ampA φ (n + 1)‖ ^ 2) := (summable_nat_add_iff 1).2 hAφ
  have hnextAψ : Summable (fun n => ‖ampA ψ (n + 1)‖ ^ 2) := (summable_nat_add_iff 1).2 hAψ
  have hstarNextAφ : Summable (fun n => ‖star (ampA φ (n + 1))‖ ^ 2) := by simpa using hnextAφ
  -- Summability of the 4 terms on the LHS
  have sL1 : Summable (fun n => star (h.v n) * (star (ampB φ n) * ampA ψ n)) :=
    summable_bounded_mul_of_l2 (fun n => by simpa using h.norm_v_le n) hstarBφ hAψ
  have sL2 : Summable (fun n => star (match n with | 0 => (0 : ℂ) | k + 1 => star (h.w k) * ampB φ k) * ampA ψ n) :=
    summable_mul_of_l2 (by simpa using hprevBφ) hAψ
  have sL3 : Summable (fun n => h.v n * (star (ampA φ n) * ampB ψ n)) :=
    summable_bounded_mul_of_l2 h.norm_v_le hstarAφ hBψ
  have sL4 : Summable (fun n => star (h.w n) * (star (ampA φ (n + 1)) * ampB ψ n)) :=
    summable_bounded_mul_of_l2 (fun n => by simpa using h.norm_w_le n) hstarNextAφ hBψ
  -- Summability of the 4 terms on the RHS
  have sR1 : Summable (fun n => h.v n * (star (ampA φ n) * ampB ψ n)) := sL3
  have sR2 : Summable (fun n => star (ampA φ n) * (match n with | 0 => (0 : ℂ) | k + 1 => star (h.w k) * ampB ψ k)) :=
    summable_mul_of_l2 hstarAφ hprevBψ
  have sR3 : Summable (fun n => star (h.v n) * (star (ampB φ n) * ampA ψ n)) := sL1
  have sR4 : Summable (fun n => h.w n * (star (ampB φ n) * ampA ψ (n + 1))) :=
    summable_bounded_mul_of_l2 h.norm_w_le hstarBφ hnextAψ
  -- Rewrite LHS integrand as sum of 4 terms
  have hLHS : (fun n => ⟪disorderedHamiltonian h φ n, ψ n⟫_ℂ) =
      fun n => (star (h.v n) * (star (ampB φ n) * ampA ψ n) +
        star (match n with | 0 => (0 : ℂ) | k + 1 => star (h.w k) * ampB φ k) * ampA ψ n) +
        (h.v n * (star (ampA φ n) * ampB ψ n) +
        star (h.w n) * (star (ampA φ (n + 1)) * ampB ψ n)) := by
    funext n
    rw [inner_cellVec_eq]
    change star (ampA (disorderedHamiltonian h φ) n) * ampA ψ n +
        star (ampB (disorderedHamiltonian h φ) n) * ampB ψ n = _
    rw [disorderedHamiltonian_ampB]
    cases n with
    | zero =>
      rw [disorderedHamiltonian_ampA_zero]
      simp only [star_add, star_mul', star_star, star_zero, zero_mul, add_zero]
      ring
    | succ k =>
      rw [disorderedHamiltonian_ampA_succ]
      simp only [star_add, star_mul', star_star]
      ring
  -- Rewrite RHS integrand as sum of 4 terms
  have hRHS : (fun n => ⟪φ n, disorderedHamiltonian h ψ n⟫_ℂ) =
      fun n => (h.v n * (star (ampA φ n) * ampB ψ n) +
        star (ampA φ n) * (match n with | 0 => (0 : ℂ) | k + 1 => star (h.w k) * ampB ψ k)) +
        (star (h.v n) * (star (ampB φ n) * ampA ψ n) +
        h.w n * (star (ampB φ n) * ampA ψ (n + 1))) := by
    funext n
    rw [inner_cellVec_eq]
    change star (ampA φ n) * ampA (disorderedHamiltonian h ψ) n +
        star (ampB φ n) * ampB (disorderedHamiltonian h ψ) n = _
    rw [disorderedHamiltonian_ampB]
    cases n with
    | zero =>
      rw [disorderedHamiltonian_ampA_zero]
      simp only [mul_zero, add_zero]
      ring
    | succ k =>
      rw [disorderedHamiltonian_ampA_succ]
      ring
  rw [hLHS, hRHS]
  rw [Summable.tsum_add (sL1.add sL2) (sL3.add sL4),
      Summable.tsum_add sL1 sL2, Summable.tsum_add sL3 sL4,
      Summable.tsum_add (sR1.add sR2) (sR3.add sR4),
      Summable.tsum_add sR1 sR2, Summable.tsum_add sR3 sR4]
  -- Match the shifted intercell sums
  have hshift1 :
      (∑' n, star (match n with | 0 => (0 : ℂ) | k + 1 => star (h.w k) * ampB φ k) * ampA ψ n) =
      ∑' n, h.w n * (star (ampB φ n) * ampA ψ (n + 1)) := by
    rw [Summable.tsum_eq_zero_add sL2]
    simp only [star_zero, zero_mul, zero_add]
    congr 1 with k
    simp only [star_mul', star_star]
    ring
  have hshift2 :
      (∑' n, star (ampA φ n) * (match n with | 0 => (0 : ℂ) | k + 1 => star (h.w k) * ampB ψ k)) =
      ∑' n, star (h.w n) * (star (ampA φ (n + 1)) * ampB ψ n) := by
    rw [Summable.tsum_eq_zero_add sR2]
    simp only [mul_zero, zero_add]
    congr 1 with k
    ring
  rw [hshift1, hshift2]
  ring

theorem sshHamiltonian_isSymmetric (v w : ℂ) (φ ψ : SSHSpace) :
    ⟪sshHamiltonian v w φ, ψ⟫_ℂ = ⟪φ, sshHamiltonian v w ψ⟫_ℂ :=
  disorderedHamiltonian_isSymmetric (uniformHoppings v w) φ ψ

/-! ### Chiral Symmetry Operator $\Gamma = I \otimes \sigma_z$ -/

private def chiralAction (ψ : SSHSpace) (n : ℕ) : CellVec :=
  cellVec (ampA ψ n) (-ampB ψ n)

private lemma norm_chiralAction (ψ : SSHSpace) (n : ℕ) : ‖chiralAction ψ n‖ = ‖ψ n‖ := by
  have hsq : ‖chiralAction ψ n‖ ^ 2 = ‖ψ n‖ ^ 2 := by
    rw [chiralAction, norm_sq_cellVec, norm_sq_cellVec_eq, norm_neg]
    rfl
  nlinarith [norm_nonneg (chiralAction ψ n), norm_nonneg (ψ n)]

private lemma memℓp_chiralAction (ψ : SSHSpace) : Memℓp (chiralAction ψ) 2 := by
  apply memℓp_gen
  have h : (fun n => ‖chiralAction ψ n‖ ^ (2 : ℝ≥0∞).toReal) =
      fun n => ‖ψ n‖ ^ (2 : ℝ≥0∞).toReal := by
    funext n; rw [norm_chiralAction]
  rw [h]
  exact (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 (lp.memℓp ψ)

/-- The chiral operator $\Gamma = I \otimes \sigma_z$ as a linear map on `SSHSpace`. -/
def chiralOpLinear : SSHSpace →ₗ[ℂ] SSHSpace where
  toFun ψ := ⟨chiralAction ψ, memℓp_chiralAction ψ⟩
  map_add' φ ψ := by
    apply ssh_ext <;> intro n
    · simp [ampA, chiralAction]
    · simp [ampB, chiralAction]; ring
  map_smul' c ψ := by
    apply ssh_ext <;> intro n <;> simp [ampA, ampB, chiralAction, mul_neg]

private lemma chiralOpLinear_norm (ψ : SSHSpace) : ‖chiralOpLinear ψ‖ = ‖ψ‖ := by
  have hsq : ‖chiralOpLinear ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_tsum_site, norm_sq_eq_tsum_site]
    congr 1 with n
    exact congrArg (· ^ 2) (norm_chiralAction ψ n)
  nlinarith [norm_nonneg (chiralOpLinear ψ), norm_nonneg ψ]

/-- The chiral symmetry operator $\Gamma = I \otimes \sigma_z : \mathcal{H} \to_L \mathcal{H}$. -/
def chiralOp : SSHSpace →L[ℂ] SSHSpace :=
  chiralOpLinear.mkContinuous 1 (fun ψ => by rw [one_mul, chiralOpLinear_norm])

@[simp] lemma chiralOp_ampA (ψ : SSHSpace) (n : ℕ) : ampA (chiralOp ψ) n = ampA ψ n := rfl
@[simp] lemma chiralOp_ampB (ψ : SSHSpace) (n : ℕ) : ampB (chiralOp ψ) n = -ampB ψ n := rfl

lemma chiralOp_norm (ψ : SSHSpace) : ‖chiralOp ψ‖ = ‖ψ‖ :=
  chiralOpLinear_norm ψ

@[simp] lemma chiralOp_apply_chiralOp (ψ : SSHSpace) : chiralOp (chiralOp ψ) = ψ := by
  apply ssh_ext <;> intro n <;> simp

/-- $\Gamma^2 = I$. -/
theorem chiralOp_sq : chiralOp.comp chiralOp = ContinuousLinearMap.id ℂ SSHSpace := by
  ext1 ψ
  exact chiralOp_apply_chiralOp ψ

theorem chiralOp_ne_zero {ψ : SSHSpace} (hψ : ψ ≠ 0) : chiralOp ψ ≠ 0 := by
  intro h
  apply hψ
  have := congrArg chiralOp h
  simpa using this

/-- $\Gamma$ is self-adjoint (and unitary). -/
theorem chiralOp_isSymmetric (φ ψ : SSHSpace) :
    ⟪chiralOp φ, ψ⟫_ℂ = ⟪φ, chiralOp ψ⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1 with n
  rw [inner_cellVec_eq, inner_cellVec_eq]
  change star (ampA (chiralOp φ) n) * ampA ψ n + star (ampB (chiralOp φ) n) * ampB ψ n =
    star (ampA φ n) * ampA (chiralOp ψ) n + star (ampB φ n) * ampB (chiralOp ψ) n
  simp

/-- Chiral anticommutation $\Gamma H_{v,w} + H_{v,w} \Gamma = 0$ for arbitrary bounded hoppings. -/
theorem chiral_anticommute (h : BoundedHoppings) :
    chiralOp.comp (disorderedHamiltonian h) + (disorderedHamiltonian h).comp chiralOp = 0 := by
  ext1 ψ
  apply ssh_ext <;> intro n
  · cases n with
    | zero =>
      change ampA (chiralOp (disorderedHamiltonian h ψ) + disorderedHamiltonian h (chiralOp ψ)) 0 = 0
      simp only [ampA_add, chiralOp_ampA, disorderedHamiltonian_ampA_zero, chiralOp_ampB]
      ring
    | succ k =>
      change ampA (chiralOp (disorderedHamiltonian h ψ) + disorderedHamiltonian h (chiralOp ψ)) (k + 1) = 0
      simp only [ampA_add, chiralOp_ampA, disorderedHamiltonian_ampA_succ, chiralOp_ampB]
      ring
  · change ampB (chiralOp (disorderedHamiltonian h ψ) + disorderedHamiltonian h (chiralOp ψ)) n = 0
    simp only [ampB_add, chiralOp_ampB, disorderedHamiltonian_ampB, chiralOp_ampA]
    ring

/-- Chiral symmetry $\Gamma H_{v,w} \Gamma = -H_{v,w}$ for arbitrary bounded hoppings. -/
theorem chiral_conjugation (h : BoundedHoppings) :
    chiralOp.comp ((disorderedHamiltonian h).comp chiralOp) = -disorderedHamiltonian h := by
  ext1 ψ
  have hanti : chiralOp (disorderedHamiltonian h (chiralOp ψ)) +
      disorderedHamiltonian h (chiralOp (chiralOp ψ)) = 0 :=
    congrArg (fun T => T (chiralOp ψ)) (chiral_anticommute h)
  rw [chiralOp_apply_chiralOp] at hanti
  exact eq_neg_of_add_eq_zero_left hanti

theorem ssh_chiral_conjugation (v w : ℂ) :
    chiralOp.comp ((sshHamiltonian v w).comp chiralOp) = -sshHamiltonian v w :=
  chiral_conjugation (uniformHoppings v w)

/-- Spectral symmetry ($E \leftrightarrow -E$): if $H\psi = E\psi$, then
$H(\Gamma\psi) = -E(\Gamma\psi)$. -/
theorem spectral_symmetry (h : BoundedHoppings) {ψ : SSHSpace} {E : ℂ}
    (heig : disorderedHamiltonian h ψ = E • ψ) :
    disorderedHamiltonian h (chiralOp ψ) = (-E) • chiralOp ψ := by
  have hanti : chiralOp (disorderedHamiltonian h ψ) + disorderedHamiltonian h (chiralOp ψ) = 0 :=
    congrArg (fun T => T ψ) (chiral_anticommute h)
  rw [heig, map_smul] at hanti
  rw [eq_neg_of_add_eq_zero_right hanti, neg_smul]

theorem ssh_spectral_symmetry (v w : ℂ) {ψ : SSHSpace} {E : ℂ}
    (heig : sshHamiltonian v w ψ = E • ψ) :
    sshHamiltonian v w (chiralOp ψ) = (-E) • chiralOp ψ :=
  spectral_symmetry (uniformHoppings v w) heig

/-! ### Operator Norm Lower Bounds ($\ell^2$ Spectral Gap Estimates) -/

/-- Exact decomposition of the uniform half-infinite SSH Hamiltonian into intracell hopping
$V$ (isometric up to factor $|v|$) and intercell hopping $W$ (norm $\le |w|$, and exact
norm $|w|$ on states with $\psi_A(0) = 0$). -/
private def intracellAction (v : ℂ) (ψ : SSHSpace) (n : ℕ) : CellVec :=
  cellVec (v * ampB ψ n) (star v * ampA ψ n)

private def intercellAction (w : ℂ) (ψ : SSHSpace) (n : ℕ) : CellVec :=
  cellVec (match n with | 0 => 0 | k + 1 => star w * ampB ψ k) (w * ampA ψ (n + 1))

private lemma memℓp_intracellAction (v : ℂ) (ψ : SSHSpace) :
    Memℓp (intracellAction v ψ) 2 := by
  apply memℓp_gen
  have hsum : Summable (fun n => ‖intracellAction v ψ n‖ ^ 2) := by
    have heq : (fun n => ‖intracellAction v ψ n‖ ^ 2) = fun n => ‖v‖ ^ 2 * ‖ψ n‖ ^ 2 := by
      funext n
      rw [intracellAction, norm_sq_cellVec, norm_sq_cellVec_eq, norm_mul, norm_mul, norm_star,
        mul_pow, mul_pow]
      change ‖v‖ ^ 2 * ‖ampB ψ n‖ ^ 2 + ‖v‖ ^ 2 * ‖ampA ψ n‖ ^ 2 =
        ‖v‖ ^ 2 * (‖ampA ψ n‖ ^ 2 + ‖ampB ψ n‖ ^ 2)
      ring
    rw [heq]
    exact (summable_norm_sq_site ψ).mul_left _
  simpa using hsum

private lemma memℓp_intercellAction (w : ℂ) (ψ : SSHSpace) :
    Memℓp (intercellAction w ψ) 2 := by
  apply memℓp_gen
  have hsum : Summable (fun n => ‖intercellAction w ψ n‖ ^ 2) := by
    have heq : (fun n => ‖intercellAction w ψ n‖ ^ 2) =
        fun n => ‖w‖ ^ 2 * (match n with | 0 => (0 : ℝ) | k + 1 => ‖ampB ψ k‖ ^ 2) +
          ‖w‖ ^ 2 * ‖ampA ψ (n + 1)‖ ^ 2 := by
      funext n
      rw [intercellAction.eq_def, norm_sq_cellVec, norm_mul, mul_pow]
      cases n <;> simp [mul_pow]
    rw [heq]
    exact ((summable_prev_ampB ψ).mul_left _).add ((summable_next_ampA ψ).mul_left _)
  simpa using hsum

/-- **Infinite-Dimensional $\ell^2$ Trivial-Phase Operator Lower Bound**:
For all $v, w \in \mathbb{C}$ and $\psi \in \ell^2(\mathbb{N}, \mathbb{C}^2)$,
$(|v| - |w|)\|\psi\| \le \|H_{v,w}\psi\|$. In particular, when $|v| > |w|$, the operator
$H_{v,w}$ on $\ell^2(\mathbb{N}, \mathbb{C}^2)$ is bounded below by $|v| - |w| > 0$. -/
theorem sshHamiltonian_trivial_norm_ge (v w : ℂ) (ψ : SSHSpace) :
    (‖v‖ - ‖w‖) * ‖ψ‖ ≤ ‖sshHamiltonian v w ψ‖ := by
  let Vψ : SSHSpace := ⟨intracellAction v ψ, memℓp_intracellAction v ψ⟩
  let Wψ : SSHSpace := ⟨intercellAction w ψ, memℓp_intercellAction w ψ⟩
  have hdecomp : sshHamiltonian v w ψ = Vψ + Wψ := by
    apply ssh_ext <;> intro n
    · cases n with
      | zero =>
        rw [ampA_add, sshHamiltonian_ampA_zero]
        change v * ampB ψ 0 = v * ampB ψ 0 + 0
        ring
      | succ k =>
        rw [ampA_add, sshHamiltonian_ampA_succ]
        rfl
    · rw [ampB_add, sshHamiltonian_ampB]
      rfl
  have hnormV : ‖Vψ‖ = ‖v‖ * ‖ψ‖ := by
    have hsq : ‖Vψ‖ ^ 2 = (‖v‖ * ‖ψ‖) ^ 2 := by
      rw [norm_sq_eq_tsum_site, mul_pow, norm_sq_eq_tsum_site, ← tsum_mul_left]
      congr 1 with n
      change ‖intracellAction v ψ n‖ ^ 2 = ‖v‖ ^ 2 * ‖ψ n‖ ^ 2
      rw [intracellAction, norm_sq_cellVec, norm_sq_cellVec_eq, norm_mul, norm_mul, norm_star,
        mul_pow, mul_pow]
      change ‖v‖ ^ 2 * ‖ampB ψ n‖ ^ 2 + ‖v‖ ^ 2 * ‖ampA ψ n‖ ^ 2 =
        ‖v‖ ^ 2 * (‖ampA ψ n‖ ^ 2 + ‖ampB ψ n‖ ^ 2)
      ring
    nlinarith [norm_nonneg Vψ, mul_nonneg (norm_nonneg v) (norm_nonneg ψ)]
  have hnormW : ‖Wψ‖ ≤ ‖w‖ * ‖ψ‖ := by
    have hsq : ‖Wψ‖ ^ 2 ≤ (‖w‖ * ‖ψ‖) ^ 2 := by
      rw [norm_sq_eq_tsum_site, mul_pow]
      have heq : (fun n => ‖Wψ n‖ ^ 2) =
          fun n => ‖w‖ ^ 2 * (match n with | 0 => (0 : ℝ) | k + 1 => ‖ampB ψ k‖ ^ 2) +
            ‖w‖ ^ 2 * ‖ampA ψ (n + 1)‖ ^ 2 := by
        funext n
        change ‖intercellAction w ψ n‖ ^ 2 = _
        rw [intercellAction.eq_def, norm_sq_cellVec, norm_mul, mul_pow]
        cases n <;> simp [mul_pow]
      rw [heq, Summable.tsum_add ((summable_prev_ampB ψ).mul_left _)
            ((summable_next_ampA ψ).mul_left _),
          tsum_mul_left, tsum_mul_left, tsum_prev_ampB ψ]
      have hAB : (∑' n, ‖ampB ψ n‖ ^ 2) + (∑' n, ‖ampA ψ n‖ ^ 2) = ‖ψ‖ ^ 2 := by
        rw [norm_sq_eq_tsum, Summable.tsum_add (summable_norm_sq_ampA ψ) (summable_norm_sq_ampB ψ),
          add_comm]
      have hnext := tsum_next_ampA_le ψ
      have hw_nn : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
      nlinarith
    nlinarith [norm_nonneg Wψ, mul_nonneg (norm_nonneg w) (norm_nonneg ψ)]
  have hrev : ‖Vψ‖ - ‖Wψ‖ ≤ ‖Vψ + Wψ‖ := by
    simpa [norm_neg] using norm_sub_norm_le Vψ (-Wψ)
  rw [hdecomp]
  linarith

/-- **$\ell^2$ Trivial-Phase Spectral Gap**: Every eigenvalue $E$ of the infinite-dimensional
operator $H_{v,w}$ on $\ell^2(\mathbb{N}, \mathbb{C}^2)$ satisfies $|E| \ge |v| - |w|$
(strictly positive in the trivial phase $|v| > |w|$). -/
theorem sshHamiltonian_trivial_spectral_gap {v w E : ℂ} {ψ : SSHSpace}
    (hψ : ψ ≠ 0) (heig : sshHamiltonian v w ψ = E • ψ) :
    ‖v‖ - ‖w‖ ≤ ‖E‖ := by
  have hle := sshHamiltonian_trivial_norm_ge v w ψ
  rw [heig, norm_smul] at hle
  exact le_of_mul_le_mul_right hle (norm_pos_iff.2 hψ)

/-- **$\ell^2$ Bulk Gap on States Vanishing at the Boundary Site $(0, A)$**:
Whenever $\psi_A(0) = 0$, the intercell hopping operator is isometric up to $|w|$, yielding
$\bigl||v| - |w|\bigr|\,\|\psi\| \le \|H_{v,w}\psi\|$ in both gapped phases. -/
theorem sshHamiltonian_bulk_gap_of_ampA_zero (v w : ℂ) {ψ : SSHSpace} (h0 : ampA ψ 0 = 0) :
    |‖v‖ - ‖w‖| * ‖ψ‖ ≤ ‖sshHamiltonian v w ψ‖ := by
  let Vψ : SSHSpace := ⟨intracellAction v ψ, memℓp_intracellAction v ψ⟩
  let Wψ : SSHSpace := ⟨intercellAction w ψ, memℓp_intercellAction w ψ⟩
  have hdecomp : sshHamiltonian v w ψ = Vψ + Wψ := by
    apply ssh_ext <;> intro n
    · cases n with
      | zero =>
        rw [ampA_add, sshHamiltonian_ampA_zero]
        change v * ampB ψ 0 = v * ampB ψ 0 + 0
        ring
      | succ k =>
        rw [ampA_add, sshHamiltonian_ampA_succ]
        rfl
    · rw [ampB_add, sshHamiltonian_ampB]
      rfl
  have hnormV : ‖Vψ‖ = ‖v‖ * ‖ψ‖ := by
    have hsq : ‖Vψ‖ ^ 2 = (‖v‖ * ‖ψ‖) ^ 2 := by
      rw [norm_sq_eq_tsum_site, mul_pow, norm_sq_eq_tsum_site, ← tsum_mul_left]
      congr 1 with n
      change ‖intracellAction v ψ n‖ ^ 2 = ‖v‖ ^ 2 * ‖ψ n‖ ^ 2
      rw [intracellAction, norm_sq_cellVec, norm_sq_cellVec_eq, norm_mul, norm_mul, norm_star,
        mul_pow, mul_pow]
      change ‖v‖ ^ 2 * ‖ampB ψ n‖ ^ 2 + ‖v‖ ^ 2 * ‖ampA ψ n‖ ^ 2 =
        ‖v‖ ^ 2 * (‖ampA ψ n‖ ^ 2 + ‖ampB ψ n‖ ^ 2)
      ring
    nlinarith [norm_nonneg Vψ, mul_nonneg (norm_nonneg v) (norm_nonneg ψ)]
  have hnormW : ‖Wψ‖ = ‖w‖ * ‖ψ‖ := by
    have hsq : ‖Wψ‖ ^ 2 = (‖w‖ * ‖ψ‖) ^ 2 := by
      rw [norm_sq_eq_tsum_site, mul_pow]
      have heq : (fun n => ‖Wψ n‖ ^ 2) =
          fun n => ‖w‖ ^ 2 * (match n with | 0 => (0 : ℝ) | k + 1 => ‖ampB ψ k‖ ^ 2) +
            ‖w‖ ^ 2 * ‖ampA ψ (n + 1)‖ ^ 2 := by
        funext n
        change ‖intercellAction w ψ n‖ ^ 2 = _
        rw [intercellAction.eq_def, norm_sq_cellVec, norm_mul, mul_pow]
        cases n <;> simp [mul_pow]
      have hnext_eq : (∑' n, ‖ampA ψ (n + 1)‖ ^ 2) = ∑' n, ‖ampA ψ n‖ ^ 2 := by
        have h := Summable.tsum_eq_zero_add (summable_norm_sq_ampA ψ)
        rw [h0, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add] at h
        exact h.symm
      rw [heq, Summable.tsum_add ((summable_prev_ampB ψ).mul_left _)
            ((summable_next_ampA ψ).mul_left _),
          tsum_mul_left, tsum_mul_left, tsum_prev_ampB ψ, hnext_eq, ← mul_add]
      have hAB : (∑' n, ‖ampB ψ n‖ ^ 2) + (∑' n, ‖ampA ψ n‖ ^ 2) = ‖ψ‖ ^ 2 := by
        rw [norm_sq_eq_tsum, Summable.tsum_add (summable_norm_sq_ampA ψ) (summable_norm_sq_ampB ψ),
          add_comm]
      rw [hAB]
    nlinarith [norm_nonneg Wψ, mul_nonneg (norm_nonneg w) (norm_nonneg ψ)]
  have hrev : |‖Vψ‖ - ‖Wψ‖| ≤ ‖Vψ + Wψ‖ := by
    simpa [norm_neg] using abs_norm_sub_norm_le Vψ (-Wψ)
  rw [← hdecomp, hnormV, hnormW, ← sub_mul, abs_mul, abs_of_nonneg (norm_nonneg ψ)] at hrev
  exact hrev

end SSHBulkBoundary

end
