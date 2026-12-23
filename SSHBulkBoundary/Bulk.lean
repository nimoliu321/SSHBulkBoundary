import SSHBulkBoundary.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Milestone 2: Bulk Theory, Spectral Gap & Topological Invariant (Winding Number)

This file formalizes the bulk momentum-space theory of the 1D SSH model:
* The off-diagonal Bloch coupling $h_{v,w}(k) = v + \overline{w} e^{-ik}$ (which equals
  $v + w e^{-ik}$ for real $v, w$).
* The Bloch vector $\mathbf{d}(k) \in \mathbb{R}^3$ and $2 \times 2$ Bloch Hamiltonian
  $H(k) = \mathbf{d}(k) \cdot \boldsymbol{\sigma}$.
* Bulk chiral symmetry $\sigma_z H(k) \sigma_z = -H(k)$ and $H(k)^2 = \|\mathbf{d}(k)\|^2 I_2$.
* Open spectral gap $\|\mathbf{d}(k)\| = |h(k)| \ge ||v| - |w|| > 0$ whenever $|v| \neq |w|$.
* The contour-integral winding number $W(v, w) = -\frac{1}{2\pi i} \int_0^{2\pi} \frac{h'(k)}{h(k)}\,dk$
  and integer invariant $\nu(v, w) = \operatorname{round}(\operatorname{Re} W(v, w)) \in \mathbb{Z}$.
* Rigorous evaluation via Mathlib's Cauchy integral formula and Cauchy–Goursat theorem
  (`circleIntegral.integral_sub_inv_of_mem_ball` and `DiffContOnCl.circleIntegral_eq_zero`):
  $\nu(v, w) = 1$ for $|v| < |w|$, and $\nu(v, w) = 0$ for $|v| > |w|$.
-/

noncomputable section

open Complex Real MeasureTheory Metric
open scoped Matrix

namespace SSHBulkBoundary

/-! ### Bloch Hamiltonian & $\mathbf{d}$-Vector -/

/-- Off-diagonal coupling $h_{v,w}(k) = v + \overline{w} e^{-ik}$ of the bulk SSH Bloch
Hamiltonian. For real $v, w \in \mathbb{R}$, this is $v + w e^{-ik}$. -/
def blochOffDiag (v w : ℂ) (k : ℝ) : ℂ :=
  v + star w * Complex.exp (-Complex.I * k)

lemma blochOffDiag_real (v w k : ℝ) :
    blochOffDiag (v : ℂ) (w : ℂ) k = (v : ℂ) + (w : ℂ) * Complex.exp (-Complex.I * k) := by
  simp [blochOffDiag]

/-- The 3-component Bloch vector $\mathbf{d}(k) \in \mathbb{R}^3$ such that
$H(k) = \mathbf{d}(k) \cdot \boldsymbol{\sigma}$. -/
def dVec (v w : ℂ) (k : ℝ) : Fin 3 → ℝ :=
  ![(blochOffDiag v w k).re, -(blochOffDiag v w k).im, 0]

private lemma exp_neg_I_mul_real (k : ℝ) :
    Complex.exp (-Complex.I * (k : ℂ)) = (Real.cos k : ℂ) - (Real.sin k : ℂ) * Complex.I := by
  have h1 : (-Complex.I * (k : ℂ)) = ((-k : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

lemma dVec_real_x (v w k : ℝ) : dVec (v : ℂ) (w : ℂ) k 0 = v + w * Real.cos k := by
  simp only [dVec, blochOffDiag_real, Matrix.cons_val_zero, exp_neg_I_mul_real]
  simp [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.cos_ofReal_re]

lemma dVec_real_y (v w k : ℝ) : dVec (v : ℂ) (w : ℂ) k 1 = w * Real.sin k := by
  simp only [dVec, blochOffDiag_real, Matrix.cons_val_one, Matrix.cons_val_zero, exp_neg_I_mul_real]
  simp [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.sin_ofReal_re]

lemma dVec_z (v w : ℂ) (k : ℝ) : dVec v w k 2 = 0 := rfl

/-- Squared Euclidean norm $\|\mathbf{d}(k)\|^2 = d_x(k)^2 + d_y(k)^2 + d_z(k)^2$. -/
def dVecNormSq (v w : ℂ) (k : ℝ) : ℝ :=
  (dVec v w k 0) ^ 2 + (dVec v w k 1) ^ 2 + (dVec v w k 2) ^ 2

lemma dVecNormSq_eq_norm_sq (v w : ℂ) (k : ℝ) :
    dVecNormSq v w k = ‖blochOffDiag v w k‖ ^ 2 := by
  rw [dVecNormSq, dVec_z]
  simp only [dVec, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq, zero_pow (by norm_num : 2 ≠ 0),
    add_zero]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The $2 \times 2$ Bloch Hamiltonian $H(k) = \mathbf{d}(k) \cdot \boldsymbol{\sigma}$. -/
def blochHamiltonian (v w : ℂ) (k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (dVec v w k 0 : ℂ) • pauliX + (dVec v w k 1 : ℂ) • pauliY + (dVec v w k 2 : ℂ) • pauliZ

lemma blochHamiltonian_eq_offDiag (v w : ℂ) (k : ℝ) :
    blochHamiltonian v w k = !![0, blochOffDiag v w k; star (blochOffDiag v w k), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochHamiltonian, dVec, pauliX, pauliY, pauliZ]
  apply Complex.ext <;> simp

lemma blochHamiltonian_conjTranspose (v w : ℂ) (k : ℝ) :
    (blochHamiltonian v w k)ᴴ = blochHamiltonian v w k := by
  rw [blochHamiltonian_eq_offDiag]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Bulk chiral symmetry: $\sigma_z H(k) \sigma_z = -H(k)$. -/
theorem blochHamiltonian_chiral (v w : ℂ) (k : ℝ) :
    pauliZ * blochHamiltonian v w k * pauliZ = -blochHamiltonian v w k := by
  rw [blochHamiltonian_eq_offDiag]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Eigenvalue relation $H(k)^2 = |h(k)|^2 I_2 = \|\mathbf{d}(k)\|^2 I_2$, showing the bulk
energy bands are $E_\pm(k) = \pm \|\mathbf{d}(k)\|$. -/
theorem blochHamiltonian_sq (v w : ℂ) (k : ℝ) :
    blochHamiltonian v w k * blochHamiltonian v w k =
      ((dVecNormSq v w k : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [blochHamiltonian_eq_offDiag, dVecNormSq_eq_norm_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- **Real-Space-to-Bloch Plane-Wave Relation**: Applying the real-space uniform SSH
tight-binding stencil to a Bloch plane wave $\psi_{k, u}(n) = e^{ikn} u$ ($u \in \mathbb{C}^2$)
at any interior unit cell $n \ge 1$ reproduces $e^{ikn}\, (H_{v,w}(k)\, u)$ identically. -/
theorem bloch_plane_wave_relation (v w : ℂ) (k : ℝ) (u : Fin 2 → ℂ) (n : ℕ) :
    let ψ : ℕ → Fin 2 → ℂ := fun m s => Complex.exp (Complex.I * k * m) * u s
    (v * ψ (n + 1) 1 + star w * ψ n 1 =
      Complex.exp (Complex.I * k * (n + 1 : ℕ)) * (blochHamiltonian v w k).mulVec u 0) ∧
    (star v * ψ (n + 1) 0 + w * ψ (n + 2) 0 =
      Complex.exp (Complex.I * k * (n + 1 : ℕ)) * (blochHamiltonian v w k).mulVec u 1) := by
  dsimp only
  rw [blochHamiltonian_eq_offDiag]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_mul, zero_add, add_zero, blochOffDiag]
  have hprev : Complex.exp (Complex.I * (k : ℂ) * (n : ℕ)) =
      Complex.exp (Complex.I * (k : ℂ) * ((n + 1 : ℕ) : ℂ)) * Complex.exp (-Complex.I * (k : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hnext : Complex.exp (Complex.I * (k : ℂ) * ((n + 2 : ℕ) : ℂ)) =
      Complex.exp (Complex.I * (k : ℂ) * ((n + 1 : ℕ) : ℂ)) * Complex.exp (Complex.I * (k : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hconj : star (Complex.exp (-Complex.I * (k : ℂ))) = Complex.exp (Complex.I * (k : ℂ)) := by
    change (starRingEnd ℂ) (Complex.exp (-Complex.I * (k : ℂ))) = _
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  constructor
  · rw [hprev]
    ring
  · rw [hnext, star_add, star_mul', star_star, hconj]
    ring

/-! ### Spectral Gap for $|v| \neq |w|$ -/

lemma norm_exp_neg_I_mul (k : ℝ) : ‖Complex.exp (-Complex.I * (k : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

lemma norm_blochOffDiag_ge (v w : ℂ) (k : ℝ) :
    |‖v‖ - ‖w‖| ≤ ‖blochOffDiag v w k‖ := by
  have hw : ‖star w * Complex.exp (-Complex.I * (k : ℂ))‖ = ‖w‖ := by
    rw [norm_mul, norm_star, norm_exp_neg_I_mul, mul_one]
  have htri : |‖v‖ - ‖-(star w * Complex.exp (-Complex.I * (k : ℂ)))‖| ≤
      ‖v - (-(star w * Complex.exp (-Complex.I * (k : ℂ))))‖ :=
    abs_norm_sub_norm_le v (-(star w * Complex.exp (-Complex.I * (k : ℂ))))
  rw [norm_neg, hw, sub_neg_eq_add] at htri
  exact htri

/-- If $|v| \neq |w|$, the bulk SSH Hamiltonian has an open spectral gap:
$|h_{v,w}(k)| = \|\mathbf{d}(k)\| > 0$ uniformly for all $k \in \mathbb{R}$. -/
theorem spectral_gap_pos {v w : ℂ} (hne : ‖v‖ ≠ ‖w‖) (k : ℝ) :
    0 < ‖blochOffDiag v w k‖ := by
  have hpos : 0 < |‖v‖ - ‖w‖| := abs_pos.2 (sub_ne_zero.2 hne)
  exact hpos.trans_le (norm_blochOffDiag_ge v w k)

theorem dVecNormSq_pos {v w : ℂ} (hne : ‖v‖ ≠ ‖w‖) (k : ℝ) :
    0 < dVecNormSq v w k := by
  rw [dVecNormSq_eq_norm_sq]
  exact pow_pos (spectral_gap_pos hne k) 2

theorem blochOffDiag_ne_zero {v w : ℂ} (hne : ‖v‖ ≠ ‖w‖) (k : ℝ) :
    blochOffDiag v w k ≠ 0 :=
  norm_pos_iff.1 (spectral_gap_pos hne k)

/-! ### Winding Number via Complex Circle Integrals -/

/-- The complex winding integral
$W(v, w) = -\frac{1}{2\pi i} \int_0^{2\pi} \frac{h'_{v,w}(k)}{h_{v,w}(k)}\,dk$. -/
def windingIntegral (v w : ℂ) : ℂ :=
  -(2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ∫ k in (0 : ℝ)..(2 * Real.pi),
      deriv (blochOffDiag v w) k / blochOffDiag v w k

/-- The integer topological invariant (winding number) $\nu(v, w) \in \mathbb{Z}$, extracted
directly from the contour integral $W(v, w)$. -/
def windingNumber (v w : ℂ) : ℤ :=
  round (windingIntegral v w).re

lemma hasDerivAt_blochOffDiag (v w : ℂ) (k : ℝ) :
    HasDerivAt (blochOffDiag v w)
      (-Complex.I * (star w * Complex.exp (-Complex.I * (k : ℂ)))) k := by
  have h1 : HasDerivAt (fun t : ℝ => -Complex.I * (t : ℂ)) (-Complex.I) k := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := k)).const_mul (-Complex.I)
  have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (t : ℂ)))
      (Complex.exp (-Complex.I * (k : ℂ)) * (-Complex.I)) k := h1.cexp
  have h3 := (h2.const_mul (star w)).const_add v
  have hfun : (fun x : ℝ => v + star w * Complex.exp (-Complex.I * (x : ℂ))) = blochOffDiag v w := rfl
  rw [hfun] at h3
  convert h3 using 1
  ring

lemma deriv_blochOffDiag (v w : ℂ) (k : ℝ) :
    deriv (blochOffDiag v w) k =
      -Complex.I * (star w * Complex.exp (-Complex.I * (k : ℂ))) :=
  (hasDerivAt_blochOffDiag v w k).deriv

private lemma continuous_blochOffDiag (v w : ℂ) : Continuous (blochOffDiag v w) := by
  unfold blochOffDiag
  fun_prop

/-- Reduction of the conjugate of $W(v, w)$ to the standard positively oriented complex
circle integral $\frac{1}{2\pi i} \oint_{\mathcal{C}(\overline{v}, |w|)} z^{-1}\,dz$. -/
lemma star_windingIntegral_eq_circleIntegral {v w : ℂ} (hne : ‖v‖ ≠ ‖w‖) :
    star (windingIntegral v w) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * (∮ z in C(star v, ‖w‖), z⁻¹) := by
  by_cases hw : w = 0
  · subst hw
    simp [windingIntegral, deriv_blochOffDiag, circleIntegral.integral_radius_zero]
  · -- Rewrite `star (windingIntegral v w)` by pushing `star` inside the interval integral
    have hint_integrable : IntervalIntegrable
        (fun k : ℝ => deriv (blochOffDiag v w) k / blochOffDiag v w k)
        volume (0 : ℝ) (2 * Real.pi) := by
      have hcont : Continuous (fun k : ℝ => deriv (blochOffDiag v w) k / blochOffDiag v w k) := by
        have hnum : Continuous (fun k : ℝ => deriv (blochOffDiag v w) k) := by
          simp_rw [deriv_blochOffDiag]
          fun_prop
        exact hnum.div (continuous_blochOffDiag v w) (blochOffDiag_ne_zero hne)
      exact hcont.intervalIntegrable _ _
    have hint_star :
        star (∫ k in (0 : ℝ)..(2 * Real.pi),
          deriv (blochOffDiag v w) k / blochOffDiag v w k) =
        ∫ k in (0 : ℝ)..(2 * Real.pi),
          star (deriv (blochOffDiag v w) k / blochOffDiag v w k) := by
      simpa using (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
        hint_integrable).symm
    have hconst : (starRingEnd ℂ) (-(2 * Real.pi * Complex.I : ℂ)⁻¹) =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ := by
      simp [Complex.conj_ofReal, map_ofNat]
    have hmul : star (windingIntegral v w) =
        (starRingEnd ℂ) (-(2 * Real.pi * Complex.I : ℂ)⁻¹) *
        star (∫ k in (0 : ℝ)..(2 * Real.pi),
          deriv (blochOffDiag v w) k / blochOffDiag v w k) := by
      exact map_mul (starRingEnd ℂ) _ _
    rw [hmul, hconst, hint_star]
    apply congrArg ((2 * Real.pi * Complex.I : ℂ)⁻¹ * ·)
    -- Identify the integrand with the shifted `circleMap (star v) ‖w‖` integrand
    set θ₀ : ℝ := Complex.arg w
    have hw_polar : (‖w‖ : ℂ) * Complex.exp (θ₀ * Complex.I) = w :=
      Complex.norm_mul_exp_arg_mul_I w
    have hexp_conj : ∀ k : ℝ, star (Complex.exp (-Complex.I * (k : ℂ))) =
        Complex.exp ((k : ℂ) * Complex.I) := by
      intro k
      change (starRingEnd ℂ) (Complex.exp (-Complex.I * (k : ℂ))) = _
      rw [← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofReal]
      ring
    have hmap : ∀ k : ℝ,
        star (blochOffDiag v w k) = circleMap (star v) ‖w‖ (k + θ₀) := by
      intro k
      simp only [blochOffDiag, circleMap, star_add, star_mul', star_star, hexp_conj]
      conv_lhs => rw [← hw_polar]
      push_cast
      rw [add_mul, Complex.exp_add]
      ring
    have hderiv_map : ∀ k : ℝ,
        star (deriv (blochOffDiag v w) k) =
          deriv (circleMap (star v) ‖w‖) (k + θ₀) := by
      intro k
      rw [deriv_blochOffDiag, deriv_circleMap]
      simp only [circleMap, zero_add, star_mul', star_neg, star_star, hexp_conj]
      conv_lhs => rw [← hw_polar]
      push_cast
      rw [add_mul, Complex.exp_add]
      have hI : star Complex.I = -Complex.I := Complex.conj_I
      rw [hI]
      ring
    have hint_eq :
        (fun k : ℝ => star (deriv (blochOffDiag v w) k / blochOffDiag v w k)) =
        fun k : ℝ =>
          deriv (circleMap (star v) ‖w‖) (k + θ₀) • (circleMap (star v) ‖w‖ (k + θ₀))⁻¹ := by
      funext k
      rw [star_div₀, hmap k, hderiv_map k, div_eq_mul_inv, smul_eq_mul]
    rw [hint_eq]
    -- Use 2π-periodicity to shift the integration interval `[θ₀, θ₀ + 2π]` back to `[0, 2π]`
    let F : ℝ → ℂ := fun θ =>
      deriv (circleMap (star v) ‖w‖) θ • (circleMap (star v) ‖w‖ θ)⁻¹
    have hper : Function.Periodic F (2 * Real.pi) := by
      intro θ
      simp only [F, deriv_circleMap, circleMap]
      have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [hexp]
    change (∫ k in (0 : ℝ)..(2 * Real.pi), F (k + θ₀)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ
    rw [intervalIntegral.integral_comp_add_right F θ₀, zero_add, add_comm (2 * Real.pi) θ₀]
    simpa only [zero_add] using hper.intervalIntegral_add_eq θ₀ 0

/-- Evaluation of the winding integral in the **topological phase** $|v| < |w|$: $W(v, w) = 1$. -/
theorem windingIntegral_of_lt {v w : ℂ} (h : ‖v‖ < ‖w‖) :
    windingIntegral v w = 1 := by
  have hmem : (0 : ℂ) ∈ Metric.ball (star v) ‖w‖ := by
    rw [Metric.mem_ball, dist_zero_left, norm_star]
    exact h
  have hci : (∮ z in C(star v, ‖w‖), z⁻¹) = 2 * Real.pi * Complex.I := by
    simpa only [sub_zero] using circleIntegral.integral_sub_inv_of_mem_ball hmem
  have hstar := star_windingIntegral_eq_circleIntegral h.ne
  rw [hci] at hstar
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [inv_mul_cancel₀ h2piI] at hstar
  have := congrArg star hstar
  simpa using this

/-- Evaluation of the winding integral in the **trivial phase** $|v| > |w|$: $W(v, w) = 0$. -/
theorem windingIntegral_of_gt {v w : ℂ} (h : ‖w‖ < ‖v‖) :
    windingIntegral v w = 0 := by
  have h0_not_mem : ∀ z ∈ Metric.closedBall (star v) ‖w‖, z ≠ 0 := by
    intro z hz hz0
    subst hz0
    rw [Metric.mem_closedBall, dist_zero_left, norm_star] at hz
    linarith
  have hdiff : DiffContOnCl ℂ (fun z : ℂ => z⁻¹) (Metric.ball (star v) ‖w‖) := by
    refine ⟨?_, ?_⟩
    · intro z hz
      exact (differentiableAt_inv (h0_not_mem z (Metric.ball_subset_closedBall hz))).differentiableWithinAt
    · intro z hz
      have hz' : z ∈ Metric.closedBall (star v) ‖w‖ := Metric.closure_ball_subset_closedBall hz
      exact (continuousAt_inv₀ (h0_not_mem z hz')).continuousWithinAt
  have hci : (∮ z in C(star v, ‖w‖), z⁻¹) = 0 :=
    hdiff.circleIntegral_eq_zero (norm_nonneg w)
  have hstar := star_windingIntegral_eq_circleIntegral h.ne'
  rw [hci, mul_zero] at hstar
  have := congrArg star hstar
  simpa using this

/-- Topological phase: for $|v| < |w|$, the bulk winding number is $\nu(v, w) = 1$. -/
theorem windingNumber_of_lt {v w : ℂ} (h : ‖v‖ < ‖w‖) :
    windingNumber v w = 1 := by
  simp [windingNumber, windingIntegral_of_lt h]

/-- Trivial phase: for $|v| > |w|$, the bulk winding number is $\nu(v, w) = 0$. -/
theorem windingNumber_of_gt {v w : ℂ} (h : ‖w‖ < ‖v‖) :
    windingNumber v w = 0 := by
  simp [windingNumber, windingIntegral_of_gt h]

/-- Consistency: whenever the gap is open ($|v| \neq |w|$), the contour integral equals the
integer winding number $\nu(v, w)$. -/
theorem windingIntegral_eq_windingNumber {v w : ℂ} (hne : ‖v‖ ≠ ‖w‖) :
    windingIntegral v w = (windingNumber v w : ℂ) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [windingIntegral_of_lt hlt, windingNumber_of_lt hlt]; simp
  · rw [windingIntegral_of_gt hgt, windingNumber_of_gt hgt]; simp

end SSHBulkBoundary

end
