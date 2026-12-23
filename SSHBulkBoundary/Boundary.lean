import SSHBulkBoundary.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Milestone 3: Boundary Theory (Edge Zero Modes on the Half-Infinite Chain)

This file formalizes the boundary spectrum at zero energy ($\ker H_{v,w}$) on
$\ell^2(\mathbb{N}, \mathbb{C}^2)$:
* Exact componentwise recurrence characterization of $\ker H_{v,w}$ (`mem_ker_iff`).
* Cumulative hopping ratio `cumulRatio` and sublattice decoupling lemmas for both uniform and
  disordered chains.
* Explicit construction of the edge zero mode `edgeZeroMode` and its unit-norm version
  `normalizedEdgeZeroMode` for $|v| < |w|$, proof of exponential localization
  $\|\psi_0(n)\| = e^{-n/\xi}$ with $\xi = 1/\ln(|w|/|v|)$, chirality $\Gamma\psi_0 = +\psi_0$,
  and uniqueness $\ker H_{v,w} = \operatorname{span}_{\mathbb{C}}\{\psi_0\}$
  ($\dim_{\mathbb{C}} \ker H_{v,w} = 1$).
* Absence of normalizable zero modes for $|v| > |w|$: $\ker H_{v,w} = \bot$
  ($\dim_{\mathbb{C}} \ker H_{v,w} = 0$).
-/

noncomputable section

open scoped ENNReal

namespace SSHBulkBoundary

/-! ### Componentwise Kernel Characterization & Recurrences -/

/-- Exact componentwise characterization of $\psi \in \ker H_{v,w}$ for arbitrary bounded
hoppings `h`. -/
lemma mem_ker_iff (h : BoundedHoppings) (ψ : SSHSpace) :
    ψ ∈ LinearMap.ker (disorderedHamiltonian h).toLinearMap ↔
      h.v 0 * ampB ψ 0 = 0 ∧
      (∀ n, h.v (n + 1) * ampB ψ (n + 1) + star (h.w n) * ampB ψ n = 0) ∧
      (∀ n, star (h.v n) * ampA ψ n + h.w n * ampA ψ (n + 1) = 0) := by
  rw [LinearMap.mem_ker]
  change disorderedHamiltonian h ψ = 0 ↔ _
  constructor
  · intro hψ
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg (fun φ => ampA φ 0) hψ
      simpa using this
    · intro n
      have := congrArg (fun φ => ampA φ (n + 1)) hψ
      simpa using this
    · intro n
      have := congrArg (fun φ => ampB φ n) hψ
      simpa using this
  · rintro ⟨h0, hA, hB⟩
    apply ssh_ext
    · intro n
      cases n with
      | zero => simpa using h0
      | succ k => simpa using hA k
    · intro n
      simpa using hB n

/-- Cumulative hopping ratio $P_n = \prod_{j=0}^{n-1} (-\overline{v_j} / w_j)$ governing
the $A$-sublattice amplitude of any zero-energy eigenstate. -/
def cumulRatio (h : BoundedHoppings) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (-(star (h.v j)) / h.w j)

@[simp] lemma cumulRatio_zero (h : BoundedHoppings) : cumulRatio h 0 = 1 := by
  simp [cumulRatio]

lemma cumulRatio_succ (h : BoundedHoppings) (n : ℕ) :
    cumulRatio h (n + 1) = cumulRatio h n * (-(star (h.v n)) / h.w n) := by
  rw [cumulRatio, cumulRatio, Finset.prod_range_succ]

lemma cumulRatio_uniform (v w : ℂ) (n : ℕ) :
    cumulRatio (uniformHoppings v w) n = (-(star v) / w) ^ n := by
  simp only [cumulRatio, uniformHoppings, Finset.prod_const, Finset.card_range]

lemma norm_cumulRatio (h : BoundedHoppings) (n : ℕ) :
    ‖cumulRatio h n‖ = ∏ j ∈ Finset.range n, (‖h.v j‖ / ‖h.w j‖) := by
  simp [cumulRatio, norm_prod]

/-- Every zero mode satisfies $\psi_A(n) = P_n \psi_A(0)$ whenever $w_j \neq 0$ for all $j$. -/
lemma ampA_eq_cumulRatio_mul (h : BoundedHoppings) (hw : ∀ n, h.w n ≠ 0)
    {ψ : SSHSpace} (hψ : ψ ∈ LinearMap.ker (disorderedHamiltonian h).toLinearMap) (n : ℕ) :
    ampA ψ n = cumulRatio h n * ampA ψ 0 := by
  have hB := ((mem_ker_iff h ψ).1 hψ).2.2
  induction n with
  | zero => simp
  | succ k ih =>
    have hk := hB k
    have hstep : ampA ψ (k + 1) = (-(star (h.v k)) / h.w k) * ampA ψ k := by
      have h1 : h.w k * ampA ψ (k + 1) = -(star (h.v k) * ampA ψ k) := eq_neg_of_add_eq_zero_right hk
      rw [div_mul_eq_mul_div, eq_div_iff (hw k)]
      linear_combination h1
    rw [hstep, ih, cumulRatio_succ]
    ring

/-- If $v_n \neq 0$ for all $n$, every zero mode has vanishing $B$-sublattice amplitude. -/
lemma ampB_eq_zero_of_v_ne_zero (h : BoundedHoppings) (hv : ∀ n, h.v n ≠ 0)
    {ψ : SSHSpace} (hψ : ψ ∈ LinearMap.ker (disorderedHamiltonian h).toLinearMap) (n : ℕ) :
    ampB ψ n = 0 := by
  rcases (mem_ker_iff h ψ).1 hψ with ⟨h0, hA, _⟩
  induction n with
  | zero =>
    exact (mul_eq_zero.1 h0).resolve_left (hv 0)
  | succ k ih =>
    have hk := hA k
    rw [ih, mul_zero, add_zero] at hk
    exact (mul_eq_zero.1 hk).resolve_left (hv (k + 1))

/-- For a uniform chain with $(v, w) \neq (0, 0)$, every zero mode has $\psi_B \equiv 0$. -/
lemma ampB_eq_zero_of_uniform {v w : ℂ} (hne : v ≠ 0 ∨ w ≠ 0)
    {ψ : SSHSpace} (hψ : ψ ∈ LinearMap.ker (sshHamiltonian v w).toLinearMap) (n : ℕ) :
    ampB ψ n = 0 := by
  by_cases hv : v ≠ 0
  · exact ampB_eq_zero_of_v_ne_zero (uniformHoppings v w) (fun _ => hv) hψ n
  · push Not at hv
    have hw : w ≠ 0 := hne.resolve_left (not_not.2 hv)
    have hA := ((mem_ker_iff (uniformHoppings v w) ψ).1 hψ).2.1 n
    simp only [uniformHoppings, hv, zero_mul, zero_add] at hA
    have hsw : star w ≠ 0 := by simpa using hw
    exact (mul_eq_zero.1 hA).resolve_left hsw

/-- General backward-decay vanishing lemma: if $w_n \neq 0$ for all $n$ and the partial ratio
products $\prod_{j=n+1}^{n+k} |v_j/w_j| \to 0$ as $k \to \infty$, then every $\ell^2$ zero mode
has $\psi_B \equiv 0$ (even if some $v_j = 0$). -/
lemma ampB_eq_zero_of_prod_tendsto_zero (h : BoundedHoppings) (hw : ∀ n, h.w n ≠ 0)
    (hlim : ∀ n, Filter.Tendsto
      (fun k => ∏ j ∈ Finset.Ico (n + 1) (n + 1 + k), (‖h.v j‖ / ‖h.w j‖))
      Filter.atTop (nhds 0))
    {ψ : SSHSpace} (hψ : ψ ∈ LinearMap.ker (disorderedHamiltonian h).toLinearMap) (n : ℕ) :
    ampB ψ n = 0 := by
  have hA := ((mem_ker_iff h ψ).1 hψ).2.1
  have hrec : ∀ k : ℕ,
      ‖h.w n‖ * ‖ampB ψ n‖ =
        (∏ j ∈ Finset.Ico (n + 1) (n + 1 + k), (‖h.v j‖ / ‖h.w j‖)) *
          (‖h.w (n + k)‖ * ‖ampB ψ (n + k)‖) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hA (n + k)
      have hstep_eq : star (h.w (n + k)) * ampB ψ (n + k) =
          -(h.v (n + k + 1) * ampB ψ (n + k + 1)) := eq_neg_of_add_eq_zero_right hk
      have hstep_norm : ‖h.w (n + k)‖ * ‖ampB ψ (n + k)‖ =
          (‖h.v (n + k + 1)‖ / ‖h.w (n + k + 1)‖) *
            (‖h.w (n + k + 1)‖ * ‖ampB ψ (n + k + 1)‖) := by
        have hwnz : ‖h.w (n + k + 1)‖ ≠ 0 := norm_ne_zero_iff.2 (hw (n + k + 1))
        have hnm := congrArg norm hstep_eq
        simp only [norm_mul, norm_star, norm_neg] at hnm
        rw [hnm]
        field_simp [hwnz]
      have hprod : ∏ j ∈ Finset.Ico (n + 1) (n + 1 + (k + 1)), (‖h.v j‖ / ‖h.w j‖) =
          (∏ j ∈ Finset.Ico (n + 1) (n + 1 + k), (‖h.v j‖ / ‖h.w j‖)) *
            (‖h.v (n + k + 1)‖ / ‖h.w (n + k + 1)‖) := by
        have hle : n + 1 ≤ n + 1 + k := Nat.le_add_right _ _
        have heq : n + 1 + (k + 1) = (n + 1 + k) + 1 := by omega
        rw [heq, Finset.prod_Ico_succ_top hle]
        have hidx : n + 1 + k = n + k + 1 := by omega
        rw [hidx]
      rw [ih, hstep_norm, hprod]
      have hidx : n + (k + 1) = n + k + 1 := by omega
      rw [hidx]
      ring
  have hle_seq : ∀ k : ℕ,
      ‖h.w n‖ * ‖ampB ψ n‖ ≤
        (∏ j ∈ Finset.Ico (n + 1) (n + 1 + k), (‖h.v j‖ / ‖h.w j‖)) *
          (h.boundW * ‖ψ‖) := by
    intro k
    rw [hrec k]
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.Ico (n + 1) (n + 1 + k), (‖h.v j‖ / ‖h.w j‖) :=
      Finset.prod_nonneg (fun j _ => div_nonneg (norm_nonneg _) (norm_nonneg _))
    refine mul_le_mul_of_nonneg_left ?_ hprod_nn
    exact mul_le_mul (h.norm_w_le (n + k)) (ampB_norm_le ψ (n + k)) (norm_nonneg _) h.boundW_nonneg
  have htend : Filter.Tendsto
      (fun k => (∏ j ∈ Finset.Ico (n + 1) (n + 1 + k), (‖h.v j‖ / ‖h.w j‖)) * (h.boundW * ‖ψ‖))
      Filter.atTop (nhds 0) := by
    simpa using (hlim n).mul_const (h.boundW * ‖ψ‖)
  have hle0 : ‖h.w n‖ * ‖ampB ψ n‖ ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle_seq
  have hnn : 0 ≤ ‖h.w n‖ * ‖ampB ψ n‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have heq0 : ‖h.w n‖ * ‖ampB ψ n‖ = 0 := le_antisymm hle0 hnn
  have hwnz : ‖h.w n‖ ≠ 0 := norm_ne_zero_iff.2 (hw n)
  exact norm_eq_zero.1 ((mul_eq_zero.1 heq0).resolve_left hwnz)

/-! ### Explicit Edge Zero Mode for $|v| < |w|$ (Topological Phase) -/

private lemma ratio_sq_lt_one {v w : ℂ} (h : ‖v‖ < ‖w‖) : (‖v‖ / ‖w‖) ^ 2 < 1 := by
  have hwpos : 0 < ‖w‖ := (norm_nonneg v).trans_lt h
  have hr_lt : ‖v‖ / ‖w‖ < 1 := (div_lt_one hwpos).2 h
  have hr_nn : 0 ≤ ‖v‖ / ‖w‖ := div_nonneg (norm_nonneg v) hwpos.le
  nlinarith

private lemma summable_edge_mode_sq {v w : ℂ} (h : ‖v‖ < ‖w‖) :
    Summable (fun n : ℕ => ‖cellVec ((-(star v) / w) ^ n) 0‖ ^ 2) := by
  have hterm : (fun n : ℕ => ‖cellVec ((-(star v) / w) ^ n) 0‖ ^ 2) =
      fun n : ℕ => ((‖v‖ / ‖w‖) ^ 2) ^ n := by
    funext n
    rw [norm_sq_cellVec, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero,
      norm_pow, norm_div, norm_neg, norm_star, ← pow_mul, mul_comm n 2, pow_mul]
  rw [hterm]
  exact summable_geometric_of_lt_one (sq_nonneg _) (ratio_sq_lt_one h)

/-- Explicit unnormalized edge zero mode $|\psi_0\rangle \in \ell^2(\mathbb{N}, \mathbb{C}^2)$
for $|v| < |w|$: $\psi_{0,A}(n) = (-\overline{v}/w)^n$, $\psi_{0,B}(n) = 0$. -/
def edgeZeroMode {v w : ℂ} (h : ‖v‖ < ‖w‖) : SSHSpace :=
  ⟨fun n => cellVec ((-(star v) / w) ^ n) 0, by
    apply memℓp_gen
    simpa using summable_edge_mode_sq h⟩

@[simp] lemma edgeZeroMode_ampA {v w : ℂ} (h : ‖v‖ < ‖w‖) (n : ℕ) :
    ampA (edgeZeroMode h) n = (-(star v) / w) ^ n := rfl

@[simp] lemma edgeZeroMode_ampB {v w : ℂ} (h : ‖v‖ < ‖w‖) (n : ℕ) :
    ampB (edgeZeroMode h) n = 0 := rfl

lemma edgeZeroMode_ne_zero {v w : ℂ} (h : ‖v‖ < ‖w‖) : edgeZeroMode h ≠ 0 := by
  intro h0
  have := congrArg (fun φ => ampA φ 0) h0
  simp at this

/-- Exact squared $\ell^2$-norm of the unnormalized edge zero mode:
$\|\psi_0\|^2 = (1 - |v/w|^2)^{-1}$. -/
theorem edgeZeroMode_norm_sq {v w : ℂ} (h : ‖v‖ < ‖w‖) :
    ‖edgeZeroMode h‖ ^ 2 = (1 - (‖v‖ / ‖w‖) ^ 2)⁻¹ := by
  rw [norm_sq_eq_tsum_site]
  have hterm : (fun n : ℕ => ‖edgeZeroMode h n‖ ^ 2) =
      fun n : ℕ => ((‖v‖ / ‖w‖) ^ 2) ^ n := by
    funext n
    change ‖cellVec ((-(star v) / w) ^ n) 0‖ ^ 2 = _
    rw [norm_sq_cellVec, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero,
      norm_pow, norm_div, norm_neg, norm_star, ← pow_mul, mul_comm n 2, pow_mul]
  rw [hterm]
  exact tsum_geometric_of_lt_one (sq_nonneg _) (ratio_sq_lt_one h)

/-- Unit-norm edge zero mode $|\hat{\psi}_0\rangle = \sqrt{1 - |v/w|^2}\,|\psi_0\rangle$. -/
def normalizedEdgeZeroMode {v w : ℂ} (h : ‖v‖ < ‖w‖) : SSHSpace :=
  ((Real.sqrt (1 - (‖v‖ / ‖w‖) ^ 2) : ℝ) : ℂ) • edgeZeroMode h

theorem normalizedEdgeZeroMode_norm {v w : ℂ} (h : ‖v‖ < ‖w‖) :
    ‖normalizedEdgeZeroMode h‖ = 1 := by
  have hpos : 0 < 1 - (‖v‖ / ‖w‖) ^ 2 := sub_pos.2 (ratio_sq_lt_one h)
  have hsq : ‖normalizedEdgeZeroMode h‖ ^ 2 = 1 := by
    rw [normalizedEdgeZeroMode, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hpos.le, edgeZeroMode_norm_sq h, mul_inv_cancel₀ hpos.ne']
  nlinarith [norm_nonneg (normalizedEdgeZeroMode h)]

/-- The edge zero mode lies in $\ker H_{v,w}$: $H_{v,w}|\psi_0\rangle = 0$. -/
theorem edgeZeroMode_mem_ker {v w : ℂ} (h : ‖v‖ < ‖w‖) :
    edgeZeroMode h ∈ LinearMap.ker (sshHamiltonian v w).toLinearMap := by
  rw [sshHamiltonian, mem_ker_iff]
  have hw : w ≠ 0 := by
    intro hw0
    subst hw0
    simp only [norm_zero] at h
    exact not_lt_of_ge (norm_nonneg v) h
  refine ⟨by simp, fun n => by simp, fun n => ?_⟩
  simp only [uniformHoppings, edgeZeroMode_ampA, pow_succ]
  field_simp [hw]
  ring

theorem normalizedEdgeZeroMode_mem_ker {v w : ℂ} (h : ‖v‖ < ‖w‖) :
    normalizedEdgeZeroMode h ∈ LinearMap.ker (sshHamiltonian v w).toLinearMap :=
  Submodule.smul_mem _ _ (edgeZeroMode_mem_ker h)

/-- The edge zero mode is a $+1$-eigenstate of the chiral operator: $\Gamma|\psi_0\rangle = +|\psi_0\rangle$. -/
theorem edgeZeroMode_chiral {v w : ℂ} (h : ‖v‖ < ‖w‖) :
    chiralOp (edgeZeroMode h) = edgeZeroMode h := by
  apply ssh_ext <;> intro n <;> simp

/-- Localization length $\xi = 1 / \ln(|w|/|v|)$ of the edge zero mode. -/
def localizationLength (v w : ℂ) : ℝ :=
  (Real.log (‖w‖ / ‖v‖))⁻¹

theorem localizationLength_pos {v w : ℂ} (h : ‖v‖ < ‖w‖) (hv : v ≠ 0) :
    0 < localizationLength v w := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hgt : 1 < ‖w‖ / ‖v‖ := (one_lt_div hvpos).2 h
  exact inv_pos.2 (Real.log_pos hgt)

/-- Exponential localization at the boundary: for $0 < |v| < |w|$,
$\|\psi_0(n)\| = e^{-n/\xi}$ with $\xi = 1/\ln(|w|/|v|)$. -/
theorem edgeZeroMode_exp_decay {v w : ℂ} (h : ‖v‖ < ‖w‖) (hv : v ≠ 0) (n : ℕ) :
    ‖edgeZeroMode h n‖ = Real.exp (-(n : ℝ) / localizationLength v w) := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hwpos : 0 < ‖w‖ := hvpos.trans h
  have hnorm : ‖edgeZeroMode h n‖ = (‖v‖ / ‖w‖) ^ n := by
    have hsq : ‖edgeZeroMode h n‖ ^ 2 = ((‖v‖ / ‖w‖) ^ n) ^ 2 := by
      change ‖cellVec ((-(star v) / w) ^ n) 0‖ ^ 2 = _
      rw [norm_sq_cellVec, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero,
        norm_pow, norm_div, norm_neg, norm_star]
    have hnn : 0 ≤ (‖v‖ / ‖w‖) ^ n := pow_nonneg (div_nonneg hvpos.le hwpos.le) n
    nlinarith [norm_nonneg (edgeZeroMode h n)]
  rw [hnorm, localizationLength, div_inv_eq_mul]
  have hlog : -(n : ℝ) * Real.log (‖w‖ / ‖v‖) = Real.log ((‖v‖ / ‖w‖) ^ n) := by
    rw [Real.log_pow, Real.log_div hwpos.ne' hvpos.ne', Real.log_div hvpos.ne' hwpos.ne']
    ring
  rw [hlog, Real.exp_log (pow_pos (div_pos hvpos hwpos) n)]

/-- Uniqueness in the topological phase: for $|v| < |w|$, $\ker H_{v,w}$ is the 1-dimensional
subspace spanned by `edgeZeroMode h`. -/
theorem ker_eq_span_of_lt {v w : ℂ} (h : ‖v‖ < ‖w‖) :
    LinearMap.ker (sshHamiltonian v w).toLinearMap = Submodule.span ℂ {edgeZeroMode h} := by
  have hw : w ≠ 0 := by
    intro hw0; subst hw0; simp only [norm_zero] at h
    exact not_lt_of_ge (norm_nonneg v) h
  ext ψ
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hψ
    refine ⟨ampA ψ 0, ?_⟩
    apply ssh_ext <;> intro n
    · rw [ampA_smul, edgeZeroMode_ampA,
        ampA_eq_cumulRatio_mul (uniformHoppings v w) (fun _ => hw) hψ n, cumulRatio_uniform]
      ring
    · rw [ampB_smul, edgeZeroMode_ampB, mul_zero,
        ampB_eq_zero_of_uniform (Or.inr hw) hψ n]
  · rintro ⟨c, rfl⟩
    exact Submodule.smul_mem _ c (edgeZeroMode_mem_ker h)

/-- Dimension of the zero-mode space in the topological phase ($|v| < |w|$):
$\dim_{\mathbb{C}}(\ker H_{v,w}) = 1$. -/
theorem finrank_ker_of_lt {v w : ℂ} (h : ‖v‖ < ‖w‖) :
    Module.finrank ℂ (LinearMap.ker (sshHamiltonian v w).toLinearMap) = 1 := by
  rw [ker_eq_span_of_lt h, finrank_span_singleton (edgeZeroMode_ne_zero h)]

/-! ### Absence of Zero Modes for $|v| > |w|$ (Trivial Phase) -/

/-- In the trivial phase ($|v| > |w|$), no nonzero normalizable zero mode exists:
$\ker H_{v,w} = \{0\}$. -/
theorem ker_eq_bot_of_gt {v w : ℂ} (h : ‖w‖ < ‖v‖) :
    LinearMap.ker (sshHamiltonian v w).toLinearMap = ⊥ := by
  have hv : v ≠ 0 := by
    intro hv0; subst hv0; simp only [norm_zero] at h
    exact not_lt_of_ge (norm_nonneg w) h
  rw [Submodule.eq_bot_iff]
  intro ψ hψ
  have hB : ∀ n, ampB ψ n = 0 := ampB_eq_zero_of_uniform (Or.inl hv) hψ
  have hA : ∀ n, ampA ψ n = 0 := by
    by_cases hw : w = 0
    · intro n
      have hrec := ((mem_ker_iff (uniformHoppings v w) ψ).1 hψ).2.2 n
      simp only [uniformHoppings, hw, zero_mul, add_zero] at hrec
      have hsv : star v ≠ 0 := by simpa using hv
      exact (mul_eq_zero.1 hrec).resolve_left hsv
    · have hA0 : ampA ψ 0 = 0 := by
        by_contra hne0
        have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw
        have hgt1 : 1 ≤ ‖v‖ / ‖w‖ := le_of_lt ((one_lt_div hwpos).2 h)
        have hge : ∀ n : ℕ, ‖ampA ψ 0‖ ≤ ‖ampA ψ n‖ := by
          intro n
          rw [ampA_eq_cumulRatio_mul (uniformHoppings v w) (fun _ => hw) hψ n,
            cumulRatio_uniform, norm_mul, norm_pow, norm_div, norm_neg, norm_star]
          have hpow : 1 ≤ (‖v‖ / ‖w‖) ^ n := one_le_pow₀ hgt1
          nlinarith [norm_nonneg (ampA ψ 0)]
        have hle0 : ‖ampA ψ 0‖ ≤ 0 :=
          le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_ampA_zero ψ) hge
        exact hne0 (norm_eq_zero.1 (le_antisymm hle0 (norm_nonneg _)))
      intro n
      rw [ampA_eq_cumulRatio_mul (uniformHoppings v w) (fun _ => hw) hψ n, hA0, mul_zero]
  exact ssh_ext hA hB

/-- Dimension of the zero-mode space in the trivial phase ($|v| > |w|$):
$\dim_{\mathbb{C}}(\ker H_{v,w}) = 0$. -/
theorem finrank_ker_of_gt {v w : ℂ} (h : ‖w‖ < ‖v‖) :
    Module.finrank ℂ (LinearMap.ker (sshHamiltonian v w).toLinearMap) = 0 := by
  rw [ker_eq_bot_of_gt h, finrank_bot]

end SSHBulkBoundary

end
