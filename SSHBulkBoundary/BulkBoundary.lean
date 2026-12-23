import SSHBulkBoundary.Bulk
import SSHBulkBoundary.Boundary

/-!
# Milestone 4: Bulk-Boundary Correspondence & Chiral-Symmetric Disorder Robustness

This file combines Milestones 1–3 to prove:
1. **Main Theorem (`bulk_boundary_correspondence`)**: For all $v, w \in \mathbb{C}$ (and
   in particular $v, w \in \mathbb{R}$) with open bulk gap ($|v| \neq |w|$),
   $$\dim_{\mathbb{C}}(\ker H_{v,w}) = \nu(v, w) \in \{0, 1\}.$$
2. **Chiral Index Theorem (`bulk_boundary_correspondence_chiral_index`)**: Every zero mode
   has positive chirality ($\Gamma \psi = +\psi$), so
   $$\dim_{\mathbb{C}}(\ker H_{v,w} \cap \ker(\Gamma - I))
     - \dim_{\mathbb{C}}(\ker H_{v,w} \cap \ker(\Gamma + I)) = \nu(v, w).$$
3. **Exact Stability Criterion under Chiral-Symmetric Disorder** (`disordered_ker_finrank_eq_one`,
   `disordered_ker_finrank_eq_zero`): Characterization of $\dim_{\mathbb{C}}(\ker H_{v,w})$ for
   arbitrary bounded site-dependent hoppings $v_n, w_n : \mathbb{N} \to \mathbb{C}$ in terms of
   $\sum_{n=0}^{\infty} \prod_{j=0}^{n-1} |v_j / w_j|^2 < \infty$.
4. **Uniform & Perturbative Disorder Stability** (`disorder_stability_uniform`,
   `disorder_stability_perturbation`): Persistence of the edge zero mode under arbitrary
   chiral-symmetric disorder satisfying $|v_n| \le r |w_n|$ ($r < 1$) or
   $|v_n - v| \le \delta_v$, $|w_n - w| \le \delta_w$ with $|v| + \delta_v < |w| - \delta_w$.
5. **Logarithmic-Average (Lyapunov Exponent) Stability** (`disorder_stability_lyapunov`,
   `disorder_trivial_lyapunov`): Persistence of the edge zero mode whenever the spatial
   Lyapunov exponent satisfies $\frac{1}{n}\sum_{j=0}^{n-1} \ln |v_j/w_j| \le \gamma < 0$
   for all sufficiently large $n$ — even when $|v_n| > |w_n|$ on infinitely many unit cells!
-/

noncomputable section

open scoped ENNReal

namespace SSHBulkBoundary

/-! ### Main Theorem: Bulk-Boundary Correspondence for the 1D SSH Model -/

/-- **Bulk-Boundary Correspondence (Complex Hoppings)**: Whenever the bulk gap is open
($|v| \neq |w|$), the number of linearly independent normalizable boundary zero modes on
the half-infinite chain equals the bulk topological winding number $\nu(v, w) \in \{0, 1\}$. -/
theorem bulk_boundary_correspondence {v w : ℂ} (hne : ‖v‖ ≠ ‖w‖) :
    (Module.finrank ℂ (LinearMap.ker (sshHamiltonian v w).toLinearMap) : ℤ) = windingNumber v w := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [finrank_ker_of_lt hlt, windingNumber_of_lt hlt]
    rfl
  · rw [finrank_ker_of_gt hgt, windingNumber_of_gt hgt]
    rfl

/-- **Bulk-Boundary Correspondence (Real Hoppings)**: Specialization to real hopping
parameters $v, w \in \mathbb{R}$ with $|v| \neq |w|$. -/
theorem bulk_boundary_correspondence_real {v w : ℝ} (hne : |v| ≠ |w|) :
    (Module.finrank ℂ (LinearMap.ker (sshHamiltonian (v : ℂ) (w : ℂ)).toLinearMap) : ℤ) =
      windingNumber (v : ℂ) (w : ℂ) := by
  apply bulk_boundary_correspondence
  simpa [Complex.norm_real] using hne

/-- Every boundary zero mode of the gapped uniform SSH chain has strictly positive chirality
($\Gamma \psi = +\psi$). -/
theorem ker_chiral_eq_self {v w : ℂ} (hne : ‖v‖ ≠ ‖w‖) {ψ : SSHSpace}
    (hψ : ψ ∈ LinearMap.ker (sshHamiltonian v w).toLinearMap) :
    chiralOp ψ = ψ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [ker_eq_span_of_lt hlt, Submodule.mem_span_singleton] at hψ
    rcases hψ with ⟨c, rfl⟩
    rw [map_smul, edgeZeroMode_chiral hlt]
  · rw [ker_eq_bot_of_gt hgt, Submodule.mem_bot] at hψ
    subst hψ
    simp

/-- **Chiral Index Bulk-Boundary Correspondence**:
$\dim(\ker H \cap \ker(\Gamma - I)) - \dim(\ker H \cap \ker(\Gamma + I)) = \nu(v, w)$. -/
theorem bulk_boundary_correspondence_chiral_index {v w : ℂ} (hne : ‖v‖ ≠ ‖w‖) :
    (Module.finrank ℂ
        ↥(LinearMap.ker (sshHamiltonian v w).toLinearMap ⊓
          LinearMap.ker (chiralOp - ContinuousLinearMap.id ℂ SSHSpace).toLinearMap) : ℤ) -
      (Module.finrank ℂ
        ↥(LinearMap.ker (sshHamiltonian v w).toLinearMap ⊓
          LinearMap.ker (chiralOp + ContinuousLinearMap.id ℂ SSHSpace).toLinearMap) : ℤ) =
      windingNumber v w := by
  have hplus :
      LinearMap.ker (sshHamiltonian v w).toLinearMap ⊓
        LinearMap.ker (chiralOp - ContinuousLinearMap.id ℂ SSHSpace).toLinearMap =
      LinearMap.ker (sshHamiltonian v w).toLinearMap := by
    rw [inf_eq_left]
    intro ψ hψ
    rw [LinearMap.mem_ker]
    change chiralOp ψ - ψ = 0
    rw [ker_chiral_eq_self hne hψ, sub_self]
  have hminus :
      LinearMap.ker (sshHamiltonian v w).toLinearMap ⊓
        LinearMap.ker (chiralOp + ContinuousLinearMap.id ℂ SSHSpace).toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro ψ ⟨hψ1, hψ2⟩
    have hψ1' : ψ ∈ LinearMap.ker (sshHamiltonian v w).toLinearMap := hψ1
    have hψ2' : chiralOp ψ + ψ = 0 := hψ2
    rw [ker_chiral_eq_self hne hψ1'] at hψ2'
    have h2 : (2 : ℂ) • ψ = 0 := by
      simpa [two_smul] using hψ2'
    exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
  rw [hplus, hminus, finrank_bot, Nat.cast_zero, sub_zero]
  exact bulk_boundary_correspondence hne

/-! ### Exact Stability Criterion under Chiral-Symmetric Disorder -/

/-- Explicit zero-energy boundary mode for a disordered chain whenever
$\sum_{n=0}^\infty |P_n|^2 < \infty$, where $P_n = \prod_{j=0}^{n-1}(-\overline{v_j}/w_j)$. -/
def disorderedZeroMode (h : BoundedHoppings)
    (hsum : Summable (fun n => ‖cumulRatio h n‖ ^ 2)) : SSHSpace :=
  ⟨fun n => cellVec (cumulRatio h n) 0, by
    apply memℓp_gen
    have heq : (fun n : ℕ => ‖cellVec (cumulRatio h n) 0‖ ^ (2 : ℝ≥0∞).toReal) =
        fun n : ℕ => ‖cumulRatio h n‖ ^ 2 := by
      funext n
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_sq_cellVec, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), add_zero]
    rw [heq]
    exact hsum⟩

@[simp] lemma disorderedZeroMode_ampA (h : BoundedHoppings)
    (hsum : Summable (fun n => ‖cumulRatio h n‖ ^ 2)) (n : ℕ) :
    ampA (disorderedZeroMode h hsum) n = cumulRatio h n := rfl

@[simp] lemma disorderedZeroMode_ampB (h : BoundedHoppings)
    (hsum : Summable (fun n => ‖cumulRatio h n‖ ^ 2)) (n : ℕ) :
    ampB (disorderedZeroMode h hsum) n = 0 := rfl

lemma disorderedZeroMode_ne_zero (h : BoundedHoppings)
    (hsum : Summable (fun n => ‖cumulRatio h n‖ ^ 2)) :
    disorderedZeroMode h hsum ≠ 0 := by
  intro h0
  have := congrArg (fun φ => ampA φ 0) h0
  simp at this

lemma disorderedZeroMode_chiral (h : BoundedHoppings)
    (hsum : Summable (fun n => ‖cumulRatio h n‖ ^ 2)) :
    chiralOp (disorderedZeroMode h hsum) = disorderedZeroMode h hsum := by
  apply ssh_ext <;> intro n <;> simp

lemma disorderedZeroMode_mem_ker (h : BoundedHoppings) (hw : ∀ n, h.w n ≠ 0)
    (hsum : Summable (fun n => ‖cumulRatio h n‖ ^ 2)) :
    disorderedZeroMode h hsum ∈ LinearMap.ker (disorderedHamiltonian h).toLinearMap := by
  rw [mem_ker_iff]
  refine ⟨by simp, fun n => by simp, fun n => ?_⟩
  simp only [disorderedZeroMode_ampA, cumulRatio_succ]
  have hwnz := hw n
  field_simp [hwnz]
  ring

/-- Exact kernel characterization under chiral-symmetric disorder: if $w_n \neq 0$,
$\sum_n |P_n|^2 < \infty$, and every zero mode has $\psi_B \equiv 0$, then
$\ker H_{v,w} = \operatorname{span}_{\mathbb{C}}\{\psi_0^{\text{dis}}\}$ has dimension $1$. -/
theorem disordered_ker_eq_span (h : BoundedHoppings) (hw : ∀ n, h.w n ≠ 0)
    (hsum : Summable (fun n => ‖cumulRatio h n‖ ^ 2))
    (hBzero : ∀ ψ ∈ LinearMap.ker (disorderedHamiltonian h).toLinearMap, ∀ n, ampB ψ n = 0) :
    LinearMap.ker (disorderedHamiltonian h).toLinearMap = Submodule.span ℂ {disorderedZeroMode h hsum} := by
  ext ψ
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hψ
    refine ⟨ampA ψ 0, ?_⟩
    apply ssh_ext <;> intro n
    · rw [ampA_smul, disorderedZeroMode_ampA, ampA_eq_cumulRatio_mul h hw hψ n]
      ring
    · rw [ampB_smul, disorderedZeroMode_ampB, mul_zero, hBzero ψ hψ n]
  · rintro ⟨c, rfl⟩
    exact Submodule.smul_mem _ c (disorderedZeroMode_mem_ker h hw hsum)

theorem disordered_ker_finrank_eq_one (h : BoundedHoppings) (hw : ∀ n, h.w n ≠ 0)
    (hsum : Summable (fun n => ‖cumulRatio h n‖ ^ 2))
    (hBzero : ∀ ψ ∈ LinearMap.ker (disorderedHamiltonian h).toLinearMap, ∀ n, ampB ψ n = 0) :
    Module.finrank ℂ (LinearMap.ker (disorderedHamiltonian h).toLinearMap) = 1 := by
  rw [disordered_ker_eq_span h hw hsum hBzero,
    finrank_span_singleton (disorderedZeroMode_ne_zero h hsum)]

/-- Absence of zero modes in the disordered trivial regime: if $v_n, w_n \neq 0$ for all $n$
and $\sum_n |P_n|^2 = \infty$, then $\ker H_{v,w} = \{0\}$ and $\dim_{\mathbb{C}} \ker H_{v,w} = 0$. -/
theorem disordered_ker_eq_bot_of_not_summable (h : BoundedHoppings)
    (hv : ∀ n, h.v n ≠ 0) (hw : ∀ n, h.w n ≠ 0)
    (hnsum : ¬ Summable (fun n => ‖cumulRatio h n‖ ^ 2)) :
    LinearMap.ker (disorderedHamiltonian h).toLinearMap = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ψ hψ
  have hB : ∀ n, ampB ψ n = 0 := ampB_eq_zero_of_v_ne_zero h hv hψ
  have hA0 : ampA ψ 0 = 0 := by
    by_contra hne0
    apply hnsum
    have hA_sum := summable_norm_sq_ampA ψ
    have heq : (fun n => ‖cumulRatio h n‖ ^ 2) =
        fun n => (‖ampA ψ 0‖ ^ 2)⁻¹ * ‖ampA ψ n‖ ^ 2 := by
      funext n
      rw [ampA_eq_cumulRatio_mul h hw hψ n, norm_mul, mul_pow]
      have hpos : ‖ampA ψ 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hne0)
      field_simp [hpos]
    rw [heq]
    exact hA_sum.mul_left _
  have hA : ∀ n, ampA ψ n = 0 := fun n => by
    rw [ampA_eq_cumulRatio_mul h hw hψ n, hA0, mul_zero]
  exact ssh_ext hA hB

theorem disordered_ker_finrank_eq_zero (h : BoundedHoppings)
    (hv : ∀ n, h.v n ≠ 0) (hw : ∀ n, h.w n ≠ 0)
    (hnsum : ¬ Summable (fun n => ‖cumulRatio h n‖ ^ 2)) :
    Module.finrank ℂ (LinearMap.ker (disorderedHamiltonian h).toLinearMap) = 0 := by
  rw [disordered_ker_eq_bot_of_not_summable h hv hw hnsum, finrank_bot]

/-! ### Uniform & Perturbative Disorder Stability -/

private lemma prod_le_pow_card {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℝ} {r : ℝ}
    (hf0 : ∀ j ∈ s, 0 ≤ f j) (hfr : ∀ j ∈ s, f j ≤ r) :
    ∏ j ∈ s, f j ≤ r ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hfa0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have hfar : f a ≤ r := hfr a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ j ∈ s, f j :=
      Finset.prod_nonneg (fun j hj => hf0 j (Finset.mem_insert_of_mem hj))
    have ih' := ih (fun j hj => hf0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => hfr j (Finset.mem_insert_of_mem hj))
    exact mul_le_mul hfar ih' hs0 (hfa0.trans hfar)

/-- **Uniform Disorder Stability**: For any bounded chiral-symmetric disorder with $w_n \neq 0$
and $|v_n| \le r |w_n|$ ($0 \le r < 1$) on every bond, the boundary zero mode persists:
$\dim_{\mathbb{C}}(\ker H_{v,w}) = 1$ (even if some $v_n = 0$). -/
theorem disorder_stability_uniform (h : BoundedHoppings) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hw : ∀ n, h.w n ≠ 0) (hratio : ∀ n, ‖h.v n‖ ≤ r * ‖h.w n‖) :
    Module.finrank ℂ (LinearMap.ker (disorderedHamiltonian h).toLinearMap) = 1 := by
  have hdiv_le : ∀ n, ‖h.v n‖ / ‖h.w n‖ ≤ r := fun n =>
    (div_le_iff₀ (norm_pos_iff.2 (hw n))).2 (hratio n)
  have hsum : Summable (fun n => ‖cumulRatio h n‖ ^ 2) := by
    have hr2_lt : r ^ 2 < 1 := by nlinarith
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (sq_nonneg r) hr2_lt)
    rw [norm_cumulRatio]
    have hprod_le : ∏ j ∈ Finset.range n, (‖h.v j‖ / ‖h.w j‖) ≤ r ^ n := by
      simpa using prod_le_pow_card (Finset.range n)
        (fun j _ => div_nonneg (norm_nonneg _) (norm_nonneg _))
        (fun j _ => hdiv_le j)
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.range n, (‖h.v j‖ / ‖h.w j‖) :=
      Finset.prod_nonneg (fun j _ => div_nonneg (norm_nonneg _) (norm_nonneg _))
    calc (∏ j ∈ Finset.range n, (‖h.v j‖ / ‖h.w j‖)) ^ 2
        ≤ (r ^ n) ^ 2 := by nlinarith
      _ = (r ^ 2) ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul]
  have hlim : ∀ n, Filter.Tendsto
      (fun k => ∏ j ∈ Finset.Ico (n + 1) (n + 1 + k), (‖h.v j‖ / ‖h.w j‖))
      Filter.atTop (nhds 0) := by
    intro n
    refine squeeze_zero
      (fun k => Finset.prod_nonneg (fun j _ => div_nonneg (norm_nonneg _) (norm_nonneg _)))
      (fun k => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    simpa using prod_le_pow_card (Finset.Ico (n + 1) (n + 1 + k))
      (fun j _ => div_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun j _ => hdiv_le j)
  exact disordered_ker_finrank_eq_one h hw hsum
    (fun ψ hψ n => ampB_eq_zero_of_prod_tendsto_zero h hw hlim hψ n)

/-- **Perturbative Stability around a Topological Clean SSH Model**: Given clean hoppings
$v, w \in \mathbb{C}$ and perturbation bounds $\delta_v \ge 0$, $\delta_w \in \mathbb{R}$ with
$|v| + \delta_v < |w| - \delta_w$, every chiral-symmetric perturbation with
$|v_n - v| \le \delta_v$ and $|w_n - w| \le \delta_w$ preserves the unique edge zero mode. -/
theorem disorder_stability_perturbation (h : BoundedHoppings) {v w : ℂ} {δv δw : ℝ}
    (hδv : 0 ≤ δv)
    (hgap : ‖v‖ + δv < ‖w‖ - δw)
    (hv : ∀ n, ‖h.v n - v‖ ≤ δv) (hw_pert : ∀ n, ‖h.w n - w‖ ≤ δw) :
    Module.finrank ℂ (LinearMap.ker (disorderedHamiltonian h).toLinearMap) = 1 := by
  have hw_lb : 0 < ‖w‖ - δw := by linarith [norm_nonneg v]
  have hw_nz : ∀ n, h.w n ≠ 0 := by
    intro n
    have h1 : ‖w‖ - ‖h.w n‖ ≤ ‖w - h.w n‖ := norm_sub_norm_le w (h.w n)
    have h2 : ‖w - h.w n‖ = ‖h.w n - w‖ := norm_sub_rev w (h.w n)
    have h3 : ‖w‖ - δw ≤ ‖h.w n‖ := by linarith [hw_pert n]
    exact norm_pos_iff.1 (hw_lb.trans_le h3)
  set r : ℝ := (‖v‖ + δv) / (‖w‖ - δw)
  have hr0 : 0 ≤ r := div_nonneg (by linarith [norm_nonneg v]) hw_lb.le
  have hr1 : r < 1 := (div_lt_one hw_lb).2 hgap
  refine disorder_stability_uniform h hr0 hr1 hw_nz (fun n => ?_)
  have hv_ub : ‖h.v n‖ ≤ ‖v‖ + δv := by
    have htri : ‖h.v n‖ ≤ ‖h.v n - v‖ + ‖v‖ := by
      simpa [sub_add_cancel] using norm_add_le (h.v n - v) v
    linarith [hv n]
  have hw_ge : ‖w‖ - δw ≤ ‖h.w n‖ := by
    have h1 : ‖w‖ - ‖h.w n‖ ≤ ‖w - h.w n‖ := norm_sub_norm_le w (h.w n)
    rw [norm_sub_rev] at h1
    linarith [hw_pert n]
  calc ‖h.v n‖ ≤ ‖v‖ + δv := hv_ub
    _ = r * (‖w‖ - δw) := by simp [r, div_mul_cancel₀ _ hw_lb.ne']
    _ ≤ r * ‖h.w n‖ := mul_le_mul_of_nonneg_left hw_ge hr0

/-! ### Logarithmic-Average (Lyapunov Exponent) Disorder Robustness -/

private lemma log_norm_cumulRatio (h : BoundedHoppings)
    (hv : ∀ n, h.v n ≠ 0) (hw : ∀ n, h.w n ≠ 0) (n : ℕ) :
    Real.log ‖cumulRatio h n‖ = ∑ j ∈ Finset.range n, Real.log (‖h.v j‖ / ‖h.w j‖) := by
  rw [norm_cumulRatio]
  refine Real.log_prod (fun j _ => ?_)
  exact div_ne_zero (norm_ne_zero_iff.2 (hv j)) (norm_ne_zero_iff.2 (hw j))

/-- **Lyapunov-Average Disorder Robustness (Topological Regime)**:
If $v_n, w_n \neq 0$ for all $n$ and the Cesàro average of $\ln |v_j / w_j|$ stays bounded
below a negative Lyapunov exponent $\gamma < 0$ for all sufficiently large $n$:
$$\frac{1}{n} \sum_{j=0}^{n-1} \ln\left|\frac{v_j}{w_j}\right| \le \gamma < 0 \qquad (\forall n \ge N),$$
then the boundary zero mode persists ($\dim_{\mathbb{C}}(\ker H_{v,w}) = 1$) — even if locally
$|v_n| > |w_n|$ on infinitely many unit cells! -/
theorem disorder_stability_lyapunov (h : BoundedHoppings)
    (hv : ∀ n, h.v n ≠ 0) (hw : ∀ n, h.w n ≠ 0)
    {γ : ℝ} (hγ : γ < 0) {N : ℕ}
    (havg : ∀ n, N ≤ n → 0 < n →
      (∑ j ∈ Finset.range n, Real.log (‖h.v j‖ / ‖h.w j‖)) / (n : ℝ) ≤ γ) :
    Module.finrank ℂ (LinearMap.ker (disorderedHamiltonian h).toLinearMap) = 1 := by
  have hsum : Summable (fun n => ‖cumulRatio h n‖ ^ 2) := by
    set M := max N 1
    rw [← summable_nat_add_iff M]
    have hq_nn : 0 ≤ Real.exp (2 * γ) := (Real.exp_pos _).le
    have hq_lt : Real.exp (2 * γ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hgeom : Summable (fun k : ℕ => (Real.exp (2 * γ)) ^ (k + M)) :=
      (summable_nat_add_iff M).2 (summable_geometric_of_lt_one hq_nn hq_lt)
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) hgeom
    have hn_ge : N ≤ k + M := (le_max_left N 1).trans (Nat.le_add_left M k)
    have hn_pos : 0 < k + M := lt_of_lt_of_le (by omega : 0 < max N 1) (Nat.le_add_left M k)
    have hn_rpos : (0 : ℝ) < (k + M : ℕ) := Nat.cast_pos.2 hn_pos
    have hlog_le : Real.log ‖cumulRatio h (k + M)‖ ≤ γ * ((k + M : ℕ) : ℝ) := by
      rw [log_norm_cumulRatio h hv hw (k + M)]
      exact (div_le_iff₀ hn_rpos).1 (havg (k + M) hn_ge hn_pos)
    have hpos_cumul : 0 < ‖cumulRatio h (k + M)‖ := by
      rw [norm_cumulRatio]
      exact Finset.prod_pos (fun j _ => div_pos (norm_pos_iff.2 (hv j)) (norm_pos_iff.2 (hw j)))
    have hnorm_le : ‖cumulRatio h (k + M)‖ ≤ Real.exp (γ * ((k + M : ℕ) : ℝ)) := by
      rw [← Real.exp_log hpos_cumul]
      exact Real.exp_le_exp.2 hlog_le
    calc ‖cumulRatio h (k + M)‖ ^ 2
        ≤ (Real.exp (γ * ((k + M : ℕ) : ℝ))) ^ 2 := by
          nlinarith [norm_nonneg (cumulRatio h (k + M)), Real.exp_pos (γ * ((k + M : ℕ) : ℝ))]
      _ = Real.exp (((k + M : ℕ) : ℝ) * (2 * γ)) := by
          rw [← Real.exp_natCast_mul]; push_cast; ring_nf
      _ = (Real.exp (2 * γ)) ^ (k + M) := by
          rw [Real.exp_natCast_mul]
  exact disordered_ker_finrank_eq_one h hw hsum
    (fun ψ hψ n => ampB_eq_zero_of_v_ne_zero h hv hψ n)

/-- **Lyapunov-Average Trivial Stability**: If $v_n, w_n \neq 0$ for all $n$ and the cumulative
logarithmic hopping sum is eventually nonnegative ($\sum_{j=0}^{n-1} \ln|v_j/w_j| \ge 0$ for
all $n \ge N$), then no normalizable boundary zero mode exists ($\dim_{\mathbb{C}} \ker H_{v,w} = 0$). -/
theorem disorder_trivial_lyapunov (h : BoundedHoppings)
    (hv : ∀ n, h.v n ≠ 0) (hw : ∀ n, h.w n ≠ 0) {N : ℕ}
    (hnonneg : ∀ n, N ≤ n → 0 ≤ ∑ j ∈ Finset.range n, Real.log (‖h.v j‖ / ‖h.w j‖)) :
    Module.finrank ℂ (LinearMap.ker (disorderedHamiltonian h).toLinearMap) = 0 := by
  refine disordered_ker_finrank_eq_zero h hv hw ?_
  intro hsum
  have htend := hsum.tendsto_atTop_zero
  have hge1 : ∀ᶠ n in Filter.atTop, (1 : ℝ) ≤ ‖cumulRatio h n‖ ^ 2 := by
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have hpos_cumul : 0 < ‖cumulRatio h n‖ := by
      rw [norm_cumulRatio]
      exact Finset.prod_pos (fun j _ => div_pos (norm_pos_iff.2 (hv j)) (norm_pos_iff.2 (hw j)))
    have hlog_nn : 0 ≤ Real.log ‖cumulRatio h n‖ := by
      rw [log_norm_cumulRatio h hv hw n]
      exact hnonneg n hn
    have h1 : 1 ≤ ‖cumulRatio h n‖ := by
      rw [← Real.exp_log hpos_cumul, ← Real.exp_zero]
      exact Real.exp_le_exp.2 hlog_nn
    nlinarith
  have hle0 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend hge1
  linarith

end SSHBulkBoundary

end
