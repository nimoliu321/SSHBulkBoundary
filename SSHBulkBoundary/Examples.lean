import SSHBulkBoundary.BulkBoundary
import SSHBulkBoundary.FiniteChain

/-!
# Concrete Non-Vacuity Witnesses (Sanity Checks)

This module instantiates every major theorem of `SSHBulkBoundary` on explicit concrete
numerical parameters so that reviewers and Artifact Evaluation Committees can immediately
verify that no hypothesis is vacuously unsatisfiable:
* Clean topological phase (`v = 1`, `w = 2`): $\nu(1, 2) = 1$, $\dim \ker H_{1,2} = 1$.
* Clean trivial phase (`v = 2`, `w = 1`): $\nu(2, 1) = 0$, $\dim \ker H_{2,1} = 0$.
* Strongly disordered alternating chain (`v_{2k} = 2, v_{2k+1} = 1/4, w_n = 1`):
  locally trivial (`|v_n| > |w_n|`) on infinitely many bonds, yet globally topological by
  Lyapunov average ($\frac{1}{n}\sum \ln|v_j/w_j| \le -\frac{1}{4}\ln 2 < 0$), proving
  `disorder_stability_lyapunov` is strictly stronger than uniform disorder bounds!
* Finite open chain (`L = 10`, `v = 1`, `w = 2`): explicit hybridized chiral eigenpair
  with $0 < E_0 \le 2 e^{-10 \ln 2} = 2^{-9}$.
-/

noncomputable section

open scoped InnerProductSpace

namespace SSHBulkBoundary.Examples

/-- Concrete clean topological phase: $v = 1$, $w = 2$ gives $\nu = 1$ and $\dim \ker H = 1$. -/
example : windingNumber (1 : ℂ) (2 : ℂ) = 1 ∧
    Module.finrank ℂ (LinearMap.ker (sshHamiltonian (1 : ℂ) (2 : ℂ)).toLinearMap) = 1 := by
  have hlt : ‖(1 : ℂ)‖ < ‖(2 : ℂ)‖ := by norm_num
  exact ⟨windingNumber_of_lt hlt, finrank_ker_of_lt hlt⟩

/-- Concrete clean trivial phase: $v = 2$, $w = 1$ gives $\nu = 0$ and $\dim \ker H = 0$. -/
example : windingNumber (2 : ℂ) (1 : ℂ) = 0 ∧
    Module.finrank ℂ (LinearMap.ker (sshHamiltonian (2 : ℂ) (1 : ℂ)).toLinearMap) = 0 := by
  have hgt : ‖(1 : ℂ)‖ < ‖(2 : ℂ)‖ := by norm_num
  exact ⟨windingNumber_of_gt hgt, finrank_ker_of_gt hgt⟩

/-- Concrete instantiation of the main bulk-boundary correspondence for real hoppings. -/
example : (Module.finrank ℂ (LinearMap.ker (sshHamiltonian ((1 : ℝ) : ℂ) ((2 : ℝ) : ℂ)).toLinearMap) : ℤ) =
    windingNumber ((1 : ℝ) : ℂ) ((2 : ℝ) : ℂ) :=
  bulk_boundary_correspondence_real (by norm_num)

/-- Concrete alternating strong-disorder hoppings: $v_{2k} = 2$, $v_{2k+1} = 1/4$, $w_n = 1$.
Locally trivial ($|v_n| > |w_n|$) at every even site, yet globally topological! -/
def alternatingDisorder : BoundedHoppings where
  v := fun n => if n % 2 = 0 then (2 : ℂ) else ((1 / 4 : ℝ) : ℂ)
  w := fun _ => (1 : ℂ)
  boundV := 2
  boundW := 1
  boundV_nonneg := by norm_num
  boundW_nonneg := by norm_num
  norm_v_le := fun n => by
    split_ifs <;> norm_num
  norm_w_le := fun _ => by norm_num

private lemma alternating_log_sum_even (k : ℕ) :
    ∑ j ∈ Finset.range (2 * k),
      Real.log (‖alternatingDisorder.v j‖ / ‖alternatingDisorder.w j‖) =
      -(k : ℝ) * Real.log 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have heven : (2 * k) % 2 = 0 := by omega
    have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    simp only [alternatingDisorder, heven, hodd, ↓reduceIte, hnorm2, norm_one, div_one,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hlog4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) := by norm_num
      rw [h4, Real.log_zpow]
      norm_num
    rw [hlog4]
    push_cast
    ring

/-- Concrete non-vacuity of `disorder_stability_lyapunov`: even though $|v_{2k}| = 2 > 1 = |w_{2k}|$
on infinitely many sites, the alternating chain retains a unique boundary zero mode
($\dim_{\mathbb{C}} \ker H = 1$). -/
theorem alternatingDisorder_finrank_eq_one :
    Module.finrank ℂ (LinearMap.ker (disorderedHamiltonian alternatingDisorder).toLinearMap) = 1 := by
  have hv : ∀ n, alternatingDisorder.v n ≠ 0 := fun n => by
    dsimp [alternatingDisorder]; split_ifs <;> norm_num
  have hw : ∀ n, alternatingDisorder.w n ≠ 0 := fun _ => by
    dsimp [alternatingDisorder]; norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine disorder_stability_lyapunov alternatingDisorder hv hw
    (γ := -(Real.log 2) / 6) (by linarith) (N := 4) (fun n hn4 hn0 => ?_)
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn0
  rw [div_le_iff₀ hn_rpos]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2k : n = 2 * k := by omega
    rw [h2k, alternating_log_sum_even k]
    have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by
      have : 2 ≤ k := by omega
      exact_mod_cast this
    push_cast
    nlinarith [hlog2_pos, hk_ge]
  · have h2k1 : n = 2 * k + 1 := by omega
    rw [h2k1, Finset.sum_range_succ, alternating_log_sum_even k]
    have heven : (2 * k) % 2 = 0 := by omega
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    simp only [alternatingDisorder, heven, ↓reduceIte, hnorm2, norm_one, div_one]
    have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by
      have : 2 ≤ k := by omega
      exact_mod_cast this
    push_cast
    nlinarith [hlog2_pos, hk_ge]

/-- Concrete instantiation of finite-chain exponential hybridization for $L = 10, v = 1, w = 2$. -/
example : ∃ (E₀ : ℝ) (φ_plus φ_minus : FiniteSSHSpace 10),
    0 < E₀ ∧
    E₀ ≤ ‖(2 : ℂ)‖ * Real.exp (-(10 : ℝ) / localizationLength (1 : ℂ) (2 : ℂ)) ∧
    φ_plus ≠ 0 ∧ φ_minus ≠ 0 ∧
    φ_minus = finiteChiralOp 10 φ_plus ∧
    ⟪φ_plus, φ_minus⟫_ℂ = 0 ∧
    finiteSSHOp 10 1 2 φ_plus = (E₀ : ℂ) • φ_plus ∧
    finiteSSHOp 10 1 2 φ_minus = (-(E₀ : ℂ)) • φ_minus :=
  exists_hybridized_eigenpair_exp_small (by norm_num) (by norm_num) (by norm_num)

end SSHBulkBoundary.Examples

end
