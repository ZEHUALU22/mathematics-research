/- Modified for a separate common-divisor theorem on pairs of falling factorials,
2026-12-22. Derived from famininoo/singmaster-lean, uniform, commit
d645e6b0d695ce6121d4e5594a84c00d60c6ecdd. See upstream/LICENSE and NOTICE.
This file belongs to the BlockATG project. -/
import BlockATG.Reduction

set_option autoImplicit false
noncomputable section
namespace BlockATG
open Filter Topology Real

theorem conflict_convergence (t : ℕ → ℕ) (u v : ℕ → ℕ × ℕ)
    (h : ∀ n, Conflict n (t n) (u n) (v n)) :
    Tendsto (fun n => (u n).2) atTop atTop ∧
    Tendsto (fun n => Real.log (t n:ℝ)) atTop atTop ∧
    Tendsto (fun n => charge (t n) (u n).1 (u n).2 (v n).1 (v n).2 / log (t n:ℝ))
      atTop (𝓝 0) := by
  have hu : Tendsto (fun n => (u n).2) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    exact (Nat.le_add_right n 2).trans (h n).long
  have ht : Tendsto t atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    exact (Nat.le_add_right n 2).trans (h n).large
  refine ⟨hu,Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht),?_⟩
  apply squeeze_zero' _ _ tendsto_one_div_atTop_nhds_zero_nat
  · filter_upwards with n
    have hv : 1 ≤ ((v n).2:ℝ) := by
      exact_mod_cast (show 1 ≤ (v n).2 by have := (h n).long; have := (h n).sorted; omega)
    have hn : 1 ≤ (t n:ℝ) := by
      exact_mod_cast (show 1 ≤ t n by have := (h n).large; omega)
    exact div_nonneg (le_trans
      (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by linarith : 1 ≤ 2*((v n).2:ℝ))))
      (le_max_left _ _)) (log_nonneg hn)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (h n).light.trans (one_div_le_one_div_of_le (by exact_mod_cast hn : (0:ℝ) < n)
      (le_add_of_nonneg_right zero_le_one))

end BlockATG
