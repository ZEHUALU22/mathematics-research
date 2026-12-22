import BlockATG.Ratio
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The exceptional dyadic intervals may depend on the pair.
Only a bound for their number needs to be fixed. -/
set_option autoImplicit false
noncomputable section
namespace BlockATG.Ratios
open Real

def SameColumnEstimate : Prop :=
  ∀ R : ℕ, ∃ T : ℝ, ∀ a b k : ℕ, 1 ≤ k → 2*k ≤ a → a < b →
    ∀ S : Finset ℕ, S.card ≤ R →
    (∀ p : ℕ, p.Prime → Nat.log 2 p ∉ S → (a.choose k).factorization p = (b.choose k).factorization p) →
    T ≤ b → exp (log b ^ (3/4:ℝ)) ≤ k → (b:ℝ)-a < exp (log b ^ (3/4:ℝ))

theorem poly_log {b k D : ℕ} (hk : 2 ≤ k) (hb : k ≤ b) (h : b ≤ (2*k)^D)
    (hlog : (2*(D:ℝ))^3 ≤ log (k:ℝ)) :
    exp (log (b:ℝ) ^ (3/4:ℝ)) ≤ (k:ℝ) := by
  have hk' : 0 < k := by omega
  have hb' : 0 < b := by omega
  have hlk := log_nat_nonneg hk'
  have hlb := log_nat_nonneg hb'
  have h2 : 2*k ≤ k^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ hk
  have h3 : b ≤ k^(2*D) := by
    rw [pow_mul]
    exact h.trans (Nat.pow_le_pow_left h2 _)
  have h4 := log_le_log (by positivity : 0 < (b:ℝ)) (by exact_mod_cast h3 :
    (b:ℝ) ≤ (k:ℝ)^(2*D))
  rw [log_pow] at h4
  push_cast at h4
  have h5 : (log (b:ℝ))^3 ≤ (log (k:ℝ))^4 := by
    apply (pow_le_pow_left₀ hlb h4 3).trans
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_right hlog (pow_nonneg hlk 3)).trans
    exact le_of_eq (by ring)
  have h6 : log (b:ℝ) ^ (3/4:ℝ) ≤ log (k:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) hlk
    rw [← Real.rpow_natCast,← Real.rpow_mul hlb]
    norm_num
    exact h5
  exact (Real.exp_le_exp.mpr h6).trans_eq (Real.exp_log (by positivity))

def LargeExclusion : Prop :=
  ∃ K : ℕ, ∀ p : ℕ, p.Prime → ∀ t a b k : ℕ, K ≤ k → ¬ Representation (p^t) a b k

theorem large_of_inputs (hU : UniformBound) (hD : SameColumnEstimate) : LargeExclusion := by
  obtain ⟨C,hC,hc⟩ := polynomial_of_common hU
  obtain ⟨T,ht⟩ := hD 1
  obtain ⟨J,hj⟩ := exists_nat_gt (max T (exp ((2*((2*C+2:ℕ):ℝ))^3)))
  refine ⟨J+2*C+12,?_⟩
  intro p hp t a b k hk hr
  have hk' : 10 ≤ k := by omega
  have hk0 : 0 < k := by omega
  have hq := prime_power_le hp hr
  have h1 := hc _ a b k (by omega) hr hq
  have h2 := earlier_large hr hq hk'
  have h3 := hr.separated
  have h4 := hr.last
  have hjk : (J:ℝ) ≤ k := by exact_mod_cast (by omega : J ≤ k)
  have hlog : (2*((2*C+2:ℕ):ℝ))^3 ≤ log (k:ℝ) :=
    (le_log_iff_exp_le (by positivity)).mpr (((le_max_right _ _).trans hj.le).trans hjk)
  have hT : T ≤ b := ((le_max_left _ _).trans hj.le).trans
    (by exact_mod_cast (by omega : J ≤ b))
  have h5 := poly_log (by omega : 2 ≤ k) h4 h1 hlog
  have h6 := ht a b k (by omega) h2 (by omega) {Nat.log 2 p} (by simp)
    (valuation_agree hp hr) hT h5
  have h7 : (a:ℝ)+k ≤ b := by exact_mod_cast h3
  linarith only [h5,h6,h7]

#print axioms BlockATG.Ratios.large_of_inputs
end BlockATG.Ratios
