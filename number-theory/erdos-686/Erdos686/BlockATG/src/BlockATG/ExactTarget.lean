import BlockATG.Uniform

/-! This statement only involves natural numbers. -/
set_option autoImplicit false
namespace BlockATG
open Real

def IntegerBound : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ N a k b l : ℕ, C ≤ k → k ≤ l → k ≤ a → l ≤ b →
    (a+l ≤ b ∨ b+k ≤ a) → N ∣ a.descFactorial k → N ∣ b.descFactorial l →
    N^(2*C+1) ≤ ((2*l)^l * a.descFactorial k * b.descFactorial l)^C

theorem integer_of_uniform (H : UniformBound) : IntegerBound := by
  obtain ⟨C,hC,h⟩ := H
  refine ⟨C,hC,?_⟩
  intro N a k b l hk hkl ha hb hd h₁ h₂
  have hN : 0 < N := Nat.pos_of_ne_zero
    (ne_zero_of_dvd_ne_zero (Nat.descFactorial_pos.mpr ha).ne' h₁)
  have hl : 0 < l := by omega
  have hA := Nat.descFactorial_pos.mpr ha
  have hB := Nat.descFactorial_pos.mpr hb
  have hyp := h N a k b l hk hkl ha hb hd h₁ h₂
  unfold loss heightF baseCost at hyp
  have hreal : (N:ℝ)^(2*C+1) ≤
      ((2*l:ℝ)^l * (a.descFactorial k:ℝ) * (b.descFactorial l:ℝ))^C := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_pow,log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow]
    push_cast
    linarith only [hyp]
  exact_mod_cast hreal

end BlockATG
