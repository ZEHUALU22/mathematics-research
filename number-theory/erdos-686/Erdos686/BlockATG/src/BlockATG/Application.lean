import BlockATG.Outer
import BlockATG.ExactTarget

/-! Final statements for the common-divisor problem. -/
set_option autoImplicit false
namespace BlockATG

theorem common_divisor_log : UniformBound := uniform_of_cutoff no_pair

theorem common_divisor :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ N a k b l : ℕ, C ≤ k → k ≤ l → k ≤ a → l ≤ b →
      (a+l ≤ b ∨ b+k ≤ a) → N ∣ a.descFactorial k → N ∣ b.descFactorial l →
      N^(2*C+1) ≤ ((2*l)^l * a.descFactorial k * b.descFactorial l)^C :=
  integer_of_uniform common_divisor_log

#print axioms BlockATG.common_divisor
#print axioms BlockATG.common_divisor_log
end BlockATG
