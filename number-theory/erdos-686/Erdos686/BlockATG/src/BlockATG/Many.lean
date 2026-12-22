import BlockATG.Erdos686
import BlockATG.Sparse

/-! For each fixed bound on the number of distinct prime factors,
there is an absolute cutoff for the length, with no restriction on height. -/
set_option autoImplicit false
namespace BlockATG
open Ratios

theorem many_prime_factors :
    ∀ R : ℕ, ∃ K : ℕ, ∀ N k n m : ℕ, 2 ≤ k → K ≤ k → n+k ≤ m →
      (N : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i)) →
      R < N.primeFactors.card := by
  intro R
  obtain ⟨K,hK⟩ := many_of_inputs common_divisor_log distance_for_equal_lengths R
  refine ⟨K,?_⟩
  intro N k n m hk hKk hs he
  rw [start_product,start_product] at he
  have hd : (((n+k).descFactorial k:ℕ):ℚ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : k ≤ n+k)).ne'
  exact hK N (n+k) (m+k) k hKk ⟨hk,by omega,by omega,by exact_mod_cast ((eq_div_iff hd).mp he).symm⟩

#print axioms BlockATG.many_prime_factors
end BlockATG
