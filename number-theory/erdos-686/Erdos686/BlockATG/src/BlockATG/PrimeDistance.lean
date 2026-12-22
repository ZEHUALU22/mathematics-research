import BlockPrime.MRSTT.Distance
import BlockPrime.MRSTT.PrimeSums
import BlockPrime.MRSTT.ExpSumIntegers
import BlockPrime.MRSTT.Vinogradov

/-! The two rows may have equal column indices. Valuations may differ
in any R dyadic intervals, chosen separately for each pair. -/
set_option autoImplicit false
namespace BlockPrime

theorem distance (R : ℕ) :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N₀ : ℝ, ∀ n m n' m' : ℕ,
      1 ≤ m' → m' ≤ m → 2 * m ≤ n → 2 * m' ≤ n' → n < n' →
      ∀ S : Finset ℕ, S.card ≤ R →
      (∀ p : ℕ, p.Prime → Nat.log 2 p ∉ S → (n.choose m).factorization p = (n'.choose m').factorization p) →
      N₀ ≤ n' →
      (m : ℝ) - m' < Real.exp (Real.log n' ^ (2 / 3 + ε)) ∧
        (Real.exp (Real.log n' ^ (2 / 3 + ε)) ≤ m' →
          (n' : ℝ) - n < Real.exp (Real.log n' ^ (2 / 3 + ε))) :=
  distance_above (primeEquidistribution_of_expSum (norm_sum_eC_inv_pow_le vinogradovEstimate)) R

#print axioms BlockPrime.distance
end BlockPrime
