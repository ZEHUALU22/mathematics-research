import BlockATG.Many

/-! Conjunction for an empty-environment replay of all the unconditional outputs.
The first two conjuncts negate the respective statements in the Formal
Conjectures source, copyright 2025 The Formal Conjectures Authors,
Apache License 2.0. No results on other Erdős problems are imported. -/
set_option autoImplicit false
namespace BlockATG

theorem verified_results :
    (¬ (∀ N ≥ (2 : ℕ), ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n + k),
      (N : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) / (∏ i ∈ Finset.Icc 1 k, (n + i)))) ∧
    (¬ (∀ N ≥ (2 : ℕ), (IsSquare N) → ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n + k),
      (N : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) / (∏ i ∈ Finset.Icc 1 k, (n + i)))) ∧
    (∃ M : ℕ, 0 < M ∧ ∀ p : ℕ, p.Prime → ∀ r : ℕ, 0 < r →
      ¬ ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n+k),
        ((p^(2*M*r) : ℕ):ℚ) =
          (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i))) ∧
    (∀ R : ℕ, ∃ K : ℕ, ∀ N k n m : ℕ, 2 ≤ k → K ≤ k → n+k ≤ m →
      (N : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i)) →
      R < N.primeFactors.card) ∧
    (∃ C : ℕ, 1 ≤ C ∧ ∀ N a k b l : ℕ, C ≤ k → k ≤ l → k ≤ a → l ≤ b →
      (a+l ≤ b ∨ b+k ≤ a) → N ∣ a.descFactorial k → N ∣ b.descFactorial l →
      N^(2*C+1) ≤ ((2*l)^l * a.descFactorial k * b.descFactorial l)^C) ∧
    Ratios.SameColumnEstimate ∧ Ratios.LargeExclusion :=
  ⟨not_erdos_686, not_erdos_686_square, forbidden_progression, many_prime_factors,
    common_divisor, distance_for_equal_lengths, large_lengths⟩

#print axioms BlockATG.verified_results
end BlockATG
