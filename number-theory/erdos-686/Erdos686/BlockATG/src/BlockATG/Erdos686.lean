import BlockATG.Application
import BlockATG.PrimeDistance
import BlockATG.Forbidden

/-! Erdős problem 686. The last two propositions negate the main question
and its square variant in the Formal Conjectures statement.
Statement source: Google DeepMind, FormalConjectures/ErdosProblems/686.lean
Copyright 2025 The Formal Conjectures Authors, Apache License 2.0.
The proof has no dependency on the Formal Conjectures package. -/
set_option autoImplicit false
namespace BlockATG
open Ratios

theorem distance_for_equal_lengths : SameColumnEstimate := by
  intro R
  obtain ⟨T,h⟩ := BlockPrime.distance R (1/12) (by norm_num) (by norm_num)
  refine ⟨T,?_⟩
  intro a b k hk ha hab S hS hv hT
  have H := (h a k b k hk le_rfl ha (by omega) hab S hS hv hT).2
  rw [show (2/3:ℝ)+1/12=3/4 by norm_num] at H
  exact H

theorem large_lengths :
    ∃ K : ℕ, ∀ p : ℕ, p.Prime → ∀ t a b k : ℕ,
      K ≤ k → ¬ Representation (p^t) a b k :=
  large_of_inputs common_divisor_log distance_for_equal_lengths

theorem forbidden_progression :
    ∃ M : ℕ, 0 < M ∧ ∀ p : ℕ, p.Prime → ∀ r : ℕ, 0 < r →
      ¬ ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n+k),
        ((p^(2*M*r) : ℕ):ℚ) =
          (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i)) :=
  progression_of_large large_lengths

theorem not_erdos_686 :
    ¬ (∀ N ≥ (2 : ℕ), ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n + k),
      (N : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) / (∏ i ∈ Finset.Icc 1 k, (n + i))) := by
  obtain ⟨N,hN,_,hno⟩ := square_counterexample large_lengths
  exact fun h => hno (h N hN)

theorem not_erdos_686_square :
    ¬ (∀ N ≥ (2 : ℕ), (IsSquare N) → ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n + k),
      (N : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) / (∏ i ∈ Finset.Icc 1 k, (n + i))) := by
  obtain ⟨N,hN,hsq,hno⟩ := square_counterexample large_lengths
  exact fun h => hno (h N hN hsq)

#print axioms BlockATG.large_lengths
#print axioms BlockATG.forbidden_progression
#print axioms BlockATG.not_erdos_686
#print axioms BlockATG.not_erdos_686_square
end BlockATG
