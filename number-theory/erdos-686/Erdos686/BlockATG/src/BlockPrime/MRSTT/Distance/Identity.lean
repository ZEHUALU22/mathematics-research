/- Modified 2026-12-22 for valuation agreement and equal lengths.
Based on the uniform MRSTT port in famininoo/singmaster-lean d645e6b0d695ce6121d4e5594a84c00d60c6ecdd.
See upstream/uniform/LICENSE-SingmasterBounds, upstream/LICENSE and upstream/NOTICE. -/
-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import BlockPrime.MRSTT.Distance.Covariance
import BlockPrime.MRSTT.Legendre

/-!
# The covariance identity (MRSTT (3.4))

Taking the covariance of both sides of (1.13) with `{N/p}` over the primes in `primeWindow P`.
-/

namespace BlockPrime

open scoped Real
open Finset

theorem avgR_congr {W : Finset ℕ} {f g : ℕ → ℝ} (h : ∀ p ∈ W, f p = g p) :
    avgR W f = avgR W g := by
  unfold avgR
  rw [Finset.sum_congr rfl h]

theorem covW_congr_right {W : Finset ℕ} (f : ℕ → ℝ) {g g' : ℕ → ℝ} (h : ∀ p ∈ W, g p = g' p) :
    covW W f g = covW W f g' := by
  unfold covW
  rw [avgR_congr (g := fun p => f p * g' p) (fun p hp => by rw [h p hp]),
    avgR_congr (g := g') h]

theorem avgR_sum (W : Finset ℕ) (s : Finset ℕ) (g : ℕ → ℕ → ℝ) :
    avgR W (fun p => ∑ j ∈ s, g j p) = ∑ j ∈ s, avgR W (g j) := by
  unfold avgR
  rw [Finset.sum_comm, Finset.mul_sum]

theorem covW_sum_right (W : Finset ℕ) (f : ℕ → ℝ) (s : Finset ℕ) (g : ℕ → ℕ → ℝ) :
    covW W f (fun p => ∑ j ∈ s, g j p) = ∑ j ∈ s, covW W f (g j) := by
  unfold covW
  simp only [Finset.mul_sum]
  rw [avgR_sum, avgR_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]

theorem covW_add_sub_right (W : Finset ℕ) (f u v w : ℕ → ℝ) :
    covW W f (fun p => u p + v p - w p) = covW W f u + covW W f v - covW W f w := by
  unfold covW
  have e1 : (fun p => f p * (u p + v p - w p)) =
      fun p => (f p * u p + f p * v p) - f p * w p := by funext p; ring
  rw [e1, avgR_sub, avgR_add, show (fun p => u p + v p - w p) =
    fun p => (u p + v p) - w p from rfl, avgR_sub, avgR_add]
  ring

/-- The identity (c1) summed over `j`. -/
theorem cov_identity {P : ℝ} {n m n' m' : ℕ} (hmn : m ≤ n) (hmn' : m' ≤ n')
    (hc : ∀ p ∈ primeWindow P,
      (n.choose m).factorization p = (n'.choose m').factorization p) (J : ℕ)
    (hJ : ∀ p ∈ primeWindow P, Nat.log p n < J + 1 ∧ Nat.log p n' < J + 1) (N : ℝ) :
    ∑ j ∈ Ico 1 (J + 1), (cj P j N m + cj P j N ((n : ℝ) - m) - cj P j N n) =
      ∑ j ∈ Ico 1 (J + 1), (cj P j N m' + cj P j N ((n' : ℝ) - m') - cj P j N n') := by
  set W := primeWindow P
  set f : ℕ → ℝ := fun p => Int.fract (N / p)
  have key : ∀ (a b : ℕ) (hab : b ≤ a),
      ∑ j ∈ Ico 1 (J + 1), (cj P j N b + cj P j N ((a : ℝ) - b) - cj P j N a) =
      covW W f (fun p => ∑ j ∈ Ico 1 (J + 1), (Int.fract ((b : ℝ) / (p : ℝ) ^ j) +
        Int.fract (((a : ℝ) - b) / (p : ℝ) ^ j) - Int.fract ((a : ℝ) / (p : ℝ) ^ j))) := by
    intro a b hab
    rw [covW_sum_right W f (Ico 1 (J + 1)) (fun j p => Int.fract ((b : ℝ) / (p : ℝ) ^ j) +
        Int.fract (((a : ℝ) - b) / (p : ℝ) ^ j) - Int.fract ((a : ℝ) / (p : ℝ) ^ j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [covW_add_sub_right]
    rfl
  rw [key n m hmn, key n' m' hmn']
  refine covW_congr_right f fun p hp => ?_
  obtain ⟨-, hpp⟩ := mem_primeWindow hp
  obtain ⟨h1, h2⟩ := hJ p hp
  have h := sum_fract_eq_of_valuation_eq hpp hmn hmn' h1 h2 (hc p hp)
  simp only [Nat.cast_pow, Nat.cast_sub hmn, Nat.cast_sub hmn'] at h
  exact h

end BlockPrime
