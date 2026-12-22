import BlockATG.Estimate
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Paired factors give an elementary, uniform estimate for exact kth power ratios.
The argument uses integral spacing of doubled centers, including the case k=2. -/
set_option autoImplicit false
noncomputable section
namespace BlockATG.Ratios
open Finset

def center (a k : ℕ) := 2*a+1-k
def pairV (a k i : ℕ) : ℝ := 4 * ((a-i:ℕ):ℝ) * ((a-(k-1-i):ℕ):ℝ)
def offsetSq (k i : ℕ) : ℝ := ((k:ℝ)-1-2*i)^2

theorem pair_formula {a k i : ℕ} (ha : k ≤ a) (hi : i < k) :
    pairV a k i = (center a k:ℝ)^2 - offsetSq k i := by
  unfold pairV offsetSq center
  rw [Nat.cast_sub (by omega : i ≤ a), Nat.cast_sub (by omega : k-1-i ≤ a),
    Nat.cast_sub (by omega : i ≤ k-1), Nat.cast_sub (by omega : 1 ≤ k),
    Nat.cast_sub (by omega : k ≤ 2*a+1)]
  push_cast
  ring

theorem pair_pos {a k i : ℕ} (ha : k ≤ a) (hi : i < k) : 0 < pairV a k i := by
  have h1 : 0 < a-i := by omega
  have h2 : 0 < a-(k-1-i) := by omega
  unfold pairV
  positivity

theorem offset_bound {k i : ℕ} (hi : i < k) :
    offsetSq k i ≤ ((k-1:ℕ):ℝ)^2 := by
  have h : (i:ℝ)+1 ≤ k := by exact_mod_cast hi
  have ih : 0 ≤ (i:ℝ) := by positivity
  unfold offsetSq
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
  nlinarith [mul_nonneg ih (by linarith : 0 ≤ (k:ℝ)-1-i)]

theorem pair_product (a k : ℕ) :
    ∏ i ∈ range k, pairV a k i = 4^k * (a.descFactorial k:ℝ)^2 := by
  have heq : (∏ i ∈ range k, (a-(k-1-i):ℕ)) = ∏ i ∈ range k, (a-i) := by
    refine Finset.prod_nbij' (fun i => k-1-i) (fun j => k-1-j) ?_ ?_ ?_ ?_
      (fun _ _ => rfl)
    all_goals
      intro i hi
      simp only [Finset.mem_range] at *
      omega
  unfold pairV
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← Nat.cast_prod, ← Nat.cast_prod, heq, ← Nat.descFactorial_eq_prod_range]
  ring

theorem pair_scaled {k a b P : ℕ}
    (he : b.descFactorial k = P^k * a.descFactorial k) :
    (∏ i ∈ range k, (P:ℝ)^2 * pairV a k i) = ∏ i ∈ range k, pairV b k i := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, pair_product, pair_product, he]
  push_cast
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2 k]
  ring

theorem center_strict {k a b P : ℕ} (hk : 2 ≤ k) (ha : k ≤ a) (hb : k ≤ b)
    (hp : 2 ≤ P) (he : b.descFactorial k = P^k * a.descFactorial k) :
    center b k < P * center a k := by
  by_contra! hbad
  have hP : (2:ℝ) ≤ P := by exact_mod_cast hp
  have h1 : (P:ℝ)^2 * (center a k:ℝ)^2 ≤ (center b k:ℝ)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hbad) _
  have hP' : (1:ℝ) < (P:ℝ)^2 := by nlinarith
  apply (pair_scaled he).not_lt
  apply Finset.prod_lt_prod₀
  · intro i hi
    exact mul_pos (by positivity) (pair_pos ha (mem_range.mp hi))
  · intro i hi
    rw [pair_formula ha (mem_range.mp hi),pair_formula hb (mem_range.mp hi)]
    have hd : 0 ≤ offsetSq k i := by unfold offsetSq; positivity
    linarith only [h1,mul_le_mul_of_nonneg_right hP'.le hd]
  · refine ⟨0,mem_range.mpr (by omega),?_⟩
    rw [pair_formula ha (by omega),pair_formula hb (by omega)]
    have hd : 0 < offsetSq k 0 := by
      have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
      unfold offsetSq
      push_cast
      exact sq_pos_of_pos (by linarith)
    linarith only [h1,mul_lt_mul_of_pos_right hP' hd]

theorem center_close {k a b P : ℕ} (hk : 2 ≤ k) (ha : k ≤ a) (hb : k ≤ b)
    (he : b.descFactorial k = P^k * a.descFactorial k) :
    (P*center a k)^2 ≤ (center b k)^2 + P^2 * (k-1)^2 := by
  by_contra! hbad
  have h1 : (center b k:ℝ)^2 + (P:ℝ)^2 * ((k-1:ℕ):ℝ)^2 < ((P:ℝ)*center a k)^2 := by
    exact_mod_cast hbad
  rw [mul_pow] at h1
  apply (pair_scaled he).symm.not_lt
  apply Finset.prod_lt_prod_of_nonempty₀
  · intro i hi
    exact pair_pos hb (mem_range.mp hi)
  · intro i hi
    rw [pair_formula hb (mem_range.mp hi),pair_formula ha (mem_range.mp hi)]
    have hu := mul_le_mul_of_nonneg_left (offset_bound (mem_range.mp hi))
      (sq_nonneg (P:ℝ))
    have hd : 0 ≤ offsetSq k i := by unfold offsetSq; positivity
    linarith only [h1,hu,hd]
  · exact ⟨0,mem_range.mpr (by omega)⟩

theorem small_endpoint {k a b P : ℕ} (hk : 2 ≤ k) (ha : k ≤ a) (hb : k ≤ b)
    (hp : 2 ≤ P) (he : b.descFactorial k = P^k * a.descFactorial k) :
    b < P^2 * (k-1)^2 := by
  have hu := center_strict hk ha hb hp he
  have hl := center_close hk ha hb he
  have hstep := Nat.pow_le_pow_left (show center b k + 1 ≤ P*center a k by omega) 2
  have hh : b ≤ center b k := by unfold center; omega
  nlinarith only [hh,hstep,hl,Nat.zero_le b]

theorem small_impossible {k a b P : ℕ} (hk : 2 ≤ k) (ha : k ≤ a) (hb : k ≤ b)
    (hp : 2 ≤ P) (hp' : (k-1)^2 ≤ P) (hpb : P^k ≤ b)
    (he : b.descFactorial k = P^k * a.descFactorial k) : False := by
  have ht := small_endpoint hk ha hb hp he
  have hle : (k-1)^2 ≤ P^(k-2) := by
    by_cases h2 : k = 2
    · subst k; norm_num
    exact hp'.trans (Nat.le_self_pow (by omega) _)
  have hx := Nat.mul_le_mul_left (P^2) hle
  rw [← pow_add, Nat.add_sub_of_le hk] at hx
  exact (not_lt_of_ge (hx.trans hpb)) ht

#print axioms BlockATG.Ratios.small_impossible
end BlockATG.Ratios
