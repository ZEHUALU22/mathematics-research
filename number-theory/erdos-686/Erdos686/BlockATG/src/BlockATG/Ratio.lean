import BlockATG.Uniform
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! A prime-power quotient of equal-length products is at most the
larger endpoint. Large lengths then force polynomial height. -/
set_option autoImplicit false
noncomputable section
namespace BlockATG.Ratios
open Finset Real

structure Representation (N a b k : ℕ) : Prop where
  length : 2 ≤ k
  first : k ≤ a
  separated : a+k ≤ b
  eq : b.descFactorial k = N * a.descFactorial k

variable {N a b k p t : ℕ}

theorem Representation.last (h : Representation N a b k) : k ≤ b := by
  have := h.separated
  omega

theorem Representation.choose_eq (h : Representation N a b k) :
    b.choose k = N * a.choose k := by
  have he := h.eq
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_left_comm N] at he
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k) he

theorem prime_power_le (hp : p.Prime) (h : Representation (p^t) a b k) : p^t ≤ b := by
  have hd : p^t ∣ b.choose k := h.choose_eq ▸ dvd_mul_right _ _
  have hk := h.length
  have hh := h.last
  have hlt := mod_prime_pow_lt_column (by omega) hh hp hd
  by_contra! hb
  rw [Nat.mod_eq_of_lt hb] at hlt
  omega

theorem valuation_agree (hp : p.Prime) (h : Representation (p^t) a b k) :
    ∀ q : ℕ, q.Prime → Nat.log 2 q ∉ ({Nat.log 2 p} : Finset ℕ) →
    (a.choose k).factorization q = (b.choose k).factorization q := by
  intro q _ hq
  have hne : q ≠ p := by rintro rfl; exact hq (by simp)
  rw [h.choose_eq, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Nat.choose_ne_zero h.first),
    Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_of_ne hne,zero_add]

theorem basic_growth (h : Representation N a b k) :
    b^k ≤ a^k * N := by
  have hka := h.first
  have hsep := h.separated
  have h1 : (∏ i ∈ range k, b*(a-i)) ≤ (∏ i ∈ range k, a*(b-i)) := by
    apply Finset.prod_le_prod₀
    · intro i _
      exact Nat.zero_le _
    intro i hi
    have hi' := mem_range.mp hi
    have hia : a-i+i = a := by omega
    have hib : b-i+i = b := by omega
    have hh := Nat.mul_le_mul_right i (by omega : a ≤ b)
    have h1' := congrArg (b * ·) hia
    have h2' := congrArg (a * ·) hib
    nlinarith only [hh,h1',h2']
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_const,
    Finset.card_range,← Nat.descFactorial_eq_prod_range,← Nat.descFactorial_eq_prod_range,
    h.eq,← mul_assoc] at h1
  exact le_of_mul_le_mul_right h1 (Nat.descFactorial_pos.mpr hka)

theorem three_two (n : ℕ) (hn : 9 ≤ n) : 2^n * (2*(n+1)) < 3^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ, pow_succ]
    have hh := Nat.mul_le_mul_left (2^n) (show 2*(2*(n+1+1)) ≤ 2*(n+1)*3 by omega)
    nlinarith only [hh,ih]

theorem earlier_large (h : Representation N a b k) (hN : N ≤ b) (hk : 10 ≤ k) :
    2*k ≤ a := by
  have ha := h.first
  have hb := h.separated
  have ha' : 0 < a := by omega
  have h1 := (basic_growth h).trans (Nat.mul_le_mul_left _ hN)
  have h2 : b^(k-1) ≤ a^k := by
    apply le_of_mul_le_mul_right _ (by omega : 0 < b)
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact h1
  by_contra! hl
  have h3 := Nat.pow_le_pow_left (show 3*a ≤ 2*b by omega) (k-1)
  rw [mul_pow,mul_pow] at h3
  have hh := h3.trans (Nat.mul_le_mul_left _ h2)
  have hh' : 3^(k-1) ≤ 2^(k-1) * a := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < a^(k-1))
    rw [mul_assoc, mul_comm a (a^(k-1)), ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact hh
  have h4 := three_two (k-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h4
  exact h4.not_ge (hh'.trans (Nat.mul_le_mul_left _ hl.le))

theorem polynomial_of_common (hU : UniformBound) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ N a b k : ℕ, 2*C+2 ≤ k →
      Representation N a b k → N ≤ b → b ≤ (2*k)^(2*C+2) := by
  obtain ⟨C,hC,h⟩ := hU
  refine ⟨C,hC,?_⟩
  intro N a b k hk hr hN
  have ha := hr.first
  have hs := hr.separated
  have hb := hr.last
  have hb' : 0 < b := by omega
  have hk0 : 0 < k := by omega
  have he := hr.eq
  have hx := Nat.descFactorial_pos.mpr ha
  have hy := Nat.descFactorial_pos.mpr hb
  have hN' : 0 < N := Nat.pos_of_ne_zero (by intro hz; rw [hz,zero_mul] at he; exact hy.ne' he)
  have hp := h _ a k b k (by omega) le_rfl ha hb (Or.inl hs) (dvd_refl _)
    (show a.descFactorial k ∣ b.descFactorial k by rw [he]; exact dvd_mul_left _ _)
  have hadd : heightF b k = log N + heightF a k := by
    unfold heightF
    rw [he,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  change heightF a k ≤ (C:ℝ) * (baseCost k + (heightF a k - heightF a k) +
    (heightF b k - heightF a k)) at hp
  have hn := log_le_log (by positivity : 0 < (N:ℝ)) (by exact_mod_cast hN : (N:ℝ) ≤ b)
  have hh : heightF b k ≤ (C:ℝ)*baseCost k + ((C:ℝ)+1)*log b := by
    have h1 := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (C:ℝ)+1)
    rw [hadd] at hp ⊢
    linarith only [hp,h1]
  have hl := heightF_lower (by omega : 2*k ≤ b)
  have hlog := log_le_log (by positivity : 0 < (b:ℝ))
    (by linarith : (b:ℝ) ≤ 2+(b:ℝ))
  have hcast : 2*(C:ℝ)+2 ≤ k := by exact_mod_cast hk
  have hh1 := mul_le_mul_of_nonneg_right hcast (log_nat_nonneg (by omega : 0 < b))
  have hh2 := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) k)
  have hk' : 1 ≤ k := by omega
  have hbb := log_two_base hk' le_rfl
  have hm : (b:ℝ) ≤ (2*k:ℝ)^(2*C+2) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    push_cast
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ))
    unfold baseCost at hbb hh
    linarith only [hl,hh,hh1,hh2,hbb]
  exact_mod_cast hm

#print axioms BlockATG.Ratios.polynomial_of_common
end BlockATG.Ratios
