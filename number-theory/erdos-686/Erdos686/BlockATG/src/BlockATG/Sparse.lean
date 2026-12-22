import BlockATG.LargeLength
import Mathlib.Analysis.SpecificLimits.Normed

/-! Uniform divergence of the number of prime factors of an integer ratio.
The constants depend on their number, never on the primes or exponents. -/
set_option autoImplicit false
noncomputable section
namespace BlockATG.Ratios
open Real Finset Filter

variable {a b N k R : ℕ}

theorem Representation.pos (hr : Representation N a b k) : 0 < N := by
  have he := hr.eq
  by_contra! h
  rw [show N = 0 by omega,zero_mul] at he
  exact (Nat.descFactorial_pos.mpr hr.last).ne' he

theorem whole_factors (hr : Representation N a b k) :
    N ≤ b^N.primeFactors.card := by
  have hk := hr.length
  have hb := hr.last
  have hd : N ∣ b.choose k := by rw [hr.choose_eq]; exact dvd_mul_right _ _
  calc
    N = ∏ p ∈ N.primeFactors, p^N.factorization p := Nat.prod_primeFactors_pow_factorization hr.pos.ne'
    _ ≤ ∏ _ ∈ N.primeFactors, b := by
      apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      intro p hm
      have hh := (exact_prime_power_residue (by omega) hb hd hm).1
      by_contra! hq
      rw [Nat.mod_eq_of_lt hq] at hh
      omega
    _ = b^N.primeFactors.card := prod_const _

theorem sparse_valuations (hr : Representation N a b k) :
    ∀ p : ℕ, p.Prime → Nat.log 2 p ∉ N.primeFactors.image (Nat.log 2) →
    (a.choose k).factorization p = (b.choose k).factorization p := by
  intro p hp h
  have hz : N.factorization p = 0 := by
    by_contra hn
    exact h (mem_image_of_mem _ (Nat.mem_primeFactors.mpr
      ⟨hp,Nat.dvd_of_factorization_pos hn,hr.pos.ne'⟩))
  rw [hr.choose_eq, Nat.factorization_mul hr.pos.ne' (Nat.choose_ne_zero hr.first),
      Finsupp.add_apply,hz,zero_add]

theorem height_dichotomy (hU : UniformBound) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ N a b k R : ℕ, C ≤ k → 2*(C+1)*R ≤ k →
      Representation N a b k → N ≤ b^R → b ≤ (2*k)^(2*C+2) := by
  obtain ⟨C,hC,h⟩ := hU
  refine ⟨C,hC,?_⟩
  intro N a b k R hk hR hr hN
  have ha := hr.first
  have hs := hr.separated
  have hb := hr.last
  have hb' : 0 < b := by omega
  have hk0 : 0 < k := by omega
  have hx := Nat.descFactorial_pos.mpr ha
  have hN' := hr.pos
  have hp := h _ a k b k hk le_rfl ha hb (Or.inl hs) (dvd_refl _)
    (show a.descFactorial k ∣ b.descFactorial k by rw [hr.eq]; exact dvd_mul_left _ _)
  have hadd : heightF b k = log N + heightF a k := by
    unfold heightF
    rw [hr.eq,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  change heightF a k ≤ (C:ℝ) * (baseCost k + (heightF a k - heightF a k) +
    (heightF b k - heightF a k)) at hp
  have hn := log_le_log (by positivity : 0 < (N:ℝ)) (by exact_mod_cast hN : (N:ℝ) ≤ (b:ℝ)^R)
  rw [log_pow] at hn
  have hh : heightF b k ≤ (C:ℝ)*baseCost k + ((C:ℝ)+1)*R*log b := by
    have h1 := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (C:ℝ)+1)
    rw [hadd] at hp ⊢
    linarith only [hp,h1]
  have hl := heightF_lower (by omega : 2*k ≤ b)
  have hlog := log_le_log (by positivity : 0 < (b:ℝ))
    (by linarith : (b:ℝ) ≤ 2+(b:ℝ))
  have hcast : 2*((C:ℝ)+1)*R ≤ k := by exact_mod_cast hR
  have hh1 := mul_le_mul_of_nonneg_right hcast (log_nat_nonneg (by omega : 0 < b))
  have hh2 := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) k)
  have hbb := log_two_base (by omega : 1 ≤ k) le_rfl
  have hm : (b:ℝ) ≤ (2*k:ℝ)^(2*C+2) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    push_cast
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ))
    unfold baseCost at hbb hh
    linarith only [hl,hh,hh1,hh2,hbb]
  exact_mod_cast hm

theorem first_endpoint (R D : ℕ) :
    ∃ L : ℕ, ∀ N a b k : ℕ, L ≤ k → Representation N a b k →
      N ≤ b^R → b ≤ (2*k)^D → 2*k ≤ a := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (2*D*R) (by norm_num : (1:ℝ) < 3/2)
  obtain ⟨L,hL⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  refine ⟨L,?_⟩
  intro N a b k hK hr hN hb
  have hk := hr.length
  have ha := hr.first
  have hs := hr.separated
  have hk' : 2*k ≤ k^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hk
  have hq : N ≤ k^(2*D*R) := by
    rw [pow_mul,pow_mul]
    exact hN.trans (Nat.pow_le_pow_left (hb.trans (Nat.pow_le_pow_left hk' _)) _)
  by_contra! hsmall
  have h1 : 3*a ≤ 2*b := by omega
  have h2 := Nat.pow_le_pow_left h1 k
  rw [mul_pow,mul_pow] at h2
  have h3 : 3^k ≤ 2^k * k^(2*D*R) := by
    apply le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < a) k)
    apply h2.trans
    rw [mul_assoc, mul_comm (k^_) (a^_)]
    exact Nat.mul_le_mul_left _ ((basic_growth hr).trans (Nat.mul_le_mul_left _ hq))
  have h4 : (k:ℝ)^(2*D*R) / (3/2:ℝ)^k < 1 := hL k hK
  rw [div_lt_iff₀ (by positivity),one_mul,div_pow,lt_div_iff₀ (by positivity),mul_comm] at h4
  exact (not_lt_of_ge (by exact_mod_cast h3)) h4

theorem many_of_inputs (hU : UniformBound) (hD : SameColumnEstimate) (R : ℕ) :
    ∃ K : ℕ, ∀ N a b k : ℕ, K ≤ k → Representation N a b k → R < N.primeFactors.card := by
  obtain ⟨C,hC,hc⟩ := height_dichotomy hU
  obtain ⟨T,ht⟩ := hD R
  obtain ⟨L,hL⟩ := first_endpoint R (2*C+2)
  obtain ⟨J,hj⟩ := exists_nat_gt (max T (exp ((2*((2*C+2:ℕ):ℝ))^3)))
  refine ⟨J+C+L+2*(C+1)*R,?_⟩
  intro N a b k hk hr
  by_contra! hw
  have hf := hr.length
  have hs := hr.separated
  have hb := hr.last
  have hN := (whole_factors hr).trans (Nat.pow_le_pow_right (by omega : 0 < b) hw)
  have h1 := hc N a b k R (by omega) (by omega) hr hN
  have h2 := hL N a b k (by omega) hr hN h1
  have hjk : (J:ℝ) ≤ k := by exact_mod_cast (by omega : J ≤ k)
  have hlog : (2*((2*C+2:ℕ):ℝ))^3 ≤ log (k:ℝ) :=
    (le_log_iff_exp_le (by positivity)).mpr (((le_max_right _ _).trans hj.le).trans hjk)
  have hT : T ≤ b := ((le_max_left _ _).trans hj.le).trans
    (by exact_mod_cast (by omega : J ≤ b))
  have h5 := poly_log hf hb h1 hlog
  have h6 := ht a b k (by omega) h2 (by omega) (N.primeFactors.image (Nat.log 2))
    (card_image_le.trans hw) (sparse_valuations hr) hT h5
  have h7 : (a:ℝ)+k ≤ b := by exact_mod_cast hs
  linarith only [h5,h6,h7]

#print axioms BlockATG.Ratios.many_of_inputs
end BlockATG.Ratios
