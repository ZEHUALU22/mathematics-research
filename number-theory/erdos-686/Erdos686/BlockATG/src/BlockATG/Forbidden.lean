import BlockATG.LargeLength
import BlockATG.Centered

/-! A single infinite progression of exponents fails simultaneously for all prime bases.
The theorem for rational quotients below includes starts n=0 and adjacent intervals. -/
set_option autoImplicit false
namespace BlockATG.Ratios

def Occurs (N : ℕ) : Prop :=
  ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n+k),
    (N:ℚ) = (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i))

theorem start_product (n k : ℕ) :
    (∏ i ∈ Finset.Icc 1 k, (n+i)) = (n+k).descFactorial k := by
  rw [Nat.descFactorial_eq_prod_range]
  apply Finset.prod_nbij' (fun i => k-i) (fun i => k-i) <;>
    simp only [Finset.mem_Icc,Finset.mem_range] <;> intros <;> omega

theorem to_representation {N : ℕ} (h : Occurs N) :
    ∃ a b k, Representation N a b k := by
  obtain ⟨k,hk,n,m,hm,he⟩ := h
  refine ⟨n+k,m+k,k,hk,by omega,by omega,?_⟩
  rw [start_product, start_product] at he
  have hd : (((n+k).descFactorial k:ℕ):ℚ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : k ≤ n+k)).ne'
  exact_mod_cast ((eq_div_iff hd).mp he).symm

theorem spacing_inequality (k : ℕ) (hk : 2 ≤ k) :
    (k-1)^2 ≤ 3*2^(k-2) := by
  by_cases h : k < 4
  · have hc : k = 2 ∨ k = 3 := by omega
    rcases hc with rfl|rfl <;> norm_num
  have hk4 : 4 ≤ k := by omega
  clear h hk
  induction k, hk4 using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [show k+1-2 = k-2+1 by omega,pow_succ 2 (k-2),Nat.add_sub_cancel]
    have hl : k^2 ≤ 2*(k-1)^2 := by
      have hs : 3 ≤ k-1 := by omega
      have he : k = (k-1)+1 := by omega
      nlinarith only [hs, Nat.mul_le_mul_left (k-1) hs, congrArg (fun x:ℕ => x^2) he]
    nlinarith only [hl,ih]

/-- A prime power with positive exponent divisible by k never has a
k-representation. The exclusion was discussed by vilc on 13 March 2026
in the Erdős #686 forum. This proof uses the exact paired product. -/
theorem length_not_dvd {p t a b k : ℕ} (hp : p.Prime) (ht : 0 < t)
    (hr : Representation (p^t) a b k) : ¬ k ∣ t := by
  intro hd
  have hk := hr.length
  have ha := hr.first
  have hs := hr.separated
  have hb := hr.last
  let P := p^(t/k)
  have heq : P^k = p^t := by
    unfold P
    rw [← pow_mul,Nat.div_mul_cancel hd]
  have he : b.descFactorial k = P^k * a.descFactorial k := by rw [heq]; exact hr.eq
  have he' : 0 < t/k := Nat.div_pos (Nat.le_of_dvd ht hd) (by omega)
  have hP : 2 ≤ P := hp.two_le.trans (Nat.le_self_pow (by omega : t/k ≠ 0) _)
  have hu := center_strict hk ha hb hP he
  have hl := center_close hk ha hb he
  have hstep := Nat.pow_le_pow_left (show center b k + 1 ≤ P*center a k by omega) 2
  have hlow : 3*b ≤ 2 * center b k := by unfold center; omega
  have hsize : (k-1)^2 ≤ 3*P^(k-2) :=
    (spacing_inequality k hk).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP _))
  have hhigh : P^2*(k-1)^2 ≤ 3*b := by
    apply (Nat.mul_le_mul_left (P^2) hsize).trans
    rw [mul_left_comm,← pow_add,Nat.add_sub_of_le hk,heq]
    exact Nat.mul_le_mul_left _ (prime_power_le hp hr)
  nlinarith only [hl,hstep,hlow,hhigh]

theorem exclude_divisible {p t K : ℕ} (hp : p.Prime)
    (hK : ∀ s a b k : ℕ, K ≤ k → ¬ Representation (p^s) a b k)
    (ht : 0 < t) (ht' : K.factorial ∣ t) : ¬ Occurs (p^t) := by
  intro h
  obtain ⟨a,b,k,hr⟩ := to_representation h
  by_cases hlarge : K ≤ k
  · exact hK t a b k hlarge hr
  have hk := hr.length
  exact length_not_dvd hp ht hr
    ((Nat.dvd_factorial (by omega : 0 < k) (by omega : k ≤ K)).trans ht')

theorem progression_of_large (hL : LargeExclusion) :
    ∃ M : ℕ, 0 < M ∧ ∀ p : ℕ, p.Prime → ∀ r : ℕ, 0 < r → ¬ Occurs (p^(2*M*r)) := by
  obtain ⟨K,hK⟩ := hL
  refine ⟨K.factorial, Nat.factorial_pos _, ?_⟩
  intro p hp r hr
  have hk := Nat.factorial_pos K
  apply exclude_divisible hp (hK p hp)
  · positivity
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

#print axioms BlockATG.Ratios.length_not_dvd

theorem square_counterexample (hL : LargeExclusion) :
    ∃ N : ℕ, 2 ≤ N ∧ IsSquare N ∧ ¬ Occurs N := by
  obtain ⟨M,hM,hh⟩ := progression_of_large hL
  refine ⟨2^(2*M*1),?_,?_,hh 2 Nat.prime_two 1 (by decide)⟩
  · exact Nat.le_self_pow (by omega) _
  · refine ⟨2^M,?_⟩
    rw [mul_one, mul_comm 2 M,pow_mul,sq]

#print axioms BlockATG.Ratios.square_counterexample
end BlockATG.Ratios
