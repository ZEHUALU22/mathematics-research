import BlockATG.Estimate

/-! Pass from the tensor comparison for separated inputs to a bound
for every common divisor of two disjoint falling factorials. -/
set_option autoImplicit false
noncomputable section
namespace BlockATG
open Real

theorem get_conflict {N a k b l m : ℕ}
    (hk : 6*(m+1) ≤ k) (hkl : k ≤ l) (ha : k ≤ a) (hb : l ≤ b)
    (hdisj : a+l ≤ b ∨ b+k ≤ a)
    (hd : N ∣ a.choose k) (he : N ∣ b.choose l)
    (hh : 100*((m:ℝ)+1)*loss N a k b l < log N) :
    Conflict m N (a,k) (b,l) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (Nat.choose_ne_zero ha) hd)
  have da := choose_to_block hd
  have db := choose_to_block he
  have hk' : 1 ≤ k := by omega
  have hl : 1 ≤ l := by omega
  have bpos := base_pos hl
  have hx := log_of_dvd ha da
  have hy := log_of_dvd hb db
  have hbase : baseCost l ≤ loss N a k b l := by unfold loss; linarith
  have hpos := bpos.trans_le hbase
  have hcost : 2*baseCost l < log N := by
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hpos.le]
  have ga := endpoints_big hk' hkl ha da hcost
  have gb := endpoints_big hl le_rfl hb db hcost
  have hs : 2*l ≤ (2*l)^2 := Nat.le_self_pow (by decide) _
  have hA : 2*k ≤ a := by omega
  have hB : 2*l ≤ b := by omega
  have hlN : l < N := by
    by_contra! hn
    have hlr : 1 ≤ (l:ℝ) := by exact_mod_cast hl
    have h1 : (N:ℝ) ≤ 2*l := by exact_mod_cast (show N ≤ 2*l by omega)
    have h2 := log_le_log (by positivity) h1
    have h3 : log (2*l:ℝ) ≤ baseCost l :=
      le_mul_of_one_le_left (log_nonneg (by linarith)) hlr
    linarith
  refine ⟨blockEq_of_dvd ha da, blockEq_of_dvd hb db, hA,hB,
          show m+2 ≤ k by omega,hkl,by omega,?_,?_⟩
  · have hch : charge N a k b l ≤ loss N a k b l := by
      unfold charge
      refine max_le hbase (max_le ?_ ?_)
      · apply (row_bound hA hk' hkl da).trans
        unfold loss
        linarith
      · apply (row_bound hB hl le_rfl db).trans
        unfold loss
        linarith
    have hlog : 0 < log (N:ℝ) := by linarith
    apply (div_le_div_iff₀ hlog (show 0 < (m:ℝ)+1 by positivity)).mpr
    have heq := mul_le_mul_of_nonneg_right hch (show 0 ≤ (m:ℝ)+1 by positivity)
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hpos.le]
  · intro c d hcd hsum
    change m*l < (c*(a:ℤ)+d*(b:ℤ)).natAbs
    by_contra! hsmall
    have h₁ := Int.natAbs_sub_le (c*(a:ℤ)+d*(b:ℤ)) (d*(b:ℤ))
    have h₂ := Int.natAbs_sub_le (c*(a:ℤ)+d*(b:ℤ)) (c*(a:ℤ))
    rw [add_sub_cancel_right,Int.natAbs_mul,Int.natAbs_natCast,
        Int.natAbs_mul d,Int.natAbs_natCast] at h₁
    rw [add_sub_cancel_left,Int.natAbs_mul,Int.natAbs_natCast,
        Int.natAbs_mul c,Int.natAbs_natCast] at h₂
    have hml : m*l ≤ (2*l)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    by_cases hc : c = 0
    · have hdp := Int.natAbs_pos.mpr (hcd.resolve_left (not_not.mpr hc))
      have hle := Nat.mul_le_mul_right b hdp
      rw [Nat.one_mul] at hle
      simp only [hc,zero_mul,zero_add,Int.natAbs_mul,Int.natAbs_natCast] at hsmall
      omega
    by_cases hd' : d = 0
    · have hle := Nat.mul_le_mul_right a (Int.natAbs_pos.mpr hc)
      rw [Nat.one_mul] at hle
      simp only [hd',zero_mul,add_zero,Int.natAbs_mul,Int.natAbs_natCast] at hsmall
      omega
    have cp := Int.natAbs_pos.mpr hc
    have dp := Int.natAbs_pos.mpr hd'
    have heq := near_direction_bound (C:=m)
      ⟨hk',hA,hd⟩ ⟨hl,hB,he⟩ hkl hdisj cp dp (by omega) (by omega)
    have hh' : 100*((m:ℝ)+1) * (baseCost l + (heightF b l - log N)) < log N := by
      apply lt_of_le_of_lt _ hh
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold loss
      linarith
    exact close_impossible (by omega) hB hN (by omega) (by omega) (by omega) hh' db heq

theorem gcd_cost {N a k b l : ℕ}
    (hl : 1 ≤ l) (hkl : k ≤ l) (ha : k ≤ a) (hb : l ≤ b)
    (hd : N ∣ a.descFactorial k) (he : N ∣ b.descFactorial l) :
    log N ≤ baseCost l + log ((a.choose k).gcd (b.choose l)) := by
  let T := (a.choose k).gcd (b.choose l)
  have hT : 0 < T := Nat.pos_of_ne_zero
    (ne_zero_of_dvd_ne_zero (Nat.choose_ne_zero ha) (Nat.gcd_dvd_left _ _))
  have hN : 0 < N := Nat.pos_of_ne_zero
    (ne_zero_of_dvd_ne_zero (Nat.descFactorial_pos.mpr hb).ne' he)
  have hdiv : N ∣ l.factorial * T := by
    unfold T
    rw [←Nat.gcd_mul_left]
    apply Nat.dvd_gcd
    · rw [Nat.descFactorial_eq_factorial_mul_choose] at hd
      exact hd.trans (Nat.mul_dvd_mul_right (Nat.factorial_dvd_factorial hkl) _)
    · rwa [Nat.descFactorial_eq_factorial_mul_choose] at he
  have hf : 0 < (l.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hbound := log_le_log (by positivity : 0 < (N:ℝ))
    (show (N:ℝ) ≤ l.factorial * (T:ℝ) by
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos l) hT) hdiv)
  rw [log_mul hf.ne' (by positivity)] at hbound
  have hp : (l.factorial:ℝ) ≤ (2*l:ℝ)^l := by
    exact_mod_cast (Nat.factorial_le_pow l).trans
      (Nat.pow_le_pow_left (show l ≤ 2*l by omega) l)
  have hf' := log_le_log hf hp
  rw [log_pow] at hf'
  exact hbound.trans (add_le_add_left hf' _)

def UniformBound : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ N a k b l : ℕ, C ≤ k → k ≤ l → k ≤ a → l ≤ b →
    (a+l ≤ b ∨ b+k ≤ a) → N ∣ a.descFactorial k → N ∣ b.descFactorial l →
    log N ≤ (C:ℝ) * loss N a k b l

theorem uniform_of_cutoff (h : ∃ m : ℕ, ∀ N x y, ¬ Conflict m N x y) : UniformBound := by
  obtain ⟨m,hm⟩ := h
  refine ⟨300*(m+1)+1, by omega, ?_⟩
  intro N a k b l hk hkl ha hb hd h₁ h₂
  let T := (a.choose k).gcd (b.choose l)
  have hl : 1 ≤ l := by omega
  have hc : log N ≤ baseCost l + log T := gcd_cost hl hkl ha hb h₁ h₂
  have ht : log T ≤ 100*((m:ℝ)+1)*loss T a k b l := by
    by_contra! hlarge
    exact hm T (a,k) (b,l) (get_conflict (by omega) hkl ha hb hd
      (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) hlarge)
  have hbase : baseCost l ≤ loss N a k b l := by
    unfold loss
    linarith [log_of_dvd ha h₁,log_of_dvd hb h₂]
  have hh : loss T a k b l ≤ 3 * loss N a k b l := by
    unfold loss at hbase ⊢
    linarith
  have hbnd := mul_le_mul_of_nonneg_left hh (show 0 ≤ 100*((m:ℝ)+1) by positivity)
  push_cast
  linarith only [hbnd,hbase,ht,hc]

end BlockATG
