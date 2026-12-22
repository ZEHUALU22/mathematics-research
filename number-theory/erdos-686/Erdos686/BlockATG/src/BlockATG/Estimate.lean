import BlockATG.FactorMass

/-! Elementary estimates for large common divisors of falling factorials.
The short-direction bound is deduced from disjointness, with either orientation. -/
set_option autoImplicit false
noncomputable section
namespace BlockATG

open Real

def baseCost (l : ℕ) := (l:ℝ)*log (2*l)
def heightF (a k : ℕ) := log (a.descFactorial k:ℝ)
def loss (N a k b l : ℕ) :=
  baseCost l + (heightF a k - log N) + (heightF b l - log N)

theorem log_nat_nonneg {x : ℕ} (hx : 0 < x) : 0 ≤ log (x:ℝ) :=
  log_nonneg (by exact_mod_cast (show 1 ≤ x from hx))

theorem log_two_base {k l : ℕ} (hl : 1 ≤ l) (hkl : k ≤ l) :
    (k:ℝ) * log 2 ≤ baseCost l := by
  have hh : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  exact mul_le_mul (by exact_mod_cast hkl) (log_le_log (by norm_num) (by linarith))
    (log_nonneg (by norm_num)) (by positivity)

theorem base_pos {l : ℕ} (hl : 1 ≤ l) : 0 < baseCost l := by
  have hh : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  exact mul_pos (by linarith) (log_pos (by linarith))

theorem log_of_dvd {N a k : ℕ} (hk : k ≤ a) (hd : N ∣ a.descFactorial k) :
    log (N:ℝ) ≤ heightF a k := by
  have hp := Nat.descFactorial_pos.mpr hk
  have hN : 0 < N := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hp.ne' hd)
  exact log_le_log (by positivity) (by exact_mod_cast Nat.le_of_dvd hp hd)

theorem choose_to_block {N a k : ℕ} (hd : N ∣ a.choose k) :
    N ∣ a.descFactorial k := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  exact dvd_mul_of_dvd_right hd _

theorem heightF_le {a k : ℕ} (ha : k ≤ a) :
    heightF a k ≤ (k:ℝ)*log (a:ℝ) := by
  have h : 0 < (a.descFactorial k:ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr ha
  have hp : (a.descFactorial k:ℝ) ≤ (a:ℝ)^k := by exact_mod_cast Nat.descFactorial_le_pow a k
  simpa only [heightF,log_pow] using log_le_log h hp

theorem heightF_lower {a k : ℕ} (ha : 2*k ≤ a) :
    (k:ℝ)*log (2+a) ≤ (k:ℝ)*log 2 + heightF a k := by
  have hi := Nat.pow_le_pow_left (by omega : 2+a ≤ 2*(a+1-k)) k
  rw [mul_pow] at hi
  have hh : (2+(a:ℝ))^k ≤ (2:ℝ)^k * (a.descFactorial k:ℝ) := by
    exact_mod_cast hi.trans (Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial a k))
  have h := log_le_log (by positivity) hh
  have hp : 0 < (a.descFactorial k:ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : k ≤ a)
  rwa [log_mul (by positivity) hp.ne',log_pow,log_pow] at h

theorem row_bound {N a k l : ℕ} (ha : 2*k ≤ a) (hk : 1 ≤ k) (hkl : k ≤ l)
    (hd : N ∣ a.descFactorial k) :
    rowLoss N a k ≤ baseCost l + (heightF a k - log N) := by
  have hp := Nat.descFactorial_pos.mpr (show k ≤ a by omega)
  have hN : 0 < N := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hp.ne' hd)
  have ht := log_two_base (hk.trans hkl) hkl
  unfold rowLoss
  refine max_le ?_ ?_
  · have hm : 1 ≤ (multiplierOf N a k:ℝ) := by
      exact_mod_cast (show 1 ≤ multiplierOf N a k from multiplier_pos N a k)
    have h := log_le_log (by positivity : 0 < 1+(multiplierOf N a k:ℝ))
      (by linarith : 1+(multiplierOf N a k:ℝ) ≤ 2*(multiplierOf N a k:ℝ))
    rw [log_mul (by norm_num) (by linarith)] at h
    have hf : heightF a k = log N + log (multiplierOf N a k:ℝ) := by
      unfold heightF
      rw [show a.descFactorial k = N * multiplierOf N a k from blockEq_of_dvd (by omega) hd,
          Nat.cast_mul,log_mul (by positivity) (by linarith)]
    have hlo : log 2 ≤ (k:ℝ)*log 2 := le_mul_of_one_le_left
      (log_nonneg (by norm_num)) (by exact_mod_cast hk)
    linarith
  · linarith [heightF_lower ha]

theorem log_small {z l : ℕ} (_hl : 1 ≤ l) (hz : 0 < z) (h : z ≤ (2*l)^2) :
    log (z:ℝ) ≤ 2 * log (2*l) := by
  have he : (z:ℝ) ≤ (2*(l:ℝ))^2 := by exact_mod_cast h
  have hh := log_le_log (by positivity) he
  rwa [log_pow,Nat.cast_ofNat] at hh

theorem endpoints_big {N a k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) (ha : k ≤ a)
    (hd : N ∣ a.descFactorial k) (hL : 2*baseCost l < log N) : (2*l)^2 < a := by
  by_contra! h
  have hlog := log_small (hk.trans hkl) (hk.trans ha) h
  have hN := (log_of_dvd ha hd).trans (heightF_le ha)
  have h₂ := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) k)
  have hl : 1 ≤ (l:ℝ) := by exact_mod_cast hk.trans hkl
  have h₃ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkl : (k:ℝ) ≤ l)
    (log_nonneg (show 1 ≤ 2*(l:ℝ) by linarith))
  unfold baseCost at hL
  linarith

theorem fac_bound {e l : ℕ} (he : 1 ≤ e) (hel : e ≤ l) :
    log ((e*l).factorial:ℝ) ≤ 2*e*baseCost l := by
  have hl := he.trans hel
  have hp : 0 < ((e*l).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hh := log_le_log hp
    (show ((e*l).factorial:ℝ) ≤ ((e*l:ℕ):ℝ)^(e*l) by exact_mod_cast Nat.factorial_le_pow _)
  rw [log_pow] at hh
  have hz : e*l ≤ (2*l)^2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have h := mul_le_mul_of_nonneg_left (log_small hl (Nat.mul_pos he hl) hz)
    (Nat.cast_nonneg (α:=ℝ) (e*l))
  apply hh.trans
  rw [Nat.cast_mul] at h ⊢
  unfold baseCost
  linarith

theorem close_impossible {N b l m e : ℕ}
    (hl : 6 ≤ l) (hb : 2*l ≤ b) (hN : 0 < N)
    (he : 1 ≤ e) (hel : e ≤ l) (hem : e ≤ 2*m)
    (hL : 100*((m:ℝ)+1) * (baseCost l + (heightF b l - log N)) < log N)
    (hdiv : N ∣ b.descFactorial l) (ht : N ≤ b^(l/2+1)*(e*l).factorial) : False := by
  have hlog := log_le_log (by positivity : 0 < (N:ℝ))
    (show (N:ℝ) ≤ (b:ℝ)^(l/2+1) * ((e*l).factorial:ℝ) by exact_mod_cast ht)
  have hp : 0 < ((e*l).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hbn : 0 < b := by omega
  rw [log_mul (by positivity) hp.ne',log_pow] at hlog
  have hhalf : 3 * ((l/2+1:ℕ):ℝ) ≤ 2*l := by
    exact_mod_cast (show 3 * (l/2+1) ≤ 2*l by omega)
  have hbound := mul_le_mul_of_nonneg_right hhalf (log_nat_nonneg hbn)
  have hsm := mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) (by linarith : (b:ℝ) ≤ 2+b)) (Nat.cast_nonneg (α:=ℝ) l)
  have hbase := base_pos (by omega : 1 ≤ l)
  have hfactor := fac_bound he hel
  have hf := mul_le_mul_of_nonneg_right (show (e:ℝ) ≤ 2*m by exact_mod_cast hem) hbase.le
  have hmore := log_of_dvd (show l ≤ b by omega) hdiv
  have hplus := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sub_nonneg.mpr hmore)
  have hpos := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hbase.le
  have hl2 := log_two_base (by omega : 1 ≤ l) (le_refl l)
  linarith only [hlog,hbound,hsm,heightF_lower hb,hbase,hfactor,hf,hmore,hplus,hpos,hl2,hL]

end BlockATG
