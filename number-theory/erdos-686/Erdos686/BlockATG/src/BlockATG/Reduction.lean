/- Modified for a separate common-divisor theorem on pairs of falling factorials,
2026-12-22. Derived from famininoo/singmaster-lean, uniform, commit
d645e6b0d695ce6121d4e5594a84c00d60c6ecdd. See upstream/LICENSE and NOTICE.
This file belongs to the BlockATG project. -/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The common-divisor problem. No binomial equalities are assumed. -/
set_option autoImplicit false
noncomputable section
namespace BlockATG
open Real

/-- Keep the artificial zero and off-domain cases positive. -/
def multiplierOf (N a k : ℕ) := max 1 (a.descFactorial k / N)

theorem multiplier_pos (N a k : ℕ) : 0 < multiplierOf N a k :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

def BlockEq (N a k : ℕ) : Prop := a.descFactorial k = N * multiplierOf N a k

theorem blockEq_of_dvd {N a k : ℕ} (hk : k ≤ a) (hd : N ∣ a.descFactorial k) :
    BlockEq N a k := by
  have h := Nat.mul_div_cancel' hd
  have hp := Nat.descFactorial_pos.mpr hk
  have hq : 1 ≤ a.descFactorial k / N := by
    by_contra! hn
    rw [Nat.lt_one_iff.mp hn, mul_zero] at h
    exact hp.ne h
  unfold BlockEq multiplierOf
  rw [max_eq_right hq]
  exact h.symm

def rowLoss (N a k : ℕ) : ℝ :=
  max (log (1+(multiplierOf N a k:ℝ))) ((k:ℝ)*log (2+(a:ℝ))-log N)

def charge (N a k b l : ℕ) : ℝ :=
  max ((l:ℝ)*log (2*l)) (max (rowLoss N a k) (rowLoss N b l))

structure Conflict (m N : ℕ) (x y : ℕ × ℕ) : Prop where
  first : BlockEq N x.1 x.2
  second : BlockEq N y.1 y.2
  bigFirst : 2*x.2 ≤ x.1
  bigSecond : 2*y.2 ≤ y.1
  long : m+2 ≤ x.2
  sorted : x.2 ≤ y.2
  large : m+2 ≤ N
  light : charge N x.1 x.2 y.1 y.2 / log N ≤ 1/((m:ℝ)+1)
  sep : ∀ c d : ℤ, c ≠ 0 ∨ d ≠ 0 → c.natAbs + d.natAbs ≤ m →
    m * y.2 < (c*(x.1:ℤ) + d*(y.1:ℤ)).natAbs

def Outer : Prop :=
  ¬ ∃ (t : ℕ → ℕ) (u v : ℕ → ℕ × ℕ), ∀ m, Conflict m (t m) (u m) (v m)

end BlockATG
