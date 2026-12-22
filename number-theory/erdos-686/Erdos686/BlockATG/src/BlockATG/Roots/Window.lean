/- Modified for a separate common-divisor theorem on pairs of falling factorials,
2026-12-22. Derived from famininoo/singmaster-lean, uniform, commit
d645e6b0d695ce6121d4e5594a84c00d60c6ecdd. See upstream/LICENSE and NOTICE.
This file belongs to the BlockATG project. -/
import BlockATG.Roots.Costs
import BlockATG.ProbeSite

/-! Fully numerical input and output for choosing simulation data along
an outer conflict sequence. -/

set_option autoImplicit false
noncomputable section
namespace BlockATG.Roots
open Real

structure Setup (s q t k R c₀ : ℕ) (η α β : ℝ) : Prop where
  scale : WittScale s q
  ht : 2*(200*q) ≤ t
  large : 2*cost (wElimCost s q) < t
  hs : 0 < s
  hk : 0 < k
  hc₀ : 0 < c₀
  hη : 0 < η
  hη' : η ≤ 1/4
  hηt : η*t ≤ 1/16
  hα : 0 < α
  hβ : α < β

namespace Plan
variable {ι : Type*} {k : ℕ} (D : Plan ι k)

def L := log D.N
def K : ℕ := D.l 1
def friction : ℝ := charge D.N (D.a 0) (D.l 0) (D.a 1) (D.l 1)

theorem base_le : (D.K:ℝ)*log (2*D.K) ≤ D.friction := le_max_left _ _

theorem rowLoss_le (i : Fin 2) : rowLoss D.N (D.a i) (D.l i) ≤ D.friction := by
  unfold friction charge
  apply LE.le.trans _ (le_max_right _ _)
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem factor_le (i : Fin 2) :
    log (1+(multiplierOf D.N (D.a i) (D.l i):ℝ)) ≤ D.friction :=
  (le_max_left _ _).trans (D.rowLoss_le i)

def forbidden (c₀ : ℕ) : ℕ := D.N * c₀ * D.c.natAbs * (D.S 0).bad * (D.S 1).bad

end Plan

/-- The post-selection interface.  No restriction compares the sizes of
the two columns other than l₀ ≤ l₁; the genuine small root logarithm is
kept separately. -/
structure Window (s q t c₀ : ℕ) (η α β ε : ℝ) {k R : ℕ} (D : Plan (Fin R) k) : Prop where
  shape : Probes.Shape s q t D.N D.a D.l D.U η
  precision : D.r = 2*s-1
  floors : ∀ i, D.U i = ⌊η*D.l i⌋₊
  lower : ∀ i, η*D.l i/2 ≤ D.U i
  big : 1 ≤ D.L
  sorted : D.l 0 ≤ D.l 1
  injective : Function.Injective D.ℓ
  interval : ∀ j, α*D.L ≤ log (D.ℓ j) ∧ log (D.ℓ j) ≤ β*D.L
  large : ∀ j, D.K < D.ℓ j
  avoids : ∀ j, ¬ D.ℓ j ∣ D.forbidden c₀
  small : D.friction ≤ ε*D.L
  rows : ∀ i, log (2+(D.a i:ℝ)) ≤ (1+ε)*D.L / D.l i
  theta : log (2+(D.θ:ℝ)) ≤ (1/(k:ℝ)+ε)*D.L
  digit : ∀ b, log (2+(D.d b:ℝ)) ≤ (1/(k:ℝ)+ε)*D.L
  y : ∀ i u, u < D.U i →
    log (2+(trueY D.N (D.a i) (D.l i) (D.U i) u:ℝ)) ≤ (η+ε)*D.L
  common : ∀ i, log (D.commonCap i s) ≤ ε*D.L
  truth : ∀ i, log (D.trueCap i s) ≤ (3*η+ε)*D.L
  auxiliary : ∀ j i, log (D.auxCap j i s) ≤
    ε*D.L + (4/η)*((k:ℝ)+1)*D.r*log (D.ℓ j)

end BlockATG.Roots
