/- Modified for a separate common-divisor theorem on pairs of falling factorials,
2026-12-22. Derived from famininoo/singmaster-lean, uniform, commit
d645e6b0d695ce6121d4e5594a84c00d60c6ecdd. See upstream/LICENSE and NOTICE.
This file belongs to the BlockATG project. -/
import BlockATG.Reduction
set_option autoImplicit false
namespace BlockATG

theorem direction_separation {m t a b k l C : ℕ} {c d : ℤ}
    (h : Conflict m t (a,k) (b,l)) (hc : c ≠ 0 ∨ d ≠ 0)
    (hm : 3*(2+2*(C+c.natAbs+d.natAbs)) < m) :
    C*l < (c*(a:ℤ)+d*(b:ℤ)).natAbs :=
  lt_of_le_of_lt (Nat.mul_le_mul_right l (by omega : C ≤ m)) (h.sep c d hc (by omega))

/-- The same bound on all grid translates. The margin for each coordinate
is explicit, so that it applies simultaneously to each bounded family. -/
theorem shifted_direction_nonzero {m t a b k l D u v i j : ℕ} {c d : ℤ}
    (h : Conflict m t (a,k) (b,l)) (hc : c ≠ 0 ∨ d ≠ 0)
    (hu : u ≤ D*l) (hv : v ≤ D*l) (hi : i ≤ D*l) (hj : j ≤ D*l)
    (hm : 3*(2+2*((c.natAbs+d.natAbs)*(2*D)+c.natAbs+d.natAbs)) < m) :
    c*((a:ℤ)+u)+d*((b:ℤ)+v) ≠ c*(i:ℤ)+d*(j:ℤ) := by
  intro he
  have hsep := direction_separation h hc hm
  have heq : c*(a:ℤ)+d*(b:ℤ) = c*((i:ℤ)-u)+d*((j:ℤ)-v) := by
    rw [mul_add, mul_add] at he
    rw [mul_sub, mul_sub]
    omega
  apply hsep.not_ge
  rw [heq]
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_mul, Int.natAbs_mul, Nat.add_mul, Nat.add_mul,
    Nat.mul_assoc c.natAbs, Nat.mul_assoc d.natAbs, Nat.mul_assoc 2]
  have h₁ := Int.natAbs_sub_le (i:ℤ) u
  have h₂ := Int.natAbs_sub_le (j:ℤ) v
  simp only [Int.natAbs_natCast] at h₁ h₂
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

/-- A single threshold works for all bounded normals and all base points. -/
theorem bounded_direction_nonzero {m t a b k l D A u v i j : ℕ} {c d : ℤ}
    (h : Conflict m t (a,k) (b,l)) (hc : c ≠ 0 ∨ d ≠ 0)
    (hc' : c.natAbs ≤ A) (hd' : d.natAbs ≤ A)
    (hu : u ≤ D*l) (hv : v ≤ D*l) (hi : i ≤ D*l) (hj : j ≤ D*l)
    (hm : 3*(2+2*((A+A)*(2*D)+A+A)) < m) :
    c*((a:ℤ)+u)+d*((b:ℤ)+v) ≠ c*(i:ℤ)+d*(j:ℤ) := by
  have hprod := Nat.mul_le_mul_right (2*D) (Nat.add_le_add hc' hd')
  exact shifted_direction_nonzero h hc hu hv hi hj (by omega)

end BlockATG
