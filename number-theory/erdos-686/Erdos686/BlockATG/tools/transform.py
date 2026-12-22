"""Targeted modifications to the growing-column height comparison.
Changes are applied in a fresh namespace. The OpenAI modules remain byte-identical.
"""
from pathlib import Path
import re
BASE=Path(__file__).parent

def replace_section(s,a,b,new):
    i=s.index(a)
    j=s.index(b,i)
    return s[:i]+new+s[j:]

def transform(path,s):
    if path in ("Reduction","Asymptotic"):
        return (BASE/"inputs"/(path+".lean.in")).read_text(encoding="utf8")
    if path=="Outer":
        s=s[:s.index("/-- Singmaster's conjecture relative")]
        s=s.replace("import Singmaster.InteriorBridge\n","")
        s=replace_section(s,"/-- There is an absolute cutoff","theorem outer :",
                          "/-- Exclude a family of cofactor-small, separated pairs. -/\n")
        s+="""
/-- An absolute cutoff, also allowing equal block lengths. -/
theorem no_pair : ∃ m : ℕ, ∀ N x y, ¬ Conflict m N x y := by
  by_contra! bad
  choose N x y hx using bad
  exact outer ⟨N,x,y,hx⟩

#print axioms Singmaster.no_pair
end Singmaster
"""
    if path=="Normals":
        s=s.replace("import Singmaster.Core","import Mathlib.Data.Nat.Choose.Bounds\nimport Mathlib.Data.Set.Card")
    if path=="Separation":
        s="""import Singmaster.Reduction
set_option autoImplicit false
namespace Singmaster

theorem direction_separation {m t a b k l C : ℕ} {c d : ℤ}
    (h : Conflict m t (a,k) (b,l)) (hc : c ≠ 0 ∨ d ≠ 0)
    (hm : 3*(2+2*(C+c.natAbs+d.natAbs)) < m) :
    C*l < (c*(a:ℤ)+d*(b:ℤ)).natAbs :=
  lt_of_le_of_lt (Nat.mul_le_mul_right l (by omega : C ≤ m)) (h.sep c d hc (by omega))

"""+s[s.index("/-- The same bound on all grid translates."):]
    if path=="TrueGrid":
        s="import Singmaster.Reduction\n"+s
        s=s.replace("translated binomial row","translated block with common divisor N")
        s=s.replace("def trueY (a k U u", "def trueY (N a k U u")
        s=s.replace("  k.factorial *","  multiplierOf N a k *")
        s=s.replace("(ht : a.choose k = t)","(ht : BlockEq t a k)")
        s=s.replace("Nat.descFactorial_eq_factorial_mul_choose a k, ht","show a.descFactorial k = t * multiplierOf t a k from ht")
        s=s.replace("{a k U u : ℕ}","{N a k U u : ℕ}")
        s=s.replace("trueY a k U","trueY N a k U").replace("t * trueY N","t * trueY t")
        s=s.replace("(trueY N a k U u : K)", "(trueY t a k U u : K)")
        s=s.replace("(Nat.factorial_pos _)","(multiplier_pos N a k)")
        s=s.replace("k^k", "multiplierOf N a k")
        s=s.replace("(Nat.factorial_le_pow _) h1","(le_refl _) h1")
    if path=="ProbeSite":
        s=s.replace("theorem strict : l 0 < l 1", "theorem ordered : l 0 ≤ l 1")
        s=s.replace("exact hh.2.2.2.1", "exact hh.sorted")
        s=replace_section(s,"theorem choose (i", "theorem extra_le (i", """theorem blocks (i : Fin 2) : BlockEq N (a i) (l i) := by
  obtain ⟨_,_,hh⟩ := h.problem
  fin_cases i
  · exact hh.first
  · exact hh.second

theorem big (i : Fin 2) : 2*l i ≤ a i := by
  obtain ⟨_,_,hh⟩ := h.problem
  fin_cases i
  · exact hh.bigFirst
  · exact hh.bigSecond

theorem value_pos : 0 < N := by
  obtain ⟨w,_,hh⟩ := h.problem
  have := hh.large
  omega

""")
        s=s.replace(":= hc.2.2.1",":= hc.long")
    if path=="ProbeTruth":
        s=s.replace("(hN : a.choose l = N)", "(hN : BlockEq N a l)")
        s=s.replace("trueY (a i)", "trueY N (a i)").replace("trueY a l", "trueY N a l")
        # N is implicit on lemmas already using the digit representation.
        for name in ("def truePoint ", "theorem truePoint_map ", "theorem wThrough_truePoint_sx",
                     "theorem wThrough_truePoint_sy", "theorem center_truePoint "):
            i=s.index(name)
            j=s.index("(θ : ℕ)",i)
            s=s[:j]+"(N θ : ℕ)"+s[j+len("(θ : ℕ)"):]
    if path in ("ProbeTruth","Roots/Plan"):
        s=s.replace("(a i).choose (l i) = N","BlockEq N (a i) (l i)")
    # Pass the common divisor through the true points over every target ring.
    s=re.sub(r"((?:truePoint|truePoint_map) [^\n]*?) D\.a D\.l D\.U D\.θ D\.d",
             r"\1 D.a D.l D.U D.N D.θ D.d",s)
    s=re.sub(r"(\b(?:truePoint|truePoint_map) [^\n]*?) a l U θ d",r"\1 a l U N θ d",s)
    s=s.replace("trueY (D.a i)","trueY D.N (D.a i)")
    s=s.replace("trueY _ _ _ (u i).val","trueY _ _ _ _ (u i).val")
    s=s.replace("h.strict.le","h.ordered").replace("h.shape.strict.le","h.shape.ordered")
    s=s.replace("h.shape.strict,","h.shape.ordered,")
    s=s.replace("h.sorted.le","h.sorted").replace("u.window.sorted.le","u.window.sorted")
    s=s.replace("hchoose","hblock")
    if path=="ProbeCertificate":
        s=s.replace("u h.choose","u h.blocks")
    if path=="Roots/Radix":
        s=s[:s.index("/-- Elementary lower bound for a binomial coefficient")]+"end Singmaster.Roots\n"
    if path=="Roots/Window":
        s=s.replace("l₀ < l₁","l₀ ≤ l₁").replace("sorted : D.l 0 < D.l 1", "sorted : D.l 0 ≤ D.l 1")
        s=s.replace("def friction : ℝ := (D.K:ℝ)*log (2*D.K)", """def friction : ℝ := charge D.N (D.a 0) (D.l 0) (D.a 1) (D.l 1)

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
""")
    if path=="Roots/Costs":
        s=s.replace("(1+(D.l i:ℝ))^(D.l i)", "(1+(multiplierOf D.N (D.a i) (D.l i):ℝ))")
        s=s.replace("have hl : 1 ≤ (1+(l:ℝ))^l := one_le_pow₀ (by simp)",
                    "have hl : 1 ≤ (1+(multiplierOf D.N a l:ℝ)) := by simp")
        s=s.replace("(trueY a l U u:ℝ) ≤ (l:ℝ)^l", "(trueY D.N a l U u:ℝ) ≤ (multiplierOf D.N a l:ℝ)")
        s=s.replace("exact_mod_cast trueY_le hu.le","exact_mod_cast trueY_le (N:=D.N) hu.le")
        s=s.replace("· exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _).trans",
                    "· exact (le_add_of_nonneg_left zero_le_one).trans")
        s=s.replace("D.l i * Real.log (1+(D.l i:ℝ))","Real.log (1+(multiplierOf D.N (D.a i) (D.l i):ℝ))")
        s=s.replace("Real.log_pow, Real.log_pow,\n    Nat.cast_mul,Nat.cast_ofNat]", "Real.log_pow,\n    Nat.cast_mul,Nat.cast_ofNat]")
    if path=="Roots/Scalars":
        s=s.replace("K log(2K), where K is the larger column.","the maximum of the two row losses and K log(2K).")
        s=s.replace("le_mul_of_one_le_right (by positivity) h.Klog",
                    "le_trans (le_mul_of_one_le_right (by positivity) h.Klog) D.base_le")
        s=s.replace("le_mul_of_one_le_left (by linarith [h.Klog]) (by linarith [h.Kbig])",
                    "le_trans (le_mul_of_one_le_left (by linarith [h.Klog]) (by linarith [h.Kbig])) D.base_le")
        s=s.replace("(mul_le_mul_of_nonneg_right hx (by linarith [h.Klog]))",
                    "((mul_le_mul_of_nonneg_right hx (by linarith [h.Klog])).trans D.base_le)")
        s=replace_section(s,"  have hh := log_row", "theorem power_log", """  have hm := D.rowLoss_le i
  unfold rowLoss at hm
  have hh := (le_max_right _ _).trans hm
  unfold L
  linarith

""")
        s=s.replace("have ht := h.sum_bound (h.col i) (h.log_one_le (h.col i)) (Nat.cast_nonneg _)",
                    "have ht := D.factor_le i")
        s=s.replace("trueY_pos (u:=u)", "trueY_pos (N:=D.N) (u:=u)")
        s=s.replace("(1+(D.l i:ℝ))^D.l i", "(1+(multiplierOf D.N (D.a i) (D.l i):ℝ))")
        s=s.replace("(D.l i:ℝ)^D.l i", "(multiplierOf D.N (D.a i) (D.l i):ℝ)")
        s=s.replace("exact_mod_cast trueY_le hu.le","exact_mod_cast trueY_le (N:=D.N) hu.le")
        s=s.replace("exact hh.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (by simp) _)",
                    "exact hh.trans (mul_le_mul (le_add_of_nonneg_left zero_le_one)")
        s=s.replace("unfold nodeSize;positivity),log_pow,log_pow] at hp",
                    "unfold nodeSize;positivity),log_pow] at hp")
        s=s.replace("    unfold friction\n    linarith [mul_le_mul_of_nonneg_right hm",
                    "    linarith [D.base_le,mul_le_mul_of_nonneg_right hm")
    if path=="Roots/TrueArch":
        s=s.replace("apply LE.le.trans _ h.small\n    exact mul_le_mul","apply LE.le.trans _ (D.base_le.trans h.small)\n    exact mul_le_mul")
    if path=="Roots/GearScale":
        s=s.replace("(K_log u)).trans u.window.small","(K_log u)).trans (D.base_le.trans u.window.small)")
        s=s.replace(":= le_mul_of_one_le_right (by positivity) (K_log u)",":= le_trans (le_mul_of_one_le_right (by positivity) (K_log u)) D.base_le")
        s=s.replace("rw [mul_comm (log _) _,← Plan.friction]\n  exact add_le_add_left h₂ _",
                    "rw [mul_comm (log _) _]\n  exact add_le_add h₂ D.base_le")
    if path=="Roots/Prepare":
        s=s.replace("hh.2.2.2.1","hh.sorted").replace("(h n).2.2.2.1","(h n).sorted")
        s=s.replace("hxy.le","hxy").replace("hblock := hs.choose","hblock := hs.blocks")
        s=replace_section(s,"theorem friction_le ", "theorem eventually_prepare", "")
        s=replace_section(s,"  have hEq' : D.K", "  obtain ⟨E,ea,el,en,ew⟩", """  have hbig : 50 ≤ D.L := hEq.symm ▸ hL
  have hr' : D.friction / D.L ≤ min (1/64) (ε/40) := by
    rw [Plan.friction,ha,hl,hnum,hEq]
    exact le_of_lt hsmall
  have hpos : 0 < D.L := by linarith
  have c₁ := (div_le_iff₀ hpos).mp (hr'.trans (min_le_left _ _))
  have c₂ := (div_le_iff₀ hpos).mp (hr'.trans (min_le_right _ _))
  have h₁ : 32*D.friction ≤ D.L := by linarith
  have h₂ : 20*D.friction ≤ ε*D.L := by linarith [mul_nonneg hε.le hpos.le]
""")
    return s
