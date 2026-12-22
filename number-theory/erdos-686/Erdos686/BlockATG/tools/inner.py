"""Port only the MRSTT distance proof. No bound for Pascal multiplicities is imported."""
import re
from hashlib import sha256

HEAD = """/- Modified 2026-12-22 for valuation agreement and equal lengths.
Based on the uniform MRSTT port in famininoo/singmaster-lean d645e6b0d695ce6121d4e5594a84c00d60c6ecdd.
See upstream/uniform/LICENSE-SingmasterBounds, upstream/LICENSE and upstream/NOTICE. -/
"""

def edit(path, src):
    s=src
    if path=="Legendre":
        s=s.replace("sum_fract_eq_of_choose_eq","sum_fract_eq_of_valuation_eq")
        s=s.replace("(h : n.choose k = n'.choose k')", "(h : (n.choose k).factorization p = (n'.choose k').factorization p)")
    if path in ("Distance/Identity","Distance/IdentityBound"):
        s=s.replace("(hc : n.choose m = n'.choose m')", """(hc : ∀ p ∈ primeWindow P,
      (n.choose m).factorization p = (n'.choose m').factorization p)""")
        s=s.replace("sum_fract_eq_of_choose_eq hpp hmn hmn' h1 h2 hc","sum_fract_eq_of_valuation_eq hpp hmn hmn' h1 h2 (hc p hp)")
    if path in ("Distance/Casework","Scale"):
        s=s.replace("m' < m","m' ≤ m")
    if path=="Scale":
        from choose_window import avoid
        s=avoid(s)
    if path=="Distance":
        s=s.replace("import Singmaster.LeftHalf\n","")
        s=s[:s.index("theorem choose_lt_choose_succ")]+s[s.index("theorem six_nonneg"):]
        s=s.replace("theorem distance_bound (hE : PrimeEquidistribution)", "theorem distance_above (hE : PrimeEquidistribution) (R : ℕ)")
        s=s.replace("1 ≤ m' → m' < m → 2 * m ≤ n → 2 * m' ≤ n' → n.choose m = n'.choose m' →",
                    """1 ≤ m' → m' ≤ m → 2 * m ≤ n → 2 * m' ≤ n' → n < n' →
      ∀ S : Finset ℕ, S.card ≤ R →
      (∀ p : ℕ, p.Prime → Nat.log 2 p ∉ S → (n.choose m).factorization p = (n'.choose m').factorization p) →""")
        s=s.replace("exists_good_scale ε hε0 hε1","exists_good_scale R ε hε0 hε1")
        s=s.replace("hm'm h2m h2m' hc hN","hm'm h2m h2m' hnn' S hS hc hN")
        s=s.replace("⟨P, hP1, hP2, hP3, hP4⟩ := hscale m", "⟨P, hP1, hiP, hP2, hP3, hP4⟩ := hscale S hS m")
        s=s.replace("  have hnn' : n < n' := lt_of_choose_eq hm'1 hm'm h2m hc\n","")
        s=s.replace("hmR : (m' : ℝ) < m","hmR : (m' : ℝ) ≤ m")
        s=s.replace("  obtain ⟨-, hL100, hBN, hW, hmain⟩", """  obtain ⟨i,hiP',hiS⟩ := hiP
  have hw : ∀ p ∈ primeWindow P,
      (n.choose m).factorization p = (n'.choose m').factorization p := by
    intro p hp
    obtain ⟨hl,hpp⟩ := mem_primeWindow hp
    apply hc p hpp
    have hz : Nat.log 2 p = i := by
      have hlt : 1 < Real.log P ^ (100:ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
      have hd := div_lt_self hP0 hlt
      rw [primeWindow,Finset.mem_filter,Finset.mem_Icc] at hp
      have hu : (p:ℝ) ≤ P + P / Real.log P ^ (100:ℝ) :=
        (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le (by positivity))
      have hhigh : (p:ℝ) < (2:ℝ)^(i+1) := by
        rw [pow_succ, ← hiP']
        linarith
      rw [hiP'] at hl
      exact Nat.log_eq_of_pow_le_of_lt_pow (by exact_mod_cast hl) (by exact_mod_cast hhigh)
    rwa [hz]
  obtain ⟨-, hL100, hBN, hW, hmain⟩""")
        s=s.replace("hm'n' hc hnn'le hn' hbound","hm'n' hw hnn'le hn' hbound")
    # Keep the original attribution and filenames in copyright comments.
    return HEAD+s.replace("import Singmaster.","import BlockPrime.").replace("namespace Singmaster","namespace BlockPrime").replace("end Singmaster","end BlockPrime").replace("open Singmaster", "open BlockPrime").replace("Singmaster.", "BlockPrime.")

def generate(get, files, root, seen, publish):
    def pick(path):
        data=get(path)
        if sha256(data).hexdigest()!=files[path]:
            raise ValueError(path)
        return data
    for key in ("uniform/LICENSE-SingmasterBounds","uniform/PrimeNumberTheoremAnd/LICENSE",
                "uniform/PrimeNumberTheoremAnd/PORT.txt","uniform/PrimeNumberTheoremAnd/CITATION.cff",
                "uniform/Verify.lean","uniform/verification/VerifyIndependent.lean",
                "uniform/verification/checker-blobs.txt"):
        publish(root/"upstream"/key,pick(key))
    def visit(m):
        if m in seen or not m.startswith(("BlockPrime.", "PrimeNumberTheoremAnd.")):
            return
        seen.add(m)
        rel=m.replace(".","/")+".lean"
        data=pick("uniform/"+rel.replace("BlockPrime/","Singmaster/"))
        if m.startswith("BlockPrime."):
            if not m.startswith("BlockPrime.MRSTT"):
                raise ValueError("unexpected import "+m)
            data=edit(rel[len('BlockPrime/MRSTT/'):-5],data.decode()).encode()
        publish(root/"src"/rel,data)
        for i in re.findall(r'^(?:(?:public|private|meta|all)\s+)*import (?:all )?(\S+)',data.decode(),re.M):
            visit(i)
    for m in ("Distance","PrimeSums","ExpSumIntegers","Vinogradov"):
        visit("BlockPrime.MRSTT."+m)
