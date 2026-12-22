"""Adapt the residue grouping and matching lemmas to two divisibility hypotheses.
The original proof used ordered heights from an equality of two binomial coefficients.
Here the order of the endpoints is free, and we use actual disjointness.
"""
def adapt(load):
    def chunk(module, first, last="end Singmaster"):
        s=load("uniform/Singmaster/"+module+".lean").decode()
        lo=s.index(first)
        return s[lo:s.index(last,lo)]
    header="""import BlockATG.Reduction
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

set_option autoImplicit false
open scoped BigOperators
namespace BlockATG

"""
    carry=chunk("Carry","/-- If a prime power", "/-- The selected binomial residue")
    mid=chunk("Carry","/-- Exact prime powers")
    mid=mid.replace("a.choose k = t", "t ∣ a.choose k")
    mid=mid.replace("ht ▸ Nat.choose_ne_zero hka","ne_zero_of_dvd_ne_zero (Nat.choose_ne_zero hka) ht")
    mid=mid.replace("(ht ▸ hd)", "(hd.trans ht)")
    mass=chunk("Mass","/-- A set of selected residues")
    mass=mass.replace("b.choose l = t", "t ∣ b.choose l")
    mass=mass.replace("ht ▸ Nat.choose_ne_zero hlb","ne_zero_of_dvd_ne_zero (Nat.choose_ne_zero hlb) ht")
    match=chunk("Matching","/-- A step on the lower-weight side")
    sep=chunk("Separation","theorem large_residue_match","theorem rational_separation")
    common="""(hu : 1 ≤ k ∧ 2*k ≤ a ∧ t ∣ a.choose k)
    (hv : 1 ≤ l ∧ 2*l ≤ b ∧ t ∣ b.choose l)
    (hkl : k ≤ l) (hdisj : a+l ≤ b ∨ b+k ≤ a)"""
    forig="""(hu : (a,k) ∈ half t) (hv : (b,l) ∈ half t)
    (hkl : k < l) (hbig : 4 * l ^ 2 ≤ b)"""
    match=match.replace(forig,common)
    match=match.replace("    have hsep := separated_rows hu hv hkl hbig\n","")
    match=match.replace("      have := (hf hj).1\n      have he := Nat.mul_left_cancel hc (hf hj).2",
                        "      have := (hf hj).1\n      have := (hs j hj).1\n      have he := Nat.mul_left_cancel hc (hf hj).2")
    sep=sep.replace(forig.replace("4 * l ^ 2","4*l^2"),common)
    sep=sep.replace("(hkl : k < l)","(hkl : k ≤ l)").replace("hu hv hkl hbig","hu hv hkl hdisj")
    sep=sep.replace("a.choose k = t at hat","t ∣ a.choose k at hat")
    sep=sep.replace("b.choose l = t at hbt","t ∣ b.choose l at hbt")
    assert "(hu : (a,k)" not in sep+match and "hbig" not in sep+match
    return header+carry+mid+mass+match+sep+"end BlockATG\n"
