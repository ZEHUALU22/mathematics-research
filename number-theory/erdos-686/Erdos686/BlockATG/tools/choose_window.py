"""Give the prime window freedom to avoid an arbitrary collection of
dyadic scales. The original counting argument has slack at least X/2-1."""
def avoid(s):
    s=s.replace("theorem exists_good_index (v", "theorem exists_good_index (S : Finset ℕ) (v")
    s=s.replace("(hcount : (((2 * k", "(hS : (S.card:ℝ) ≤ X/8)\n    (hcount : (((2 * k")
    s=s.replace("(3000 * Real.log (2 * X) + 1) < X - 1", "(3000 * Real.log (2 * X) + 1) < X - 1 - X/8")
    s=s.replace("_ < X - 1 := by rw [hYdef]", "_ < X - 1 - X/8 := by rw [hYdef]")
    s=s.replace("∃ i ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, ∀ j", "∃ i ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, i ∉ S ∧ ∀ j")
    s=s.replace("have hB : (T.biUnion bad).card < I.card", "have hB : (T.biUnion bad ∪ S).card < I.card")
    s=s.replace("have h2 : ((T.biUnion bad).card : ℝ) < I.card", "have h2 : ((T.biUnion bad).card : ℝ) < X - 1 - X/8")
    s=s.replace("""        _ < X - 1 := hcount
        _ ≤ I.card := hIcard
    exact_mod_cast h2""","""        _ < X - 1 - X/8 := hcount
    have h3 : ((T.biUnion bad).card:ℝ) + S.card < I.card := by linarith
    exact lt_of_le_of_lt (Finset.card_union_le _ _) (by exact_mod_cast h3)""")
    s=s.replace("  refine ⟨i, hiI, fun j hj", """  rw [Finset.mem_union,not_or] at hiB
  refine ⟨i, hiI, hiB.2, fun j hj""")
    s=s.replace("hiB (Finset.mem_biUnion", "hiB.1 (Finset.mem_biUnion")
    s=s.replace("theorem exists_good_scale_aux (ε","theorem exists_good_scale_aux (S : Finset ℕ) (ε")
    s=s.replace("(L X : ℝ)\n    (hX : X =", "(L X : ℝ) (hS : (S.card:ℝ) ≤ X/8)\n    (hX : X =")
    s=s.replace("∃ P : ℝ, 1 < P ∧", "∃ P : ℝ, 1 < P ∧ (∃ i : ℕ, P = (2:ℝ)^i ∧ i ∉ S) ∧")
    s=s.replace("⟨i, hiI, hi⟩ := exists_good_index v hv X hXge _ _ hJ hcount",
                "⟨i, hiI, hiS, hi⟩ := exists_good_index S v hv X hXge _ _ hJ hS hcount")
    s=s.replace("omega), ?_, ?_, ?_⟩\n  · -- (i)", "omega), ⟨i,rfl,hiS⟩, ?_, ?_, ?_⟩\n  · -- (i)")
    s=s.replace("theorem exists_good_scale : ∀ ε", "theorem exists_good_scale (R : ℕ) : ∀ ε")
    s=s.replace("∃ N₀ : ℝ, ∀ m m' n n' : ℕ,", "∃ N₀ : ℝ, ∀ S : Finset ℕ, S.card ≤ R → ∀ m m' n n' : ℕ,")
    s=s.replace("eventually_atTop.1 hE\n  refine ⟨Real.exp L₀, fun m m' n n' hm'",
                "eventually_atTop.1 (hE.and (hX.eventually_ge_atTop (8*(R:ℝ))))\n  refine ⟨Real.exp L₀, fun S hS m m' n n' hm'")
    s=s.replace("⟨⟨hL1, hLlog⟩, hL2, hbig, hY8, hlogY⟩ := hL₀ _ hLL",
                "⟨⟨⟨hL1, hLlog⟩, hL2, hbig, hY8, hlogY⟩,hspan⟩ := hL₀ _ hLL")
    s=s.replace("  exact exists_good_scale_aux ε hε0 hε1 L X hXdef", """  have hsize : (S.card:ℝ) ≤ X/8 := by
    have hle : (S.card:ℝ) ≤ R := by exact_mod_cast hS
    change 8*(R:ℝ) ≤ X at hspan
    linarith
  exact exists_good_scale_aux S ε hε0 hε1 L X hsize hXdef""")
    for check in ('hiB.2','⟨i,rfl,hiS⟩','hspan','hsize hXdef','hJ hS hcount'):
        if check not in s:
            raise ValueError(check)
    return s
