module

public import SymPlGH.Decision.Even.CertCpnMore
public import SymPlGH.Decision.Branch.CycSound

/-!
# The residues of the listed field pairs and the grades of the cyclic datum

Lemma 45.1 and Theorem 42.1 (for a vertex of degree `2m>0`, one takes `j ≡ m mod h` in the indicated range;
then `2j` agrees with the degree modulo `h` and hence modulo `d_s`). A placement of marks at
a vertex of half-degree `m` is legal when the marks carry tags congruent to their palette grades modulo the order of
the palette and the tags sum to `2m` modulo the tag period. For the vertex coupon that serves the placement, the
certificate lists field pairs with residues modulo the grade modulus `g` of the cyclic datum. At the cyclic datum of a
certificate describing the outcome `P` of Theorem 11.1, the orders of both shores of the palette are `g`, `g` divides
the tag period, and every field of the datum is listed with its grade as residue (`datum_pairs_listed`). So the
residue of the product pair of a legal placement is `2m` modulo `g`, which is the congruence the coverage of the
vertex coupons uses (`coverB`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.TwoSorted PlanarCounting.Statement

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- **The fields of the cyclic datum are listed with their grades** (Theorem 11.1): at the cyclic datum of a
certificate `w` describing the outcome `P`, the orders of the palette are the grade modulus `g = d.2.1`, `g` divides
the tag period, and every field of either shore is a nonzero multiple of a listed pair whose residue is its
grade. -/
theorem datum_pairs_listed (c : SheetCode) {w : PrimCert} {P : PrimaryData F B} (h : CertMatches w P) {d : CycCode}
    (hd : cycOf c w = some d) :
    P.cycPal.leftOrder = d.2.1 ∧ P.cycPal.rightOrder = d.2.1 ∧ d.2.1 ∣ P.cyclic.tagPeriod ∧
    (∀ μ : Fin P.cycPres.leftFields.length, ∃ i < (shorePairs d false).length,
      P.cycPal.left_grade μ = ((shorePairs d false).getD i (0, [])).1) ∧
    (∀ μ : Fin P.cycPres.rightFields.length, ∃ i < (shorePairs d true).length,
      P.cycPal.right_grade μ = ((shorePairs d true).getD i (0, [])).1) := by
  obtain ⟨left, right, R, hden, -, h2⟩ := cycOf_sound c h
  obtain ⟨-, hlo, hro, ⟨eL, hL⟩, ⟨eR, hR⟩, -⟩ := hden d hd
  obtain ⟨o1, o2, hl2, hr2⟩ := h2
  have hg : d.2.1 = gradeMod w.couponExponent w.period w.t := by
    simp only [cycOf, Option.some.injEq] at hd; subst hd; rfl
  have hdiv : d.2.1 ∣ P.cyclic.tagPeriod := by
    rw [hg, gradeMod_eq h]
    show Nat.gcd P.D.gradeOrder (2 ^ P.t) ∣ 2 ^ (P.t + 1)
    exact (Nat.gcd_dvd_right _ _).trans (Nat.pow_dvd_pow 2 (Nat.le_succ _))
  refine ⟨o1.trans hlo, o2.trans hro, hdiv, fun μ => ?_, fun μ => ?_⟩
  · obtain ⟨j, -, -, -, hgr⟩ := hl2 μ
    refine ⟨j.val, by simp only [shorePairs, Bool.false_eq_true, ↓reduceIte]; rw [← eL]; exact j.isLt, ?_⟩
    have := (hL j).1
    simp only [shorePairs, Bool.false_eq_true, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by rw [← eL]; exact j.isLt)]
    exact hgr.trans (this.trans rfl)
  · obtain ⟨j, -, -, -, hgr⟩ := hr2 μ
    refine ⟨j.val, by simp only [shorePairs, ↓reduceIte]; rw [← eR]; exact j.isLt, ?_⟩
    have := (hR j).1
    simp only [shorePairs, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by rw [← eR]; exact j.isLt)]
    exact hgr.trans (this.trans rfl)

end SymPlGH.Decision.Even.Cert
