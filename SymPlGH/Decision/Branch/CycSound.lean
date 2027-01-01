module

public import SymPlGH.Decision.Branch.CycDenoteRight

/-!
# The code's cyclic datum denotes the cyclic datum of Lemma 45.1

Lemma 45.1 and Theorem 11.1. In the sorted case the checks of Lemma 45.1 are run first. At success the
reduction of Theorem 11.1 gives one cyclic datum.

The certificate's datum `cycOf c w` is exponent data; `primaryCyclic` (`PrimaryData.cycPal`) is the
cyclic datum built from the outcome `P` of Lemma 45.1. When `CertMatches w P`, the code's fields, read
in the field of the datum, form a palette `R` over the datum's presentation with the code's fields
(`presentationWithFields`) which the code denotes exactly (`CycDenotes`), and the two palettes agree up
to nonzero multiples at equal grades in both directions (`RescaledFields`). The multiples are the
constants `(b_j/ρ_j)^p` of the two normalizations of the moments, multiplied along words.

* `CycDenotes cc R`: the sizes, the grade modulus, the grades and the complex values of the fields of
  `R` are those listed in `cc`, and its block times `√n` is the edge `ζ^{cExp}`.
* `cycOf_sound`: the comparison.
* `gradeMod_eq_two_pow`: at a certificate passing the dyadic test the grade modulus and both orders
  of the palette are `2 ^ t`, with `t ≥ 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Branch

open SymPlGH.TwoSorted PlanarCounting.Statement

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- An element of `F` in the field of the datum. -/
def embC (P : PrimaryData F B) (C : F.K) : P.cycPres.field.K := P.cyclic.embed C

/-- The embedding of a nonzero element into the cyclic presentation field is nonzero. -/
theorem embC_ne_zero (P : PrimaryData F B) {C : F.K} (hC : C ≠ 0) : embC P C ≠ 0 :=
  (map_ne_zero (P.cyclic.embed)).mpr hC

/-- The complex embedding of the embedded element is the complex embedding of the element. -/
theorem embC_read (P : PrimaryData F B) (C : F.K) :
    P.cycPres.field.complexEmbedding (embC P C) = F.complexEmbedding C := cyc_embed P C

/-- The tags of the left code pairs lie below the grade modulus. -/
theorem codeLeft_tag_lt {w : PrimCert} {p : ℕ × Pat} (hp : p ∈ codeLeft w) :
    p.1 < gradeMod w.couponExponent w.period w.t :=
  saturate_tag_lt (gradeMod_pos _ _ _) (fun v hv => by
    obtain ⟨j, -, rfl⟩ := mem_gensLeft hv; exact Nat.mod_lt _ (gradeMod_pos _ _ _)) hp

/-- **The fields of the left code pairs, read in the field of the datum**: each is a nonzero multiple
of a datum field of the same grade, and every datum field is a nonzero multiple of one of them. -/
theorem codeLeft_fields {w : PrimCert} {P : PrimaryData F B} (h : CertMatches w P) :
    ∃ y : Fin (codeLeft w).length → Fin P.n → P.cycPres.field.K,
      (∀ i x, P.cycPres.field.complexEmbedding (y i x) = patVal (zetaTwo w.t) ((codeLeft w).get i).2 x.val) ∧
      (∀ i, ∃ (μ : Fin P.cycPres.leftFields.length) (c : P.cycPres.field.K), c ≠ 0 ∧
        y i = c • P.cycPres.leftFields.get μ ∧ P.cycPal.left_grade μ = ((codeLeft w).get i).1) ∧
      (∀ μ : Fin P.cycPres.leftFields.length, ∃ (i : Fin (codeLeft w).length) (c : P.cycPres.field.K), c ≠ 0 ∧
        P.cycPres.leftFields.get μ = c • y i ∧ P.cycPal.left_grade μ = ((codeLeft w).get i).1) := by
  have hL : ∀ i : Fin (codeLeft w).length, ∃ y : Fin P.n → P.cycPres.field.K,
      (∀ x, P.cycPres.field.complexEmbedding (y x) = patVal (zetaTwo w.t) ((codeLeft w).get i).2 x.val) ∧
      ∃ (μ : Fin P.cycPres.leftFields.length) (c : P.cycPres.field.K), c ≠ 0 ∧
        y = c • P.cycPres.leftFields.get μ ∧ P.cycPal.left_grade μ = ((codeLeft w).get i).1 := by
    intro i
    obtain ⟨C, hC, μ, hv, hg⟩ := codeLeft_spec h (List.get_mem _ i)
    have hCe : F.complexEmbedding C ≠ 0 := (map_ne_zero _).mpr hC
    have hEC : embC P C ≠ 0 := embC_ne_zero P hC
    refine ⟨(embC P C)⁻¹ • P.cycPres.leftFields.get μ, fun x => ?_, μ, _, inv_ne_zero hEC, rfl, hg⟩
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    rw [hv x, embC_read, ← h.2.2.2.1]
    field_simp
  choose y hy hyμ using hL
  refine ⟨y, hy, hyμ, fun μ => ?_⟩
  obtain ⟨p, hp, C, hC, hv, hg⟩ := datumLeft_spec h μ
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
  refine ⟨i, embC P C, embC_ne_zero P hC, funext fun x => ?_, hg⟩
  apply P.cycPres.field.complexEmbedding.injective
  rw [hv x, Pi.smul_apply, smul_eq_mul, map_mul, hy i x, embC_read, h.2.2.2.1]

/-- The tags of the right code pairs lie below the grade modulus. -/
theorem codeRight_tag_lt {w : PrimCert} {p : ℕ × Pat} (hp : p ∈ codeRight w) :
    p.1 < gradeMod w.couponExponent w.period w.t :=
  saturate_tag_lt (gradeMod_pos _ _ _) (fun v hv => by
    obtain ⟨j, -, rfl⟩ := mem_gensRight hv; exact Nat.mod_lt _ (gradeMod_pos _ _ _)) hp

/-- **The fields of the right code pairs, read in the field of the datum**: each is a nonzero multiple
of a datum field of the same grade, and every datum field is a nonzero multiple of one of them. -/
theorem codeRight_fields {w : PrimCert} {P : PrimaryData F B} (h : CertMatches w P) :
    ∃ y : Fin (codeRight w).length → Fin P.n → P.cycPres.field.K,
      (∀ i x, P.cycPres.field.complexEmbedding (y i x) = patVal (zetaTwo w.t) ((codeRight w).get i).2 x.val) ∧
      (∀ i, ∃ (μ : Fin P.cycPres.rightFields.length) (c : P.cycPres.field.K), c ≠ 0 ∧
        y i = c • P.cycPres.rightFields.get μ ∧ P.cycPal.right_grade μ = ((codeRight w).get i).1) ∧
      (∀ μ : Fin P.cycPres.rightFields.length, ∃ (i : Fin (codeRight w).length) (c : P.cycPres.field.K), c ≠ 0 ∧
        P.cycPres.rightFields.get μ = c • y i ∧ P.cycPal.right_grade μ = ((codeRight w).get i).1) := by
  have hL : ∀ i : Fin (codeRight w).length, ∃ y : Fin P.n → P.cycPres.field.K,
      (∀ x, P.cycPres.field.complexEmbedding (y x) = patVal (zetaTwo w.t) ((codeRight w).get i).2 x.val) ∧
      ∃ (μ : Fin P.cycPres.rightFields.length) (c : P.cycPres.field.K), c ≠ 0 ∧
        y = c • P.cycPres.rightFields.get μ ∧ P.cycPal.right_grade μ = ((codeRight w).get i).1 := by
    intro i
    obtain ⟨C, hC, μ, hv, hg⟩ := codeRight_spec h (List.get_mem _ i)
    have hCe : F.complexEmbedding C ≠ 0 := (map_ne_zero _).mpr hC
    have hEC : embC P C ≠ 0 := embC_ne_zero P hC
    refine ⟨(embC P C)⁻¹ • P.cycPres.rightFields.get μ, fun x => ?_, μ, _, inv_ne_zero hEC, rfl, hg⟩
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    rw [hv x, embC_read, ← h.2.2.2.1]
    field_simp
  choose y hy hyμ using hL
  refine ⟨y, hy, hyμ, fun μ => ?_⟩
  obtain ⟨p, hp, C, hC, hv, hg⟩ := datumRight_spec h μ
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
  refine ⟨i, embC P C, embC_ne_zero P hC, funext fun x => ?_, hg⟩
  apply P.cycPres.field.complexEmbedding.injective
  rw [hv x, Pi.smul_apply, smul_eq_mul, map_mul, hy i x, embC_read, h.2.2.2.1]

/-- **The code's cyclic datum `cc = (t, g, n, cExp, rows, columns, unit)` denotes the palette `R`**:
`n` labels, grades modulo `g`, one field per listed pair with the pair's tag as grade and the pair's
pattern as complex values (`ζ = exp(2πi/2^t)`), and the block, times `√n`, is the edge `ζ^{cExp}`. -/
def CycDenotes {n : ℕ} (cc : CycCode) {Q : Presentation n n} (R : ResiduePalette Q) : Prop :=
  cc.2.2.1 = n ∧ R.leftOrder = cc.2.1 ∧ R.rightOrder = cc.2.1 ∧
  (∃ e : Q.leftFields.length = cc.2.2.2.2.1.length, ∀ i : Fin Q.leftFields.length,
    R.left_grade i = (cc.2.2.2.2.1.get (Fin.cast e i)).1 ∧ ∀ x : Fin n,
      Q.field.complexEmbedding (Q.leftFields.get i x) =
        patVal (zetaTwo cc.1) (cc.2.2.2.2.1.get (Fin.cast e i)).2 x.val) ∧
  (∃ e : Q.rightFields.length = cc.2.2.2.2.2.1.length, ∀ i : Fin Q.rightFields.length,
    R.right_grade i = (cc.2.2.2.2.2.1.get (Fin.cast e i)).1 ∧ ∀ x : Fin n,
      Q.field.complexEmbedding (Q.rightFields.get i x) =
        patVal (zetaTwo cc.1) (cc.2.2.2.2.2.1.get (Fin.cast e i)).2 x.val) ∧
  ∀ x y : Fin n, Q.field.complexEmbedding (Q.block x y) * (Real.sqrt (n : ℝ) : ℂ) =
    zetaTwo cc.1 ^ ((cc.2.2.2.1.getD x.val []).getD y.val 0)

/-- The block of the datum, times `√n`, is the two-power table `C`. -/
theorem cycPres_block {w : PrimCert} {P : PrimaryData F B} (h : CertMatches w P) (x y : Fin P.n) :
    P.cycPres.field.complexEmbedding (P.cycPres.block x y) * (Real.sqrt (P.n : ℝ) : ℂ) =
      zetaTwo w.t ^ ((w.cExp.getD x.val []).getD y.val 0) := by
  have npos : 0 < P.n := Nat.zero_lt_of_lt (P.row ⟨0, P.positive⟩).2.isLt
  have hs : (Real.sqrt (P.n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr npos)).ne'
  have hC : P.frame.presentation.block x y = P.C x y :=
    Primary.primaryFrame_block P.D P.A P.C P.row P.column P.positive P.oddPeriod P.oddPeriodOdd P.t P.tensor
      P.outerRoots P.innerRoots P.hadC P.oddRows P.oddColumns P.parentPeriod P.roots P.laws x y
  have e : P.cycPres.field.complexEmbedding (P.cycPres.block x y) =
      P.cyclic.field.complexEmbedding (P.cyclic.root⁻¹ * P.cyclic.embed (P.C x y)) := by
    rw [← hC]; rfl
  have ee : P.cyclic.field.complexEmbedding (P.cyclic.embed (P.C x y)) = F.complexEmbedding (P.C x y) :=
    cyc_embed P _
  rw [e, map_mul, map_inv₀, P.cyclic.readRoot, ee, h.2.2.2.2.2.2.2.2.2.2.2.1 x y, h.2.2.2.1]
  field_simp

/-- **The code's cyclic datum denotes the cyclic datum of Lemma 45.1**. If the certificate `w`
describes the outcome `P`, the code's fields, read in the field of the
datum, form a palette `R` over the datum's presentation with new field lists which the code's datum
denotes, and every field of either palette is a nonzero multiple of a field of the other at the same
grade. -/
theorem cycOf_sound (c : SymPlGH.Decision.Run.SheetCode) {w : PrimCert} {P : PrimaryData F B}
    (h : CertMatches w P) :
    ∃ (left right : List (Fin P.n → P.cycPres.field.K))
      (R : ResiduePalette (Primary.presentationWithFields P.cycPres left right)),
      (∀ cc, cycOf c w = some cc → CycDenotes cc R) ∧ Primary.RescaledFields P.cycPal R ∧
      Primary.RescaledFields R (P.cycPal : ResiduePalette (Primary.presentationWithFields
        (Primary.presentationWithFields P.cycPres left right) P.cycPres.leftFields P.cycPres.rightFields)) := by
  obtain ⟨yL, hyL, hLμ, hμL⟩ := codeLeft_fields h
  obtain ⟨yR, hyR, hRμ, hμR⟩ := codeRight_fields h
  have hg : gradeMod w.couponExponent w.period w.t = P.cycPal.leftOrder := (gradeMod_eq h).trans (cycLeft_order P).symm
  have hg' : gradeMod w.couponExponent w.period w.t = P.cycPal.rightOrder := (gradeMod_eq h).trans (cycRight_order P).symm
  let R : ResiduePalette (Primary.presentationWithFields P.cycPres (List.ofFn yL) (List.ofFn yR)) :=
    { leftOrder := P.cycPal.leftOrder
      rightOrder := P.cycPal.rightOrder
      leftPositive := P.cycPal.leftPositive
      rightPositive := P.cycPal.rightPositive
      left_grade := fun j => ((codeLeft w).get (Fin.cast List.length_ofFn j)).1
      right_grade := fun j => ((codeRight w).get (Fin.cast List.length_ofFn j)).1
      leftGrade_lt := fun j => hg ▸ codeLeft_tag_lt (List.get_mem _ _)
      rightGrade_lt := fun j => hg' ▸ codeRight_tag_lt (List.get_mem _ _) }
  refine ⟨List.ofFn yL, List.ofFn yR, R, ?_, ⟨rfl, rfl, ?_, ?_⟩, ⟨rfl, rfl, ?_, ?_⟩⟩
  · intro cc hcc
    cases hcc
    refine ⟨h.2.2.1.symm, hg.symm, hg'.symm, ⟨List.length_ofFn, fun i => ⟨rfl, fun x => ?_⟩⟩,
      ⟨List.length_ofFn, fun i => ⟨rfl, fun x => ?_⟩⟩, fun x y => cycPres_block h x y⟩
    · change P.cycPres.field.complexEmbedding ((List.ofFn yL).get i x) = _
      rw [List.get_ofFn]
      exact hyL _ x
    · change P.cycPres.field.complexEmbedding ((List.ofFn yR).get i x) = _
      rw [List.get_ofFn]
      exact hyR _ x
  · intro j
    obtain ⟨μ, c, hc, hy, hgr⟩ := hLμ (Fin.cast List.length_ofFn j)
    exact ⟨μ, c, hc, by rw [List.get_ofFn]; exact hy, hgr.symm⟩
  · intro j
    obtain ⟨μ, c, hc, hy, hgr⟩ := hRμ (Fin.cast List.length_ofFn j)
    exact ⟨μ, c, hc, by rw [List.get_ofFn]; exact hy, hgr.symm⟩
  · intro μ
    obtain ⟨i, c, hc, hy, hgr⟩ := hμL μ
    refine ⟨Fin.cast List.length_ofFn.symm i, c, hc, ?_, hgr⟩
    rw [List.get_ofFn]
    exact hy
  · intro μ
    obtain ⟨i, c, hc, hy, hgr⟩ := hμR μ
    refine ⟨Fin.cast List.length_ofFn.symm i, c, hc, ?_, hgr⟩
    rw [List.get_ofFn]
    exact hy

/-- **The grade modulus and the orders of the palette are `2 ^ t`** (Lemma 45.1: both
moduli equal `h₂`, and the index `h₂` is always even). If the certificate `w` describes the outcome
`P` and passes the dyadic test (`primaryCert_twoPow`), the index `t` of `P` is positive and the grade
modulus of the code and both orders of the palette of the cyclic datum are `2 ^ t`. -/
theorem gradeMod_eq_two_pow {w : PrimCert} {P : PrimaryData F B} (h : CertMatches w P)
    (hw : 1 ≤ w.t ∧ 2 ^ w.t ∣ w.couponExponent ∧ 2 ^ w.t ∣ w.period) :
    1 ≤ P.t ∧ gradeMod w.couponExponent w.period w.t = 2 ^ P.t ∧ P.cycPal.leftOrder = 2 ^ P.t ∧
      P.cycPal.rightOrder = 2 ^ P.t := by
  have ht : P.t = w.t := h.2.2.2.1
  have hg : gradeMod w.couponExponent w.period w.t = 2 ^ w.t :=
    Nat.gcd_eq_right (Nat.dvd_gcd hw.2.1 hw.2.2)
  rw [ht]
  refine ⟨hw.1, hg, ?_, ?_⟩
  · rw [cycLeft_order P, ← gradeMod_eq h, hg]
  · rw [cycRight_order P, ← gradeMod_eq h, hg]

end SymPlGH.Decision.Branch
