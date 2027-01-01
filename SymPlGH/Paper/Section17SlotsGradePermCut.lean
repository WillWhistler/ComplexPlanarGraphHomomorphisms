module

public import SymPlGH.Paper.Section17SlotsGradePerm
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionGradeMul

/-!
# Lemma 17.21 (i) at the fermionic cut: the grade readers on the fibre over the pairs

At the cut, let grade factors `π_t` of the strand (`GradeFactorsA`, such as the scaled pins of the grade reader) grade
its product (`GradedMulR`) with a neutral index `t₀`. On the fibre over the pairs the grade reader of `t` between `l`
and `r` is the fibre of `π_t` read in the range of `A` (`cutGr`). Then:

* `cutGr_vecProd_zero`: a product of morphisms of the strand vanishing through the product of the strand vanishes on
  the products of vectors: `π_k (π_f u · π_g v) = 0`;
* `sum_cutGr`: the grade readers add up to the identity;
* `cutGr_vecProd_left`, `cutGr_vecProd_right`: **the products by a vector of grade `t₀` commute with every grade
  reader**; `cutGr_unitL_comm`, `cutGr_unitR_comm`: so do the units of matrix-unit vectors of grade `t₀`;
* `cutGr_vecProd_mem`: **the product of the parts of grades `γ` and `γ'` lies in the part of grade `γγ'`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open Module Matrix
open CategoryTheory MonoidalCategory Idempotents SymPlGH.ComplexDagger SymPlGH.CompactOpening
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural Word
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Symmetric SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette GradeFactorsA GradedMulR)
open PlanarCounting.Statement SymPlGH.GHStatement



attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool))
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

set_option hygiene false in
local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter Lf.period))

/-- **A morphism of the strand read in the range of `A` on the fibre over the pairs**, between two labels. -/
abbrev cutStrandLR (f : R.w αA ⟶ R.w αA) (l r : J₀) :
    Matrix ((cutFibreF pd R Mv).Idx (.letter (cutL .even)) l r) ((cutFibreF pd R Mv).Idx (.letter (cutL .even)) l r)
      ℂ :=
  (cutFermionFibre pd R Mv).liftPair (fun b c => (cutReadingB pd R).fibreMor Pl (strandConj pd R f) b c) l r

set_option hygiene false in
local notation "Φ" => cutStrandLR pd R Pl Mv

set_option hygiene false in
local notation "mF" => (cutFibreF pd R Mv).mulFam (mulF pd)

/-- **A product of morphisms of the strand that vanishes through the product vanishes on products of vectors**:
`π_k (π_f u · π_g v) = 0` on the fibre over the pairs. -/
theorem cutGr_vecProd_zero (f g k : R.w αA ⟶ R.w αA) (h0 : (f ⊗ₘ g) ≫ Palette.mulReadA _ _ R ≫ k = 0) {l c r : J₀}
    (u : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) l c → ℂ)
    (w : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) c r → ℂ) :
    Φ k l r *ᵥ (cutFibreF pd R Mv).vecProd mF (Φ f l c *ᵥ u) (Φ g c r *ᵥ w) = 0 := by
  set E := ((cutReadingB pd R).e _ _).hom ≫ (strandConj pd R f ⊗ₘ strandConj pd R g) ≫
    ((cutReadingB pd R).e _ _).inv with hE
  have hJ := cutFermionJ_natural_mor pd R Mv (Pl := Pl) (strandConj pd R f) (strandConj pd R g) l r c
    (u : (cutFermionFibre pd R Mv).fermionIdx (.letter (cutL .even)) l c → ℂ)
    (w : (cutFermionFibre pd R Mv).fermionIdx (.letter (cutL .even)) c r → ℂ)
  have hz : Φ k l r * (cutFibreF pd R Mv).map (mulF pd) l r *
      (cutFermionFibre pd R Mv).liftPair (fun b c => (cutReadingB pd R).fibreMor Pl E b c) l r = 0 := by
    have hfam : ∀ b c, (cutReadingB pd R).fibreMor Pl (strandConj pd R k) b c *
        (cutReadingB pd R).fibreMor Pl ((cutReadingB pd R).G (mulF pd)) b c *
          (cutReadingB pd R).fibreMor Pl E b c = 0 := by
      intro b c
      obtain ⟨Rf⟩ := nonempty_cutRecordField (P := P) (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt)
        (hr₀ := hr₀) (hrh₀ := hrh₀) (hW₀ := hW₀)
      rw [← GeneratedReading.fibreMor_comp, ← GeneratedReading.fibreMor_comp, G_mulF pd R _ Rf]
      have e : E ≫ (((cutReadingB pd R).e _ _).hom ≫ mulCut pd R) ≫ strandConj pd R k = 0 := by
        rw [hE]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [conj_tensor_mulCutAt_zero pd R _ cutL_even_eq f g k h0, Limits.comp_zero]
      rw [e]
      exact GeneratedReading.fibreMor_zero Pl (cutReadingB pd R) _ _ b c
    have e3 := ((cutFermionFibre pd R Mv).liftPair_mul
      (fun b c => (cutReadingB pd R).fibreMor Pl (strandConj pd R k) b c *
        (cutReadingB pd R).fibreMor Pl ((cutReadingB pd R).G (mulF pd)) b c)
      (fun b c => (cutReadingB pd R).fibreMor Pl E b c) l r).trans
      (congrArg (· * _) ((cutFermionFibre pd R Mv).liftPair_mul
        (fun b c => (cutReadingB pd R).fibreMor Pl (strandConj pd R k) b c)
        (fun b c => (cutReadingB pd R).fibreMor Pl ((cutReadingB pd R).G (mulF pd)) b c) l r))
    refine e3.symm.trans ?_
    unfold RegularFermionFibre.liftPair
    exact (congrArg Matrix.blockDiagonal' (funext fun s => hfam (l, false) (r, s))).trans
      Matrix.blockDiagonal'_zero
  have hL : (cutFibreF pd R Mv).vecProd mF (Φ f l c *ᵥ u) (Φ g c r *ᵥ w) =
      (cutFibreF pd R Mv).map (mulF pd) l r *ᵥ
        ((cutFermionFibre pd R Mv).liftPair (fun b c => (cutReadingB pd R).fibreMor Pl E b c) l r *ᵥ
          ((cutFibreF pd R Mv).J _ _ l r *ᵥ relTensorVec c u w)) := by
    unfold RegularFibre.vecProd
    exact congrArg _ (hJ).symm
  rw [hL, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hz, Matrix.zero_mulVec]

/-- Grade readers compose as the morphisms. -/
theorem cutStrandLR_mul (f g : R.w αA ⟶ R.w αA) (l r : J₀) : Φ f l r * Φ g l r = Φ (g ≫ f) l r := by
  refine ((cutFermionFibre pd R Mv).liftPair_mul _ _ l r).symm.trans ?_
  refine (cutFermionFibre pd R Mv).liftPair_congr _ _ (fun b c => ?_) l r
  rw [← strandConj_comp]
  exact (GeneratedReading.fibreMor_comp Pl (cutReadingB pd R) (strandConj pd R g) (strandConj pd R f) b c).symm

variable {D : ℕ} {gr : Fin D → (R.w αA ⟶ R.w αA)} (HG : GradeFactorsA _ _ R gr) {mulIdx : Fin D → Fin D → Fin D}
  (hgm : GradedMulR _ _ R gr mulIdx)

include HG in
/-- **The grade readers on the fibre over the pairs add up to the identity.** -/
theorem sum_cutGr (l r : J₀) : ∑ t, Φ (gr t) l r = 1 := by
  refine ((cutFermionFibre pd R Mv).liftPair_sum _
    (fun t b c => (cutReadingB pd R).fibreMor Pl (strandConj pd R (gr t)) b c) l r).symm.trans ?_
  refine ((cutFermionFibre pd R Mv).liftPair_congr _ _ (fun b c => ?_) l r).trans
    ((cutFermionFibre pd R Mv).liftPair_one l r)
  refine (GeneratedReading.fibreMor_sum Pl (cutReadingB pd R) _ _ b c).symm.trans ?_
  rw [strandConj_sum, HG.total, strandConj_id]
  exact GeneratedReading.fibreMor_id Pl (cutReadingB pd R) _ b c

include HG hgm in
/-- The product of the parts of two grades has no part outside the grade of the product. -/
theorem grade_mul_zero (a b t : Fin D) (h : t ≠ mulIdx a b) :
    (gr a ⊗ₘ gr b) ≫ Palette.mulReadA _ _ R ≫ gr t = 0 := by
  calc (gr a ⊗ₘ gr b) ≫ Palette.mulReadA _ _ R ≫ gr t =
        ((gr a ⊗ₘ gr b) ≫ Palette.mulReadA _ _ R ≫ gr (mulIdx a b)) ≫ gr t := by
          rw [hgm a b, Category.assoc]
    _ = 0 := by simp only [Category.assoc, HG.orth _ _ (Ne.symm h), Limits.comp_zero]

include HG in
/-- A vector is the sum of its parts. -/
theorem eq_sum_cutGr {l r : J₀} (v : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) l r → ℂ) :
    v = ∑ t, Φ (gr t) l r *ᵥ v := by
  rw [← Matrix.sum_mulVec, sum_cutGr pd R Pl Mv HG, Matrix.one_mulVec]

include HG hgm in
/-- **The product of a vector of grade `a` and one of grade `b` has its parts only in the grade `ab`.** -/
theorem cutGr_vecProd_of_ne (a b t : Fin D) (h : t ≠ mulIdx a b) {l c r : J₀}
    (u : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) l c → ℂ)
    (w : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) c r → ℂ)
    (hu : Φ (gr a) l c *ᵥ u = u) (hw : Φ (gr b) c r *ᵥ w = w) :
    Φ (gr t) l r *ᵥ (cutFibreF pd R Mv).vecProd mF u w = 0 := by
  rw [← hu, ← hw]
  exact cutGr_vecProd_zero pd R Pl Mv _ _ _ (grade_mul_zero R HG hgm a b t h) u w

include HG hgm in
/-- **The product of a vector of grade `a` and one of grade `b` lies in the grade `ab`.** -/
theorem cutGr_vecProd_mem (a b : Fin D) {l c r : J₀}
    (u : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) l c → ℂ)
    (w : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) c r → ℂ)
    (hu : Φ (gr a) l c *ᵥ u = u) (hw : Φ (gr b) c r *ᵥ w = w) :
    Φ (gr (mulIdx a b)) l r *ᵥ (cutFibreF pd R Mv).vecProd mF u w = (cutFibreF pd R Mv).vecProd mF u w := by
  conv_rhs => rw [eq_sum_cutGr pd R Pl Mv HG ((cutFibreF pd R Mv).vecProd mF u w)]
  rw [Finset.sum_eq_single (mulIdx a b)]
  · intro t _ ht
    exact cutGr_vecProd_of_ne pd R Pl Mv HG hgm a b t ht u w hu hw
  · simp

variable {t₀ : Fin D} (hl : ∀ h, mulIdx t₀ h = h) (hr : ∀ h, mulIdx h t₀ = h)

include HG hgm hl in
/-- **The product by a vector of grade `t₀` on the left commutes with every grade reader.** -/
theorem cutGr_vecProd_left (t : Fin D) {l r : J₀} (x : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) l l → ℂ)
    (hx : Φ (gr t₀) l l *ᵥ x = x) (v : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) l r → ℂ) :
    Φ (gr t) l r *ᵥ (cutFibreF pd R Mv).vecProd mF x v = (cutFibreF pd R Mv).vecProd mF x (Φ (gr t) l r *ᵥ v) := by
  have hidem : ∀ s : Fin D, Φ (gr s) l r *ᵥ (Φ (gr s) l r *ᵥ v) = Φ (gr s) l r *ᵥ v := fun s => by
    rw [Matrix.mulVec_mulVec, cutStrandLR_mul, HG.idem]
  have e1 : (cutFibreF pd R Mv).vecProd mF x v = ∑ s, (cutFibreF pd R Mv).vecProd mF x (Φ (gr s) l r *ᵥ v) := by
    conv_lhs => rw [eq_sum_cutGr pd R Pl Mv HG v]
    simp only [← vecProdBil_apply mF, map_sum]
  rw [e1, Matrix.mulVec_sum, Finset.sum_eq_single t]
  · conv_rhs => rw [eq_sum_cutGr pd R Pl Mv HG ((cutFibreF pd R Mv).vecProd mF x (Φ (gr t) l r *ᵥ v))]
    rw [Finset.sum_eq_single t]
    · intro s _ hs
      exact cutGr_vecProd_of_ne pd R Pl Mv HG hgm t₀ t s (by rw [hl]; exact hs) x _ hx (hidem t)
    · simp
  · intro s _ hs
    exact cutGr_vecProd_of_ne pd R Pl Mv HG hgm t₀ s t (by rw [hl]; exact Ne.symm hs) x _ hx (hidem s)
  · simp

include HG hgm hr in
/-- **The product by a vector of grade `t₀` on the right commutes with every grade reader.** -/
theorem cutGr_vecProd_right (t : Fin D) {l r : J₀} (x : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) r r → ℂ)
    (hx : Φ (gr t₀) r r *ᵥ x = x) (v : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) l r → ℂ) :
    Φ (gr t) l r *ᵥ (cutFibreF pd R Mv).vecProd mF v x = (cutFibreF pd R Mv).vecProd mF (Φ (gr t) l r *ᵥ v) x := by
  have hidem : ∀ s : Fin D, Φ (gr s) l r *ᵥ (Φ (gr s) l r *ᵥ v) = Φ (gr s) l r *ᵥ v := fun s => by
    rw [Matrix.mulVec_mulVec, cutStrandLR_mul, HG.idem]
  have e1 : (cutFibreF pd R Mv).vecProd mF v x = ∑ s, (cutFibreF pd R Mv).vecProd mF (Φ (gr s) l r *ᵥ v) x := by
    conv_lhs => rw [eq_sum_cutGr pd R Pl Mv HG v]
    simp only [← vecProdBil_apply mF, map_sum, LinearMap.sum_apply]
  rw [e1, Matrix.mulVec_sum, Finset.sum_eq_single t]
  · conv_rhs => rw [eq_sum_cutGr pd R Pl Mv HG ((cutFibreF pd R Mv).vecProd mF (Φ (gr t) l r *ᵥ v) x)]
    rw [Finset.sum_eq_single t]
    · intro s _ hs
      exact cutGr_vecProd_of_ne pd R Pl Mv HG hgm t t₀ s (by rw [hr]; exact hs) _ x (hidem t) hx
    · simp
  · intro s _ hs
    exact cutGr_vecProd_of_ne pd R Pl Mv HG hgm s t₀ t (by rw [hr]; exact Ne.symm hs) _ x (hidem s) hx
  · simp

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ}
  (hx0 : ∀ i p q a, Φ (gr t₀) a a *ᵥ x i p q a = x i p q a)

include HG hgm hl hx0 in
/-- **The grade readers commute with the left units of matrix-unit vectors of grade `t₀`.** -/
theorem cutGr_unitL_comm (t : Fin D) (i : Blk) (p q : Fin B) (l r : J₀) :
    Φ (gr t) l r * cutUnitLF pd R Mv x (cutL .even) i p q l r = cutUnitLF pd R Mv x (cutL .even) i p q l r * Φ (gr t) l r := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cutF_unitL_vecProd, cutF_unitL_vecProd]
  exact cutGr_vecProd_left pd R Pl Mv HG hgm hl t (x i p q l) (hx0 i p q l) v

include HG hgm hr hx0 in
/-- **The grade readers commute with the right units of matrix-unit vectors of grade `t₀`.** -/
theorem cutGr_unitR_comm (t : Fin D) (i : Blk) (p q : Fin B) (l r : J₀) :
    Φ (gr t) l r * cutUnitRF pd R Mv x (cutL .even) i p q l r = cutUnitRF pd R Mv x (cutL .even) i p q l r * Φ (gr t) l r := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cutF_unitR_vecProd, cutF_unitR_vecProd]
  exact cutGr_vecProd_right pd R Pl Mv HG hgm hr t (x i p q r) (hx0 i p q r) v

end SymPlGH.Paper.Section17
