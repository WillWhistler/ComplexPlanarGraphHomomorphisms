module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPosFree
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPushDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeReadColumn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPinPoints
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutTrace
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The Gram of the push-forward of the comparison code to the centre (Lemma 15.17)

Lemma 15.17 (the first position map: a vector of the centre on the first host letter beside
the unit of the second), Lemma 15.17 (the end cut fixes the vacuum), Lemma 15.16 (the Gram of the realized units).

The first position map is the free input `e_Z ρ⁻¹ ((ι ⊗ ι) ⊗ η)` (`jzCutPosHom_free`). The inclusions of the vacua are
isometries and `η` has the Gram `|S| |T|`, so `pos pos† = |S| |T| e_Z` (`freeInput_gram`, `jzCutPos_gram`). Read on
the ranges of the two codes, the compressed reading `R` of the position map is a scaled isometry,
`Rᴴ R = |S| |T|` (`codeReadR_gram_of_cell`, `jzCutPos_codeReadR_gram`), and on the sub-code of the whole range the
push-forward `M = Rᴴ v` has `M Mᴴ = |S| |T|` (`cellJZCutPushD_gram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Structure.RangeFrobenius

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] (D : MonoidalDagger C)

/-- **The tensor product of two isometries is an isometry.** -/
theorem tensorHom_iso_of_iso {A A' B B' : C} (a : A ⟶ A') (b : B ⟶ B') (ha : a ≫ D.adjoint a = 𝟙 A)
    (hb : b ≫ D.adjoint b = 𝟙 B) : (a ⊗ₘ b) ≫ D.adjoint (a ⊗ₘ b) = 𝟙 (A ⊗ B) := by
  have ht : D.adjoint (a ⊗ₘ b) = D.adjoint a ⊗ₘ D.adjoint b := by
    rw [MonoidalCategory.tensorHom_def, D.adjoint_comp, D.adjoint_whiskerRight, D.adjoint_whiskerLeft]
    exact (MonoidalCategory.tensorHom_def' _ _).symm
  rw [ht, tensorHom_comp_tensorHom, ha, hb, id_tensorHom_id]

/-- **The Gram of a free input beside a state**: for a self-adjoint idempotent `e`, an isometry `X` and a state `η`
with the scalar Gram `z`, `p p† = z e` for `p = e ρ⁻¹ (X ⊗ η)`. -/
theorem freeInput_gram {H A B : C} (e : H ⟶ H) (X : H ⟶ A) (η : 𝟙_ C ⟶ B) {z : ℂ}
    (hX : X ≫ D.adjoint X = 𝟙 H) (hη : η ≫ D.adjoint η = z • 𝟙 _) (he : e ≫ D.adjoint e = e) :
    (e ≫ (ρ_ H).inv ≫ (X ⊗ₘ η)) ≫ D.adjoint (e ≫ (ρ_ H).inv ≫ (X ⊗ₘ η)) = z • e := by
  have hr : D.adjoint (ρ_ H).inv = (ρ_ H).hom := by
    rw [← D.adjoint_rightUnitor, D.adjoint_adjoint]
  have ht : D.adjoint (X ⊗ₘ η) = D.adjoint X ⊗ₘ D.adjoint η := by
    rw [MonoidalCategory.tensorHom_def, D.adjoint_comp, D.adjoint_whiskerRight, D.adjoint_whiskerLeft]
    exact (MonoidalCategory.tensorHom_def' _ _).symm
  have hm : (X ⊗ₘ η) ≫ (D.adjoint X ⊗ₘ D.adjoint η) = z • 𝟙 (H ⊗ 𝟙_ C) := by
    rw [tensorHom_comp_tensorHom, hX, hη, MonoidalCategory.tensorHom_def]
    simp only [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  have hm' : (X ⊗ₘ η) ≫ (D.adjoint X ⊗ₘ D.adjoint η) ≫ (ρ_ H).hom ≫ D.adjoint e =
      z • ((ρ_ H).hom ≫ D.adjoint e) := by
    rw [← Category.assoc, hm, Linear.smul_comp, Category.id_comp]
  rw [D.adjoint_comp, D.adjoint_comp, ht, hr]
  simp only [Category.assoc]
  rw [hm']
  simp only [Linear.comp_smul, Iso.inv_hom_id_assoc, he]

end SymPlGH.Evaluation.Odd.Structure.RangeFrobenius

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors

/-- **An embedded reading of a map with a scalar Gram is a scaled isometry**: from `E' R = r E`, `E'ᴴ E' = 1`,
`Eᴴ E = 1`, `E Eᴴ = P` and `rᴴ r = z P`, `Rᴴ R = z`. -/
theorem gram_of_embedded {X X' K K' : Type} [Fintype X] [Fintype X'] [Fintype K] [Fintype K'] [DecidableEq K]
    [DecidableEq K'] (R : Matrix K' K ℂ) (E' : Matrix X' K' ℂ) (E : Matrix X K ℂ) (r : Matrix X' X ℂ)
    (Pm : Matrix X X ℂ) {z : ℂ} (h1 : E' * R = r * E) (hE' : E'ᴴ * E' = 1) (hE : Eᴴ * E = 1) (hP : E * Eᴴ = Pm)
    (hr : rᴴ * r = z • Pm) : Rᴴ * R = z • 1 := by
  calc Rᴴ * R = Rᴴ * (E'ᴴ * E') * R := by rw [hE', Matrix.mul_one]
    _ = (E' * R)ᴴ * (E' * R) := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = Eᴴ * (rᴴ * r) * E := by rw [h1, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = z • ((Eᴴ * E) * (Eᴴ * E)) := by
        rw [hr, ← hP, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
    _ = z • 1 := by rw [hE, Matrix.mul_one]

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

set_option quotPrecheck false
open scoped Notation.ExtCY_2 Notation.LObjY Notation.EActY Notation.EDagY Notation.CRLY Notation.AWY Notation.VacY
  Notation.UGY Notation.etaY Notation.CoY Notation.ReadsY Notation.AlphY Notation.HostY Notation.TSY

/-- **The reading at the cell of a multiple of an actual map is the multiple of its reading.** -/
theorem rhat_smul_actual {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual) {c : ℂ}
    (hcg : (c • g).hom ∈ (EActY).actual) : rhat Y (c • g) = c • rhat Y g := by
  have hs := cellLastRead_smul Y hg hcg
  exact (congrArg (fun M => M.submatrix (keptIdxEquiv Y W) (keptIdxEquiv Y V)) hs).trans
    (congrFun (congrFun (Matrix.submatrix_smul _ _) _) _)

variable {Y} in
/-- **A map of words with a scalar Gram reads on the ranges of two codes as a scaled isometry**: for an actual map
`f` absorbing the projection of the target code with `f f† = z e`, the compressed reading has `Rᴴ R = z`. -/
theorem codeReadR_gram_of_cell {U U' : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} {e' : U' ⟶ U'} {mu' : U' ⊗ U' ⟶ U'}
    {u' : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U'} (K : CellWordCode Y U e mu u) (K' : CellWordCode Y U' e' mu' u')
    {f : U ⟶ U'} (hf : f.hom ∈ (EActY).actual) (hef : f ≫ e' = f) {z : ℂ} (hg : f ≫ (AWY).adjoint f = z • e) :
    HMul.hMul (α := Matrix K.codeR.H K'.codeR.H ℂ) (codeReadR Y K K' f)ᴴ (codeReadR Y K K' f) =
      z • (1 : Matrix K.codeR.H K.codeR.H ℂ) := by
  have hcz : (z • e).hom ∈ (EActY).actual := by
    rw [← hg]
    exact (EActY).comp_mem hf ((EActY).adjoint_mem hf)
  have h1 := embR_codeReadR K K' hf hef
  have hc := rhat_comp_actual Y hf ((EActY).adjoint_mem hf)
  have ha := rhat_adjoint_actual Y hf
  have hs := rhat_smul_actual Y K.he hcz
  have hr : (rhat Y f)ᴴ * rhat Y f = z • rhat Y e :=
    (congrArg (· * rhat Y f) ha.symm).trans (hc.symm.trans ((congrArg (rhat Y) hg).trans hs))
  exact gram_of_embedded (codeReadR Y K K' f) K'.embR K.embR (rhat Y f) (rhat Y e) h1 K'.embR_iso K.embR_iso
    K.embR_range hr


variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)

/-- **The position map on the cut range absorbs the projection of the comparison code.** -/
theorem jzCutPos_proj : Y.jzCutPos Dm n h ≫ (Y.jCutCode Dm n h).e = Y.jzCutPos Dm n h :=
  InducedCategory.hom_ext (Y.jzCutPosHom_absorb_right Dm n h)

/-- **The Gram of the position map on the cut range** (Section 15): `pos pos† = |S| |T| e_Z`. -/
theorem jzCutPos_gram {Dw : Y.jFineCut.strands.hostObj ⟶ Y.jFineCut.strands.hostObj}
    {Dc : Y.jFineCut.cHost ⟶ Y.jFineCut.cHost} (hr : ReadsY Dm Dw Dc) (hm : Y.jFineCut.vacuum.EndCutMaps Dw) :
    Y.jzCutPos Dm n h ≫ (AWY).adjoint (Y.jzCutPos Dm n h) = (TSY) • (zWordCode Y).eOf := by
  have hfree := Y.jzCutPosHom_free Dm n h hr hm
  have hX : ((VacY true).ι ⊗ₘ (VacY false).ι) ≫ (EDagY).adjoint ((VacY true).ι ⊗ₘ (VacY false).ι) =
      𝟙 _ := by
    kernel_exact RangeFrobenius.tensorHom_iso_of_iso (EDagY) (VacY true).ι (VacY false).ι (VacY true).iso
      (VacY false).iso
  have hη : etaY ≫ (EDagY).adjoint etaY = (TSY) • 𝟙 (𝟙_ _) := by
    kernel_exact RangeFrobenius.tensorState_gram (EDagY) (ExtCY).Q.unit (ExtCY).P.unit (UGY true) (UGY false)
  have heA : (zWordCode Y).eOf ≫ (AWY).adjoint (zWordCode Y).eOf = (zWordCode Y).eOf :=
    (congrArg ((zWordCode Y).eOf ≫ ·) (zWordCode Y).e_adj).trans (zWordCode Y).e_idem
  have he : (zWordCode Y).eOf.hom ≫ (EDagY).adjoint (zWordCode Y).eOf.hom = (zWordCode Y).eOf.hom := by
    kernel_exact congrArg (fun f => f.hom) heA
  have g : ((zWordCode Y).eOf.hom ≫ (ρ_ _).inv ≫ (((VacY true).ι ⊗ₘ (VacY false).ι) ⊗ₘ etaY)) ≫
      (EDagY).adjoint ((zWordCode Y).eOf.hom ≫ (ρ_ _).inv ≫ (((VacY true).ι ⊗ₘ (VacY false).ι) ⊗ₘ etaY)) =
      (TSY) • (zWordCode Y).eOf.hom :=
    RangeFrobenius.freeInput_gram (EDagY) _ _ _ hX hη he
  have g' : Y.jzCutPosHom Dm n h ≫ (EDagY).adjoint (Y.jzCutPosHom Dm n h) = (TSY) • (zWordCode Y).eOf.hom := by
    kernel_exact (congrArg (fun t => t ≫ (EDagY).adjoint t) hfree).trans g
  exact InducedCategory.hom_ext (kterm% g')

end RNatCell

end SymPlGH.Evaluation.Odd.Record
