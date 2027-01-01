module

public import SymPlGH.Evaluation.Ordinary.Record.PhysBlockHostZ
public import SymPlGH.Evaluation.Ordinary.Record.PhysAvgEvaluation
public import SymPlGH.Evaluation.Ordinary.Palette.StateChartAlgebraic
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreAlgEntries
public import SymPlGH.Evaluation.Ordinary.Record.Notation

/-!
# The value of the compiled expressions over the coupon maps at refined tags

See Lemma 17.27 and Theorem 17.23.

On words of compiled letters the coordinates of the record at refined tags are those of the palette with field lines
on states: the letters have the same dimensions in the two palettes, and the reindexing `zIdxS` of a word of compiled
letters is the identity in list coordinates (`zIdxS_wordEquiv`). The coupon matrices of the physical record tables over
any two record fields agree, both being the presented matrices of their roles. So at a coupon of correct parity the
coupon map at refined tags of the tables over one record field, in list coordinates, is the state map of the coupon of
the tables over another (`physMat_gRZ`), and the value of every compiled expression over the coupon maps at refined
tags is its value over the state maps (`physValue_gRZ`): the hypothesis `hstate` of the complex value identity of the
fibre tables (`physH4C_gRZ`). The maps of the state palette of matrices with algebraic entries have algebraic entries,
the charts being algebraic (`stateGenMat_mem_algNum`), so the coupon maps at refined tags have algebraic entries
(`gRZ_mem_algNum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette RoleParity ZChart zDim zIdxS codeFree codeFree_ofList)
open SymPlGH.OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

namespace Ribbon

section StateAlg

open SymPlGH.Evaluation.Ordinary.Palette (PaletteData lineExtAlph rL stateChartL stateChartL_mem_algNum)
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum star_mem_algNum)

variable {q₀ : ℕ} {K₀ : Type} [Field K₀] {ι₀ : K₀ →+* ℂ} {M₀ : Matrix (Fin q₀) (Fin q₀) K₀}
  {L₀ : SymPlGH.Assembly.OrdinaryLift fun x y => ι₀ (M₀ x y)} (P₀ : PaletteData L₀)
  {W₀ : Type} (words₀ : W₀ → List (LineLetter L₀.period))
  {n : ℕ} (σ : Fin n → PLetter L₀.period) (dW : Fin n → ℕ)
  (eL : ∀ x, Fin (dW x) ≃ Index (lineExtAlph P₀ words₀).dim (Palette.letterWordL P₀ (σ x)))

/-- **The map of the state palette of a matrix with algebraic entries has algebraic entries**: it is the compression
of the matrix by the charts of the state palette, which are algebraic. -/
theorem stateGenMat_mem_algNum (u v : List (Fin n)) (N : Matrix (WordIdx dW v) (WordIdx dW u) ℂ)
    (hN : ∀ i j, N i j ∈ algNum) (i j) : (stateGenMat P₀ words₀ σ dW eL u v N).1 i j ∈ algNum := by
  unfold stateGenMat
  split_ifs with h
  · show ((stateChartL P₀ words₀ (ofList σ v))ᴴ *
        N.submatrix (stateRealIdx P₀ words₀ σ dW eL v).symm (stateRealIdx P₀ words₀ σ dW eL u).symm *
        stateChartL P₀ words₀ (ofList σ u)) i j ∈ algNum
    have hC : ∀ (X : Word (PLetter L₀.period)), EntriesIn algNum.toSubfield (stateChartL P₀ words₀ X) :=
      fun X i j => stateChartL_mem_algNum P₀ words₀ X i j
    have hK : ∀ z ∈ algNum.toSubfield, star z ∈ algNum.toSubfield := fun z hz => star_mem_algNum hz
    exact ((EntriesIn.conjTranspose hK (hC _)).mul (fun i j => hN _ _)).mul (hC _) i j
  · exact zero_mem _

end StateAlg

section Value

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
  {extra' : Finset ℂ} (R' : PhysRecordField P (physCover T extra'))
  (Z : ZChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

open scoped Notation.SPal Notation.ZPal

/-- **The reindexing of a word of compiled letters is the identity in list coordinates.** -/
theorem zIdxS_wordEquiv : ∀ (w : List (Fin (physTables T R).letters))
    (j : WordIdx (physDim (ZPal) (someL (physLetterT T R))) w),
    zIdxS Z (ofList (someL (physLetterT T R)) w) (codeFree_ofList (physLetterT T R) w)
        (wordEquiv (ZPal) (someL (physLetterT T R)) w j) =
      wordEquiv (SPal) (someL (physLetterT T R)) w j
  | [], _ => rfl
  | x :: w, j => by
    change (j.1, zIdxS Z (ofList (someL (physLetterT T R)) w) (codeFree_ofList (physLetterT T R) w)
        (wordEquiv (ZPal) (someL (physLetterT T R)) w j.2)) = (j.1, wordEquiv (SPal) (someL (physLetterT T R)) w j.2)
    rw [zIdxS_wordEquiv w j.2]

/-- **The coupon matrices of the physical record tables over two record fields agree**, both being the presented
matrices of their roles. -/
theorem physMatC_eq (c : Fin (physTables T R).signature.coupons) : physMatC T R' c = physMatC T R c := by
  unfold physMatC
  rw [physTables_mat_map T R' c, physTables_mat_map T R c]
  rfl

/-- **The coupon maps at refined tags of the tables over two record fields agree.** -/
theorem gRZ_congr (c : Fin (physTables T R).signature.coupons) (h : RoleParity (physRoleOf T R c)) :
    gRZ T R' Z c h = gRZ T R Z c h := by
  unfold gRZ
  rw [physMatC_eq T R R' c]
  rfl

variable (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat (ZPal).dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hg : ∀ c h, gR c h ∈ (ZPal).homSpan _ _)

include R' in
/-- **At a coupon of correct parity the coupon map at refined tags is the state map of the coupon**, in list
coordinates, for coupon maps that are the coupon maps at refined tags of the tables over a record field (`hgR`). -/
theorem physMat_gRZ (hgR : ∀ c h, gR c h = gRZ T R' Z c h) (c : Fin (physTables T R).signature.coupons)
    (hc : RoleParity (physRoleOf T R c)) :
    physMat (ZPal) (someL (physLetterT T R))
        (couponGen (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) gR hg) c =
      physMat (SPal) (someL (physLetterT T R)) (physStateCouponGen T R) c := by
  have hgen : (couponGen (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) gR hg c).1 = gRZ T R Z c hc := by
    unfold couponGen
    rw [dite_eq_left hc]
    exact (hgR c hc).trans (gRZ_congr T R R' Z c hc)
  ext i j
  change (couponGen (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) gR hg c).1
      (wordEquiv (ZPal) (someL (physLetterT T R)) ((physTables T R).signature.output c) i)
      (wordEquiv (ZPal) (someL (physLetterT T R)) ((physTables T R).signature.input c) j) =
    (physStateCouponGen T R c).1 (wordEquiv (SPal) (someL (physLetterT T R)) ((physTables T R).signature.output c) i)
      (wordEquiv (SPal) (someL (physLetterT T R)) ((physTables T R).signature.input c) j)
  rw [hgen]
  change (stateGenMat (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (someL (physLetterT T R)) (physTables T R).dim (physLetterIdxT T R) ((physTables T R).signature.input c)
      ((physTables T R).signature.output c) (physMatC T R c)).1
      (zIdxS Z (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c))
        (codeFree_ofList (physLetterT T R) _)
        (wordEquiv (ZPal) (someL (physLetterT T R)) ((physTables T R).signature.output c) i))
      (zIdxS Z (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
        (codeFree_ofList (physLetterT T R) _)
        (wordEquiv (ZPal) (someL (physLetterT T R)) ((physTables T R).signature.input c) j)) =
    (stateGenMat (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (someL (physLetterT T R)) (physTables T R).dim (physLetterIdxT T R) ((physTables T R).signature.input c)
      ((physTables T R).signature.output c) (physMatC T R c)).1
      (wordEquiv (SPal) (someL (physLetterT T R)) ((physTables T R).signature.output c) i)
      (wordEquiv (SPal) (someL (physLetterT T R)) ((physTables T R).signature.input c) j)
  rw [zIdxS_wordEquiv T R Z, zIdxS_wordEquiv T R Z]

include R' in
/-- **The value of a compiled expression over the coupon maps at refined tags is its value over the state maps**
(Theorem 17.23; the hypothesis `hstate` of `h4C_of_state`), for coupon maps that are the coupon maps at refined tags
of the tables over a record field (`hgR`). -/
theorem physValue_gRZ (hgR : ∀ c h, gR c h = gRZ T R' Z c h) (G : NonemptyConnectedPublicGraphInput) :
    Expr.value (physDim (ZPal) (someL (physLetterT T R)))
        (physMat (ZPal) (someL (physLetterT T R))
          (couponGen (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) gR hg))
        (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) () () =
      Expr.value (physDim (SPal) (someL (physLetterT T R)))
        (physMat (SPal) (someL (physLetterT T R)) (physStateCouponGen T R))
        (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) () () := by
  have hok : CouponsIn (fun c => RoleParity (physRoleOf T R c))
      (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) :=
    couponsIn_compiledExpr (physRoles T R) (physRoleOf T R) (physRoles_roleOf_coupon T R) _
      (roleParity_compiledGroupsOf Lf.toPeriodicLift.period_pos (lift_period_even Lf) (physRoles T R).words physCollect
        (recordTreeCode_correct mapContourProgram G) legsOne_fst_all)
  exact congrFun (congrFun (value_congr_couponsIn (dim := physDim (SPal) (someL (physLetterT T R))) _
    (CouponsIn.mono (fun c hc => physMat_gRZ T R R' Z gR hg hgR c hc) _ hok)) ()) ()

open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum mem_algNum) in
/-- **The coupon matrices of the physical record tables read in `ℂ` have algebraic entries**: they are the presented
matrices of their roles. -/
theorem physMatC_mem_algNum (c : Fin (physTables T R).signature.coupons) (i j) : physMatC T R c i j ∈ algNum := by
  unfold physMatC
  rw [physTables_mat_map T R c]
  exact mem_algNum.mpr (physEntries_algebraic Lf hdiag scale frt hr₀ hrh₀ hW₀ _ (mem_presEntries P.field
    (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (Subtype.val : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → List (LineLetter Lf.period))
    (physSv Lf hdiag scale frt hr₀ hrh₀ hW₀) (physLv Lf hdiag scale frt hr₀ hrh₀ hW₀) (physU Lf) (physWt Lf)
    (physRoleOf T R c) i j))

open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum) in
/-- **The coupon maps at refined tags have algebraic entries** (Lemma 17.26): reindexings of the maps of the state
palette of the coupon matrices. -/
theorem gRZ_mem_algNum (c : Fin (physTables T R).signature.coupons) (h : RoleParity (physRoleOf T R c)) (i j) :
    gRZ T R Z c h i j ∈ algNum :=
  stateGenMat_mem_algNum (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (someL (physLetterT T R)) (physTables T R).dim (physLetterIdxT T R) _ _ (physMatC T R c)
    (physMatC_mem_algNum T R c) _ _

end Value

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
