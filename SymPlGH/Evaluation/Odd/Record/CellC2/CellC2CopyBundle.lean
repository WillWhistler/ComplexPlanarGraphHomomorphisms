module

public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2MirrorUnitAll
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassageE
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyOff
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutCellUse
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyBlockAlgebra
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedBundleLaws
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellC2.Notation

/-!
# (C2) at the single-lift cable from the copy laws at the bundle copies (Lemmas 15.16 and 15.17)

Lemma 15.16 (one old pair for every factor that is a bundle), Lemmas 13.19 and 15.17.

With the points of the codes of rank `0` (the bundle codes) numbered first, every copy `c` is `(c_B, c_D)`, a copy
`i_c = (m_(c_D) ⊗ 1)ᴴ i^B_(c_B)` of the bundle copy `i^B_(c_B) = (bundleMerge c_B ⊗ 1)ᴴ i_R` (`copy_eq_bundle`). The
copy passage, the naturality of the compressed range and the left linearity hold at the bundle copies; the presented
passage on the range of the lift (from the cut of the lists of codes) and the unit column hold copy by copy. The block
algebra (`block_fix`, `block_mirror`) passes the facts at the bundle copies to the copies:

* `cellC2Copy_of_bundle`: **(C2) at every copy `(c_B, c_D)` from the laws at the bundle copy `c_B`**;
* `cellC2SL_of_bundle`: **(C2) at the single-lift cable** (`cellC2SL_of_copies`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 1024

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Kronecker

/-- **The merge at `(c_B, c_D)` is the bundle merge at `c_B` after the merge of the other pairs at `c_D`.** -/
theorem mergeCoord_sortedJoin_eq (F : CodeFamily Bool) (O : OuterOpening F) {J : Type} [Fintype J] [DecidableEq J]
    (P : J → Prop) [DecidablePred P] (cB : {a // P a} → PositionPair F O) (cD : {a // ¬ P a} → PositionPair F O) :
    mergeCoord F O J (sortedEnum P) (sortedJoin F O P cB cD) =
      bundleMerge F O P cB * mergeCoord F O {a // ¬ P a} (Fintype.equivFin _) cD := by
  have h := mergeCoord_sortedJoin F O P cB cD
  ext r b
  have e := congrFun (congrFun h (sortedColEquiv P (F.X false × F.X true) O.k r)) b
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, id] at e
  rw [e]
  simp only [bundleMerge, Matrix.mul_apply, Matrix.submatrix_apply, id]

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

namespace RNatCell


without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.PcY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.FExtY

without_info_trees
open scoped Notation.FSidesY

without_info_trees
open scoped Notation.FVacY

without_info_trees
open scoped Notation.FObjY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.EActY_2_cellC2

without_info_trees
open scoped Notation.AlphY

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)



section Frame

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record


without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.ONEX

without_info_trees
open scoped Notation.EActZ

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "WNY" => Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "XLY" => Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "IRY" => FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t))
  eI R'

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "BCY" => besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort
  Y.O.res.ι) (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "PRY" => FrameChain.presentedPass S.outer N.G N.mixed Cd Y.O (PcY) (fun t => (CBaseY) (Sw t)) eI
  (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Q

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "BMY" cB:max => (bundleMerge S.outer Y.O Cd.RankZero cB ⊗ₖ (1 : Matrix (Fine.wordTy (YB)
  (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) (Fine.wordTy (YB)
  (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "MDY" cD:max => (mergeCoord S.outer Y.O {a // ¬ Cd.RankZero a} (Fintype.equivFin _) cD ⊗ₖ
  (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
  (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "MCY" c:max => (mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
  (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
  (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "RLY" c:max => (Fine.rtensor (copyBase Y (copyCellWord Y Sw (newPairs Y N c)))
  (copyTransport Y (𝟙 (copyLiftLetter Y x)))).submatrix
  (copyPairRows Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x)
    (cellCopyEquiv Y N Sw c))
  (copyPairRows Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x)
    (cellCopyEquiv Y N Sw c))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "KMY" c:max => (copyTransport Y (copyStrandPassFAdj Y x (copyCellWord Y Sw (newPairs Y N c)))).submatrix
  (copyRowsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x) (cellCopyEquiv Y N Sw c))
  (copyColsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x) (cellCopyEquiv Y N Sw c))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "LAY" a:max => (frobeniusLeftAction (S.outer.compMulOf Y.O.sort Y.O.res.ι) a ⊗ₖ (1 : Matrix
  ({a // ¬ Cd.RankZero a} → S.outer.X false × S.outer.X true) ({a // ¬ Cd.RankZero a} →
  S.outer.X false × S.outer.X true) ℂ)) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed
  Cd (fun t => (CBaseY) (Sw t)))) (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd
  (fun t => (CBaseY) (Sw t)))) ℂ)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "XLA" => Fine.wordTy (YB) ((CBaseY) A)
without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "ONEA" => (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A)) ℂ)
without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "BCA" => besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort
  Y.O.res.ι) (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "PRA" => FrameChain.presentedPass S.outer N.G N.mixed Cd Y.O (PcY) (fun t => (CBaseY) (Sw t)) eI
  (Fine.wordCar (PcY) ((CBaseY) A)) Q
without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "RLA" c:max => (Fine.rtensor (copyBase Y (copyCellWord Y Sw (newPairs Y N c)))
  (copyTransport Y e')).submatrix
  (copyPairRows Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ (cellCopyEquiv Y N Sw c))
  (copyPairRows Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ (cellCopyEquiv Y N Sw c))
without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "KMA" c:max => (copyTransport Y (κ (copyCellWord Y Sw (newPairs Y N c)))).submatrix
  (copyRowsAt Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ (cellCopyEquiv Y N Sw c))
  (copyColsAt Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ (cellCopyEquiv Y N Sw c))
without_info_trees
variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

/-- The adjoint passage of the strand of the vacuum lift, then the passage, is `1_U ⊗ 1`. -/
theorem vac_copyAdj_pass (x : Bool) (U : CopyWords Y) :
    copyStrandPassFAdj Y x U ≫ copyStrandPassF Y x U =
      @CategoryStruct.id (CopyWords Y) _ U ⊗ₘ 𝟙 (copyLiftLetter Y x) := by
  kernel_exact (copyStrandPassF_unitary Y x U).trans (MonoidalCategory.id_tensorHom_id U (copyLiftLetter Y x)).symm

/-- **The copy at a full copy is the copy of the bundle copy along the merge of the other pairs**: for
`c = (c_B, c_D)`, `i_c = (m_(c_D) ⊗ 1)ᴴ i^B_(c_B)` with `i^B = (bundleMerge c_B ⊗ 1)ᴴ i_R`. -/
theorem copy_eq_bundle (cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O)
    (cD : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O) :
    (MCY (sortedJoin S.outer Y.O Cd.RankZero cB cD))ᴴ * IRY = (MDY cD)ᴴ * ((BMY cB)ᴴ * IRY) := by
  have e : MCY (sortedJoin S.outer Y.O Cd.RankZero cB cD) = BMY cB * MDY cD := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
    exact congrArg (· ⊗ₖ (1 : Matrix WNY WNY ℂ)) (mergeCoord_sortedJoin_eq S.outer Y.O Cd.RankZero cB cD)
  rw [e, conjTranspose_mul, Matrix.mul_assoc]

set_option maxHeartbeats 2000000

/-- **(C2) at a full copy of a strand from the copy laws at its bundle copy** (Lemmas 15.16 and 15.17): at
`c = (c_B, c_D)`, the copy passage, the naturality of the compressed range and the left linearity at the bundle copy
`i^B_(c_B)` (the facts quadratic in the copy), the presented passage on the range of the lift at every copy
`(c_B, c_D')` (linear in the copy, `hS`) and the naturality of the realized identity of the lift give (C2) at `c`. -/
theorem strandC2Copy_of_bundle {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A)
    (ha : e.hom ∈ (EActZ).actual) (he : e ≫ e = e) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z)
    (κ : ∀ U, U ⊗ Z ⟶ Z ⊗ U) (e' : Z ⟶ Z) (he' : e' ≫ e' = e')
    (hX : (copyTransport Y e').submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm) = (CTY) e)
    (habs : ∀ U, (e' ▷ U) ≫ p U = p U) (hadj : ∀ U, copyTransport Y (κ U) = (copyTransport Y (p U))ᴴ)
    (hκp : ∀ U, κ U ≫ p U = @CategoryStruct.id (CopyWords Y) _ U ⊗ₘ e')
    (hZ : S.outer.compPass (Fine.wordCar (PcY) (copyBase Y Z)) Y.O.sort Y.O.res.ι =
      (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι).submatrix
        (eZ.prodCongr (Equiv.refl _)) ((Equiv.refl _).prodCongr eZ))
    (hm : FrameChain.RelMixOpened S.outer N.G N.mixed (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ)
    (hP : MatrixPassNatural (strandPass Y N R' X E A) PRA IRY)
    (cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O)
    (hCA : MatrixPassNatural (strandPass Y N R' X E A)
      (((1 : Matrix XLA XLA ℂ) ⊗ₖ (BMY cB)ᴴ) * PRA * ((BMY cB) ⊗ₖ (1 : Matrix XLA XLA ℂ))) ((BMY cB)ᴴ * IRY))
    (hCB : MatrixPassNatural (strandPass Y N R' X E A) (strandPass Y N R' X E A)
      ((IRY)ᴴ * (bundleMergeRange S.outer Y.O Cd.RankZero cB ⊗ₖ (1 : Matrix WNY WNY ℂ)) * IRY))
    (hLL : ∀ v : Matrix (Fin k') Unit ℂ, ∃ σ : Matrix ((Fin Y.O.k × ({a // ¬ Cd.RankZero a} →
        S.outer.X false × S.outer.X true)) × WNY) ((Fin Y.O.k × ({a // ¬ Cd.RankZero a} →
        S.outer.X false × S.outer.X true)) × WNY) ℂ,
      (BMY cB)ᴴ * IRY * Fine.frobRight (Cd.compMul R'.ι) v = σ * ((BMY cB)ᴴ * IRY) ∧
      ∀ a, LAY a * σ = σ * LAY a)
    (hS : ∀ cD : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O,
      ((1 : Matrix XLA XLA ℂ) ⊗ₖ (MCY (sortedJoin S.outer Y.O Cd.RankZero cB cD))ᴴ) * PRA *
          ((IRY ⊗ₖ (1 : Matrix XLA XLA ℂ)) * strandProj Y N R' e) =
        BCA * KMA (sortedJoin S.outer Y.O Cd.RankZero cB cD) *
          ((((MCY (sortedJoin S.outer Y.O Cd.RankZero cB cD))ᴴ * IRY) ⊗ₖ (1 : Matrix XLA XLA ℂ)) *
            strandProj Y N R' e))
    (hNat : CellNatural Y N R' X E e)
    (cD : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O) :
    StrandC2Copy Y N R' X E Sw eI emb A e Z eZ p (sortedJoin S.outer Y.O Cd.RankZero cB cD) := by
  have hic : ∀ cD', (MCY (sortedJoin S.outer Y.O Cd.RankZero cB cD'))ᴴ * IRY = (MDY cD')ᴴ * ((BMY cB)ᴴ * IRY) :=
    fun cD' => copy_eq_bundle Y N R' Sw eI emb cB cD'
  have hMM : ∀ c₁ c₂ : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O,
      (MDY c₁)ᴴ * MDY c₂ = if c₁ = c₂ then 1 else 0 := by
    intro c₁ c₂
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, mergeCoord_adjoint_mul, Matrix.one_mul]
    by_cases h : c₁ = c₂
    · simp only [h, ite_true, Matrix.one_kronecker_one]
    · simp only [h, ite_false, Matrix.zero_kronecker]
  have hMsum : ∑ c₁ : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O, MDY c₁ * (MDY c₁)ᴴ = 1 := by
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
    rw [mergeSum_kron_one, mergeCoord_sum, Matrix.one_kronecker_one]
  have hAB : ((1 : Matrix XLA XLA ℂ) ⊗ₖ (BMY cB)ᴴ) * PRA * ((BMY cB) ⊗ₖ (1 : Matrix XLA XLA ℂ)) *
      (((BMY cB)ᴴ * IRY) ⊗ₖ (1 : Matrix XLA XLA ℂ)) =
      ((1 : Matrix XLA XLA ℂ) ⊗ₖ ((BMY cB)ᴴ * IRY)) * strandPass Y N R' X E A := hCA
  have hPr : PRA * (IRY ⊗ₖ (1 : Matrix XLA XLA ℂ)) = ((1 : Matrix XLA XLA ℂ) ⊗ₖ IRY) * strandPass Y N R' X E A :=
    hP
  have hu := FrobCodeFamily.Coords.FrameResolution.carrierPass_unitary R' (strandRecordCar Y N R' X E A)
  have hAc : ∀ cD', ((1 : Matrix XLA XLA ℂ) ⊗ₖ (MDY cD')ᴴ) * (((1 : Matrix XLA XLA ℂ) ⊗ₖ (BMY cB)ᴴ) * PRA *
      ((BMY cB) ⊗ₖ (1 : Matrix XLA XLA ℂ))) * (((BMY cB)ᴴ * IRY) ⊗ₖ (1 : Matrix XLA XLA ℂ)) =
      ((1 : Matrix XLA XLA ℂ) ⊗ₖ ((MCY (sortedJoin S.outer Y.O Cd.RankZero cB cD'))ᴴ * IRY)) *
        strandPass Y N R' X E A := by
    intro cD'
    rw [Matrix.mul_assoc, hAB, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hic]
  have hGc : ∀ cD', ((1 : Matrix XLA XLA ℂ) ⊗ₖ (MDY cD')ᴴ) * (((1 : Matrix XLA XLA ℂ) ⊗ₖ (BMY cB)ᴴ) * PRA *
      ((BMY cB) ⊗ₖ (1 : Matrix XLA XLA ℂ))) * ((((BMY cB)ᴴ * IRY) ⊗ₖ (1 : Matrix XLA XLA ℂ)) *
        strandProj Y N R' e) =
      BCA * KMA (sortedJoin S.outer Y.O Cd.RankZero cB cD') *
        ((((MCY (sortedJoin S.outer Y.O Cd.RankZero cB cD'))ᴴ * IRY) ⊗ₖ (1 : Matrix XLA XLA ℂ)) *
          strandProj Y N R' e) := by
    intro cD'
    have hpe : ((1 : Matrix XLA XLA ℂ) ⊗ₖ (MCY (sortedJoin S.outer Y.O Cd.RankZero cB cD'))ᴴ) * PRA *
        (IRY ⊗ₖ (1 : Matrix XLA XLA ℂ)) =
        ((1 : Matrix XLA XLA ℂ) ⊗ₖ ((MCY (sortedJoin S.outer Y.O Cd.RankZero cB cD'))ᴴ * IRY)) *
          strandPass Y N R' X E A := by
      rw [Matrix.mul_assoc, hPr, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
    calc ((1 : Matrix XLA XLA ℂ) ⊗ₖ (MDY cD')ᴴ) * (((1 : Matrix XLA XLA ℂ) ⊗ₖ (BMY cB)ᴴ) * PRA *
          ((BMY cB) ⊗ₖ (1 : Matrix XLA XLA ℂ))) * ((((BMY cB)ᴴ * IRY) ⊗ₖ (1 : Matrix XLA XLA ℂ)) *
            strandProj Y N R' e)
        = ((1 : Matrix XLA XLA ℂ) ⊗ₖ (MDY cD')ᴴ) * (((1 : Matrix XLA XLA ℂ) ⊗ₖ (BMY cB)ᴴ) * PRA *
          ((BMY cB) ⊗ₖ (1 : Matrix XLA XLA ℂ))) * (((BMY cB)ᴴ * IRY) ⊗ₖ (1 : Matrix XLA XLA ℂ)) *
            strandProj Y N R' e := (Matrix.mul_assoc _ _ _).symm
      _ = ((1 : Matrix XLA XLA ℂ) ⊗ₖ ((MCY (sortedJoin S.outer Y.O Cd.RankZero cB cD'))ᴴ * IRY)) *
          strandPass Y N R' X E A * strandProj Y N R' e := congrArg (· * strandProj Y N R' e) (hAc cD')
      _ = ((1 : Matrix XLA XLA ℂ) ⊗ₖ (MCY (sortedJoin S.outer Y.O Cd.RankZero cB cD'))ᴴ) * PRA *
          (IRY ⊗ₖ (1 : Matrix XLA XLA ℂ)) * strandProj Y N R' e := congrArg (· * strandProj Y N R' e) hpe.symm
      _ = _ := (Matrix.mul_assoc _ _ _).trans (hS cD')
  have hD := copy_gram (bundleMerge S.outer Y.O Cd.RankZero cB) IRY
  rw [bundleMerge_range] at hD
  have hiso0 := iso_of_passNatural _ _ _ _ hAB hD hCB hu.1
  have hiso := iso_mul_right _ _ (strandProj Y N R' e) hiso0
  have hXu := (Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) ((CBaseY) A)))
  have hB := besideCable_adj_mul (W := WNY) _ hXu.1
  have hNs : ∀ c₁, ((MDY c₁) ⊗ₖ (1 : Matrix XLA XLA ℂ))ᴴ * ((((BMY cB)ᴴ * IRY) ⊗ₖ (1 : Matrix XLA XLA ℂ)) *
      strandProj Y N R' e) = (((MCY (sortedJoin S.outer Y.O Cd.RankZero cB c₁))ᴴ * IRY) ⊗ₖ
        (1 : Matrix XLA XLA ℂ)) * strandProj Y N R' e := by
    intro c₁
    rw [hic, conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
  have hQ : ∀ cD', (KMA (sortedJoin S.outer Y.O Cd.RankZero cB cD'))ᴴ *
      KMA (sortedJoin S.outer Y.O Cd.RankZero cB cD') *
      ((((MCY (sortedJoin S.outer Y.O Cd.RankZero cB cD'))ᴴ * IRY) ⊗ₖ (1 : Matrix XLA XLA ℂ)) *
        strandProj Y N R' e) =
      (((MCY (sortedJoin S.outer Y.O Cd.RankZero cB cD'))ᴴ * IRY) ⊗ₖ (1 : Matrix XLA XLA ℂ)) *
        strandProj Y N R' e := by
    intro cD'
    have hsum1 : (1 : Matrix (XLA × ((Fin Y.O.k × ({a // ¬ Cd.RankZero a} → S.outer.X false × S.outer.X true)) ×
        WNY)) (XLA × ((Fin Y.O.k × ({a // ¬ Cd.RankZero a} → S.outer.X false × S.outer.X true)) × WNY)) ℂ) =
        ∑ c₁, ((1 : Matrix XLA XLA ℂ) ⊗ₖ MDY c₁) * ((1 : Matrix XLA XLA ℂ) ⊗ₖ MDY c₁)ᴴ := by
      have e : ∀ c₁, ((1 : Matrix XLA XLA ℂ) ⊗ₖ MDY c₁) * ((1 : Matrix XLA XLA ℂ) ⊗ₖ MDY c₁)ᴴ =
          (1 : Matrix XLA XLA ℂ) ⊗ₖ (MDY c₁ * (MDY c₁)ᴴ) := fun c₁ => by
        rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
      simp only [e]
      rw [one_kron_mergeSum, hMsum, Matrix.one_kronecker_one]
    have hMs : ∀ c₁ c₂ : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O,
        ((1 : Matrix XLA XLA ℂ) ⊗ₖ MDY c₁)ᴴ * ((1 : Matrix XLA XLA ℂ) ⊗ₖ MDY c₂) = if c₁ = c₂ then 1 else 0 := by
      intro c₁ c₂
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hMM]
      by_cases h : c₁ = c₂
      · simp only [h, ite_true, Matrix.one_kronecker_one]
      · simp only [h, ite_false, Matrix.kronecker_zero]
    have hNs' : ∀ c₁ c₂ : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O,
        (MDY c₁ ⊗ₖ (1 : Matrix XLA XLA ℂ))ᴴ * (MDY c₂ ⊗ₖ (1 : Matrix XLA XLA ℂ)) = if c₁ = c₂ then 1 else 0 := by
      intro c₁ c₂
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hMM]
      by_cases h : c₁ = c₂
      · simp only [h, ite_true, Matrix.one_kronecker_one]
      · simp only [h, ite_false, Matrix.zero_kronecker]
    have hQi : ∀ c₁ : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O,
        (KMA (sortedJoin S.outer Y.O Cd.RankZero cB c₁))ᴴ * KMA (sortedJoin S.outer Y.O Cd.RankZero cB c₁) *
          ((KMA (sortedJoin S.outer Y.O Cd.RankZero cB c₁))ᴴ * KMA (sortedJoin S.outer Y.O Cd.RankZero cB c₁)) =
        (KMA (sortedJoin S.outer Y.O Cd.RankZero cB c₁))ᴴ * KMA (sortedJoin S.outer Y.O Cd.RankZero cB c₁) :=
      fun c₁ => copyTransport_KadjK_idem_of_cut Y Z
        (copyCellWord Y Sw (newPairs Y N (sortedJoin S.outer Y.O Cd.RankZero cB c₁)))
        eZ (cellCopyEquiv Y N Sw (sortedJoin S.outer Y.O Cd.RankZero cB c₁))
        (p (copyCellWord Y Sw (newPairs Y N (sortedJoin S.outer Y.O Cd.RankZero cB c₁))))
        (κ (copyCellWord Y Sw (newPairs Y N (sortedJoin S.outer Y.O Cd.RankZero cB c₁)))) e'
        ((congrArg conjTranspose (hadj (copyCellWord Y Sw (newPairs Y N (sortedJoin S.outer Y.O Cd.RankZero cB c₁))))).trans (conjTranspose_conjTranspose _)) (hκp (copyCellWord Y Sw (newPairs Y N (sortedJoin S.outer Y.O Cd.RankZero cB c₁)))) he'
    have hGB : ((1 : Matrix XLA XLA ℂ) ⊗ₖ (BMY cB)ᴴ) * PRA * ((BMY cB) ⊗ₖ (1 : Matrix XLA XLA ℂ)) *
        ((((BMY cB)ᴴ * IRY) ⊗ₖ (1 : Matrix XLA XLA ℂ)) * strandProj Y N R' e) =
        (∑ c₁, ((1 : Matrix XLA XLA ℂ) ⊗ₖ MDY c₁) * BCA * KMA (sortedJoin S.outer Y.O Cd.RankZero cB c₁) *
          (MDY c₁ ⊗ₖ (1 : Matrix XLA XLA ℂ))ᴴ) *
        ((((BMY cB)ᴴ * IRY) ⊗ₖ (1 : Matrix XLA XLA ℂ)) * strandProj Y N R' e) := by
      rw [Matrix.sum_mul]
      conv_lhs => rw [← Matrix.one_mul (((1 : Matrix XLA XLA ℂ) ⊗ₖ (BMY cB)ᴴ) * PRA *
        ((BMY cB) ⊗ₖ (1 : Matrix XLA XLA ℂ)) * ((((BMY cB)ᴴ * IRY) ⊗ₖ (1 : Matrix XLA XLA ℂ)) *
          strandProj Y N R' e)), hsum1, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      calc ((1 : Matrix XLA XLA ℂ) ⊗ₖ MDY c₁) * ((1 : Matrix XLA XLA ℂ) ⊗ₖ MDY c₁)ᴴ *
            (((1 : Matrix XLA XLA ℂ) ⊗ₖ (BMY cB)ᴴ) * PRA * ((BMY cB) ⊗ₖ (1 : Matrix XLA XLA ℂ)) *
              ((((BMY cB)ᴴ * IRY) ⊗ₖ (1 : Matrix XLA XLA ℂ)) * strandProj Y N R' e))
          = ((1 : Matrix XLA XLA ℂ) ⊗ₖ MDY c₁) * (((1 : Matrix XLA XLA ℂ) ⊗ₖ (MDY c₁)ᴴ) *
              (((1 : Matrix XLA XLA ℂ) ⊗ₖ (BMY cB)ᴴ) * PRA * ((BMY cB) ⊗ₖ (1 : Matrix XLA XLA ℂ))) *
              ((((BMY cB)ᴴ * IRY) ⊗ₖ (1 : Matrix XLA XLA ℂ)) * strandProj Y N R' e)) := by
            rw [conjTranspose_kronecker, conjTranspose_one]; simp only [Matrix.mul_assoc]
        _ = ((1 : Matrix XLA XLA ℂ) ⊗ₖ MDY c₁) * (BCA * KMA (sortedJoin S.outer Y.O Cd.RankZero cB c₁) *
              ((((MCY (sortedJoin S.outer Y.O Cd.RankZero cB c₁))ᴴ * IRY) ⊗ₖ (1 : Matrix XLA XLA ℂ)) *
                strandProj Y N R' e)) := congrArg (((1 : Matrix XLA XLA ℂ) ⊗ₖ MDY c₁) * ·) (hGc c₁)
        _ = ((1 : Matrix XLA XLA ℂ) ⊗ₖ MDY c₁) * (BCA * KMA (sortedJoin S.outer Y.O Cd.RankZero cB c₁) *
              ((MDY c₁ ⊗ₖ (1 : Matrix XLA XLA ℂ))ᴴ * ((((BMY cB)ᴴ * IRY) ⊗ₖ (1 : Matrix XLA XLA ℂ)) *
                strandProj Y N R' e))) :=
            congrArg (fun W0 => ((1 : Matrix XLA XLA ℂ) ⊗ₖ MDY c₁) *
              (BCA * KMA (sortedJoin S.outer Y.O Cd.RankZero cB c₁) * W0)) (hNs c₁).symm
        _ = _ := mul_assoc_five _ _ _ _ _
    have h := block_fix (fun c₁ => (1 : Matrix XLA XLA ℂ) ⊗ₖ MDY c₁) hMs (fun c₁ => MDY c₁ ⊗ₖ (1 : Matrix XLA XLA ℂ))
      hNs' BCA hB (fun c₁ => KMA (sortedJoin S.outer Y.O Cd.RankZero cB c₁)) hQi
      (((1 : Matrix XLA XLA ℂ) ⊗ₖ (BMY cB)ᴴ) * PRA * ((BMY cB) ⊗ₖ (1 : Matrix XLA XLA ℂ)))
      ((((BMY cB)ᴴ * IRY) ⊗ₖ (1 : Matrix XLA XLA ℂ)) * strandProj Y N R' e) hGB hiso
      (fun c₁ => (((MCY (sortedJoin S.outer Y.O Cd.RankZero cB c₁))ᴴ * IRY) ⊗ₖ (1 : Matrix XLA XLA ℂ)) *
        strandProj Y N R' e) hNs cD'
    exact h
  have hBB := Fine.besideOf_mul_adj (W := WNY)
    (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι) hXu.2
  let T0 : Matrix (Fin Y.O.k × (XLA × WNY)) (Fin Y.O.k × (XLA × WNY)) ℂ :=
    Matrix.of fun r q => (CTY) e (r.1, r.2.1) (q.1, q.2.1) * (1 : Matrix WNY WNY ℂ) r.2.2 q.2.2
  have hRl : ∀ cD', RLA (sortedJoin S.outer Y.O Cd.RankZero cB cD') = T0 := fun cD' => by
    ext r q
    exact strandCut_copyPairRows_apply Y N Sw e Z eZ e' hX _ r q
  have kL : ∀ c₀ a, (frobeniusLeftAction (S.outer.compMulOf Y.O.sort Y.O.res.ι) a ⊗ₖ (1 : Matrix WNY WNY ℂ)) *
      (MDY c₀)ᴴ = (MDY c₀)ᴴ * LAY a := by
    intro c₀ a
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      FrameChain.mergeCoord_adjoint_leftAction S.outer N.G N.mixed Y.O {a // ¬ Cd.RankZero a} (Fintype.equivFin _) c₀ a]
  have kR : ∀ c₀ a, LAY a * MDY c₀ =
      MDY c₀ * (frobeniusLeftAction (S.outer.compMulOf Y.O.sort Y.O.res.ι) a ⊗ₖ (1 : Matrix WNY WNY ℂ)) := by
    intro c₀ a
    obtain ⟨a', ha'⟩ : ∃ a', (frobeniusLeftAction (S.outer.compMulOf Y.O.sort Y.O.res.ι) a)ᴴ =
        frobeniusLeftAction (S.outer.compMulOf Y.O.sort Y.O.res.ι) a' :=
      ⟨_, (FrameChain.leftAction_pointAdjoint Y.O.res.specialDaggerFrobenius a).symm⟩
    have e := congrArg conjTranspose (kL c₀ a')
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one, ← ha']
      at e
    exact e.symm
  have hσc : ∀ (σ : Matrix ((Fin Y.O.k × ({a // ¬ Cd.RankZero a} → S.outer.X false × S.outer.X true)) × WNY)
      ((Fin Y.O.k × ({a // ¬ Cd.RankZero a} → S.outer.X false × S.outer.X true)) × WNY) ℂ),
      (∀ a, LAY a * σ = σ * LAY a) →
      ∀ c₁ c₂ a, (frobeniusLeftAction (S.outer.compMulOf Y.O.sort Y.O.res.ι) a ⊗ₖ (1 : Matrix WNY WNY ℂ)) *
          ((MDY c₁)ᴴ * σ * MDY c₂) =
        ((MDY c₁)ᴴ * σ * MDY c₂) * (frobeniusLeftAction (S.outer.compMulOf Y.O.sort Y.O.res.ι) a ⊗ₖ
          (1 : Matrix WNY WNY ℂ)) := by
    intro σ hσ c₁ c₂ a
    calc (frobeniusLeftAction (S.outer.compMulOf Y.O.sort Y.O.res.ι) a ⊗ₖ (1 : Matrix WNY WNY ℂ)) *
          ((MDY c₁)ᴴ * σ * MDY c₂)
        = (MDY c₁)ᴴ * (LAY a * σ) * MDY c₂ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kL]; simp only [Matrix.mul_assoc]
      _ = (MDY c₁)ᴴ * σ * (LAY a * MDY c₂) := by rw [hσ a]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [kR]; simp only [Matrix.mul_assoc]
  have hMir : ∀ cD', T0 * (BCAᴴ * ((1 : Matrix XLA XLA ℂ) ⊗ₖ ((MDY cD')ᴴ * ((BMY cB)ᴴ * IRY))) *
      strandPass Y N R' X E A) =
      BCAᴴ * ((1 : Matrix XLA XLA ℂ) ⊗ₖ ((MDY cD')ᴴ * ((BMY cB)ᴴ * IRY))) * strandPass Y N R' X E A *
        strandProj Y N R' e := by
    refine block_mirror (Cfc).laws (strandPass Y N R' X E A) hu.1 hu.2
      (fun cD' => BCAᴴ * ((1 : Matrix XLA XLA ℂ) ⊗ₖ ((MDY cD')ᴴ * ((BMY cB)ᴴ * IRY))))
      T0 (strandProj Y N R' e) (fun t => hNat t) Set.univ (Algebra.adjoin_univ _ _) (fun t _ => ?_)
      (fun c₁ => ?_)
    · obtain ⟨σ, hc, hσ⟩ := hLL ((t : Matrix (Fin k') (Fin k') ℂ) * Cd.compUnit R'.ι)
      refine ⟨fun c₁ c₂ => BCAᴴ * ((1 : Matrix XLA XLA ℂ) ⊗ₖ ((MDY c₁)ᴴ * σ * MDY c₂)) * BCA, fun c₁ => ?_,
        fun c₁ c₂ => ?_⟩
      · exact carried_block BCA hBB (fun c₂ => (MDY c₂)ᴴ * ((BMY cB)ᴴ * IRY))
          (Fine.frobRight (Cd.compMul R'.ι) ((t : Matrix (Fin k') (Fin k') ℂ) * Cd.compUnit R'.ι))
          (fun c₁ c₂ => (MDY c₁)ᴴ * σ * MDY c₂)
          (fun c₁ => copy_mul_block (fun c₂ => MDY c₂) hMsum ((BMY cB)ᴴ * IRY) σ _ hc c₁) c₁
      · exact Fine.besideConj_comm Y.O.res.specialDaggerFrobenius
          (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
          ((CTY) e) (fun t => cellTransport_right_old Y e t)
          ((MDY c₁)ᴴ * σ * MDY c₂) (hσc σ hσ c₁ c₂) T0 (fun _ _ => rfl)
    · have h0 := strandCopy_unitCol Y N R' X E Sw eI emb e ha Z eZ e' hX (sortedJoin S.outer Y.O Cd.RankZero cB c₁)
      rw [hRl, hic] at h0
      exact h0
  have hR := fix_of_factor _ _ _ _
    ((copyTransport_KadjK Y Z (copyCellWord Y Sw (newPairs Y N
      (sortedJoin S.outer Y.O Cd.RankZero cB cD))) eZ
      (cellCopyEquiv Y N Sw (sortedJoin S.outer Y.O Cd.RankZero cB cD))
      (p (copyCellWord Y Sw (newPairs Y N (sortedJoin S.outer Y.O Cd.RankZero cB cD))))
      (κ (copyCellWord Y Sw (newPairs Y N (sortedJoin S.outer Y.O Cd.RankZero cB cD))))
      ((congrArg conjTranspose (hadj (copyCellWord Y Sw (newPairs Y N (sortedJoin S.outer Y.O Cd.RankZero cB cD))))).trans (conjTranspose_conjTranspose _))).trans
      (copyTransport_comp_cols_cut Y Z (copyCellWord Y Sw (newPairs Y N
        (sortedJoin S.outer Y.O Cd.RankZero cB cD))) eZ
        (cellCopyEquiv Y N Sw (sortedJoin S.outer Y.O Cd.RankZero cB cD))
        (p (copyCellWord Y Sw (newPairs Y N (sortedJoin S.outer Y.O Cd.RankZero cB cD))))
        (κ (copyCellWord Y Sw (newPairs Y N (sortedJoin S.outer Y.O Cd.RankZero cB cD)))) e'
        (congrArg InducedCategory.Hom.hom (hκp (copyCellWord Y Sw (newPairs Y N (sortedJoin S.outer Y.O Cd.RankZero cB cD)))))))
    (copyRtensor_id_idem Y Z (copyCellWord Y Sw (newPairs Y N
      (sortedJoin S.outer Y.O Cd.RankZero cB cD))) eZ
      (cellCopyEquiv Y N Sw (sortedJoin S.outer Y.O Cd.RankZero cB cD))) (hQ cD)
  have hK := strandCopy_tieV Y N Sw e Z eZ p κ e' (sortedJoin S.outer Y.O Cd.RankZero cB cD) (hκp (copyCellWord Y Sw (newPairs Y N (sortedJoin S.outer Y.O Cd.RankZero cB cD)))) _ hX hR
  have hE := strandCopy_proj_cut Y N R' Sw eI emb e ha hm (sortedJoin S.outer Y.O Cd.RankZero cB cD)
  have hEE := strandProj_idem Y N R' e ha he
  have hL := strandLetterPassAt_cutRule Y N Sw A Z eZ p e' he' habs (sortedJoin S.outer Y.O Cd.RankZero cB cD)
  have hM : RLA (sortedJoin S.outer Y.O Cd.RankZero cB cD) * (BCAᴴ * (((1 : Matrix XLA XLA ℂ) ⊗ₖ
      ((MCY (sortedJoin S.outer Y.O Cd.RankZero cB cD))ᴴ * IRY)) * strandPass Y N R' X E A)) =
      BCAᴴ * (((1 : Matrix XLA XLA ℂ) ⊗ₖ ((MCY (sortedJoin S.outer Y.O Cd.RankZero cB cD))ᴴ * IRY)) *
        strandPass Y N R' X E A) * strandProj Y N R' e := by
    rw [hRl, hic]
    simpa only [Matrix.mul_assoc] using hMir cD
  have hOff := off_of_block _ BCA _ _ _ _ _ _ (hAc cD) hL hM hEE
  have h := c2_copy_of_block _ BCA _ _ _ _ _ _ _ hu.2 (hAc cD) hB (hGc cD) hOff hK hE hEE
  have e1 := strandOldCopy_eq Y N Sw A Z eZ p hZ (sortedJoin S.outer Y.O Cd.RankZero cB cD)
  kernel_exact (e1.symm ▸ h)

/-- **(C2) at a full copy from the copy laws at its bundle copy** (Lemmas 15.16 and 15.17): at
`c = (c_B, c_D)`, the copy passage, the naturality of the compressed range and the left linearity at the bundle copy
`i^B_(c_B)` (the facts quadratic in the copy), the presented passage on the range of the lift at every copy
`(c_B, c_D')` (linear in the copy, `hS`) and the naturality of the realized identity of the lift give (C2) at `c`. -/
theorem cellC2Copy_of_bundle (x : Bool)
    (hm : FrameChain.RelMixOpened S.outer N.G N.mixed (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (hP : MatrixPassNatural (cellLiftPass Y N R' X E x) PRY IRY)
    (cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O)
    (hCA : MatrixPassNatural (cellLiftPass Y N R' X E x)
      (((1 : Matrix XLY XLY ℂ) ⊗ₖ (BMY cB)ᴴ) * PRY * ((BMY cB) ⊗ₖ (1 : Matrix XLY XLY ℂ))) ((BMY cB)ᴴ * IRY))
    (hCB : MatrixPassNatural (cellLiftPass Y N R' X E x) (cellLiftPass Y N R' X E x)
      ((IRY)ᴴ * (bundleMergeRange S.outer Y.O Cd.RankZero cB ⊗ₖ (1 : Matrix WNY WNY ℂ)) * IRY))
    (hLL : ∀ v : Matrix (Fin k') Unit ℂ, ∃ σ : Matrix ((Fin Y.O.k × ({a // ¬ Cd.RankZero a} →
        S.outer.X false × S.outer.X true)) × WNY) ((Fin Y.O.k × ({a // ¬ Cd.RankZero a} →
        S.outer.X false × S.outer.X true)) × WNY) ℂ,
      (BMY cB)ᴴ * IRY * Fine.frobRight (Cd.compMul R'.ι) v = σ * ((BMY cB)ᴴ * IRY) ∧
      ∀ a, LAY a * σ = σ * LAY a)
    (hS : ∀ cD : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O,
      ((1 : Matrix XLY XLY ℂ) ⊗ₖ (MCY (sortedJoin S.outer Y.O Cd.RankZero cB cD))ᴴ) * PRY *
          ((IRY ⊗ₖ (1 : Matrix XLY XLY ℂ)) * cellLiftProj Y N R' x) =
        BCY * KMY (sortedJoin S.outer Y.O Cd.RankZero cB cD) *
          ((((MCY (sortedJoin S.outer Y.O Cd.RankZero cB cD))ᴴ * IRY) ⊗ₖ (1 : Matrix XLY XLY ℂ)) *
            cellLiftProj Y N R' x))
    (hNat : CellNatural Y N R' X E (𝟙 (cellLiftLetter Y x)))
    (cD : {a // ¬ Cd.RankZero a} → PositionPair S.outer Y.O) :
    CellC2Copy Y N R' X E Sw eI emb x (sortedJoin S.outer Y.O Cd.RankZero cB cD) := by
  kernel_exact strandC2Copy_of_bundle Y N R' X E Sw eI emb (𝟙 (cellLiftLetter Y x)) ((EActZ).id_mem _) (Category.id_comp _) (copyLiftLetter Y x) (liftBaseEquiv Y x)
    (copyStrandPassF Y x) (copyStrandPassFAdj Y x) (𝟙 (copyLiftLetter Y x)) (Category.id_comp _)
    (by kernel_exact copyTransport_id_liftLetter Y x)
    (fun U => by rw [MonoidalCategory.id_whiskerRight, Category.id_comp])
    (copyTransport_strandAdj Y x)
    (vac_copyAdj_pass Y x)
    (by kernel_exact compPass_copyBase Y (cellPair₀ Y) (FreeMonoidalCategory.of (Sum.inr (Sum.inr x))))
    hm Q hP cB hCA hCB hLL hS hNat cD


set_option maxHeartbeats 200000

/-- **(C2) at the single-strand cable from the copy laws at the bundle copies** (Lemmas 15.16 and 15.17): with the points
of rank `0` numbered first, the cut of every list of codes, the naturality of the realized identity of the lift, and at
every bundle copy `c_B` the copy passage, the naturality of the compressed bundle range and the left linearity of the
bundle copy give (C2) at the single-lift cable: (C2) holds at every full copy
`(c_B, c_D)` (`cellC2Copy_of_bundle`). -/
theorem strandC2SL_of_bundle {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A)
    (ha : e.hom ∈ (EActZ).actual) (he : e ≫ e = e) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z)
    (κ : ∀ U, U ⊗ Z ⟶ Z ⊗ U) (e' : Z ⟶ Z) (he' : e' ≫ e' = e')
    (hX : (copyTransport Y e').submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm) = (CTY) e)
    (habs : ∀ U, (e' ▷ U) ≫ p U = p U) (hadj : ∀ U, copyTransport Y (κ U) = (copyTransport Y (p U))ᴴ)
    (hκp : ∀ U, κ U ≫ p U = @CategoryStruct.id (CopyWords Y) _ U ⊗ₘ e')
    (hZ : S.outer.compPass (Fine.wordCar (PcY) (copyBase Y Z)) Y.O.sort Y.O.res.ι =
      (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι).submatrix
        (eZ.prodCongr (Equiv.refl _)) ((Equiv.refl _).prodCongr eZ))
    (hm : FrameChain.RelMixOpened S.outer N.G N.mixed (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ)
    (hT : ∀ t, MatrixPassNatural ((strandRecordCar Y N R' X E A).pass (Sum.inr t)) (Q t) (emb t))
    (hCA : ∀ cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O, MatrixPassNatural (strandPass Y N R' X E A)
      (((1 : Matrix XLA XLA ℂ) ⊗ₖ (BMY cB)ᴴ) * PRA * ((BMY cB) ⊗ₖ (1 : Matrix XLA XLA ℂ))) ((BMY cB)ᴴ * IRY))
    (hCB : ∀ cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O, MatrixPassNatural (strandPass Y N R' X E A)
      (strandPass Y N R' X E A)
      ((IRY)ᴴ * (bundleMergeRange S.outer Y.O Cd.RankZero cB ⊗ₖ (1 : Matrix WNY WNY ℂ)) * IRY))
    (hLL : ∀ (cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O) (v : Matrix (Fin k') Unit ℂ),
      ∃ σ : Matrix ((Fin Y.O.k × ({a // ¬ Cd.RankZero a} →
        S.outer.X false × S.outer.X true)) × WNY) ((Fin Y.O.k × ({a // ¬ Cd.RankZero a} →
        S.outer.X false × S.outer.X true)) × WNY) ℂ,
      (BMY cB)ᴴ * IRY * Fine.frobRight (Cd.compMul R'.ι) v = σ * ((BMY cB)ᴴ * IRY) ∧
      ∀ a, LAY a * σ = σ * LAY a)
    (HL : ∀ (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O),
      (ONEA ⊗ₖ (mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ℂ))ᴴ) *
          strandListPresentedPass Y N Sw eI A Q ts *
          (strandListPresentProj Y N Sw e ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEA)) =
        besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) *
          (copyTransport Y (κ (copyCellWord Y Sw (codesAtPairs Y N ts cs)))).submatrix
            (copyRowsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N ts cs)) eZ
              (pairsEquiv Y N Sw ts cs))
            (copyColsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N ts cs)) eZ
              (pairsEquiv Y N Sw ts cs)) *
          (strandListOldConj Y N Sw e ts * (listCopyJ Y N Sw eI emb ts cs ⊗ₖ ONEA)))
    (hNat : CellNatural Y N R' X E e) :
    StrandC2SL Y N R' X E Sw eI emb A e Z eZ p := by
  have hW : ∀ s, (strandRecordCar Y N R' X E A).pass (Sum.inl s) =
      (Fine.wordCar (PcY) ((CBaseY) A)).pass s := by
    kernel_exact relPassYOld_cell Y N R' X E ((AlphY).rword A)
  have hP := FrameChain.presentedPass_natural S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R'
    (Fine.wordCar (PcY) ((CBaseY) A)) (strandRecordCar Y N R' X E A) hW Q hT
  have key : ∀ c, StrandC2Copy Y N R' X E Sw eI emb A e Z eZ p c := by
    intro c
    have hc : sortedJoin S.outer Y.O Cd.RankZero (fun a => c a.1) (fun a => c a.1) = c := by
      funext a
      by_cases h : Cd.RankZero a <;> simp [sortedJoin, h]
    have h : StrandC2Copy Y N R' X E Sw eI emb A e Z eZ p
        (sortedJoin S.outer Y.O Cd.RankZero (fun a => c a.1) (fun a => c a.1)) := by
      kernel_exact strandC2Copy_of_bundle Y N R' X E Sw eI emb e ha he Z eZ p κ e' he' hX habs hadj hκp hZ hm Q hP
        (fun a => c a.1) (hCA _) (hCB _) (hLL _)
        (fun cD => strandCopy_presentE_of_cut Y N R' Sw eI emb e ha Z eZ κ _ hm Q
          (strandCopy_hCut_of_list Y N Sw eI emb e Z eZ κ _ Q HL))
        hNat (fun a => c a.1)
    rw [hc] at h
    exact h
  exact FrameChain.c2_of_copies _ (mergeCoord_sum S.outer Y.O _ _) _ _ _ _ key

/-- **(C2) at the single-lift cable from the copy laws at the bundle copies** (Lemmas 15.16 and 15.17): with the points
of rank `0` numbered first, the cut of every list of codes, the naturality of the realized identity of the lift, and at
every bundle copy `c_B` the copy passage, the naturality of the compressed bundle range and the left linearity of the
bundle copy give (C2) at the single-lift cable: (C2) holds at every full copy
`(c_B, c_D)` (`cellC2Copy_of_bundle`). -/
theorem cellC2SL_of_bundle (x : Bool)
    (hm : FrameChain.RelMixOpened S.outer N.G N.mixed (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (hT : ∀ t, MatrixPassNatural ((cellLiftRecordCar Y N R' X E x).pass (Sum.inr t)) (Q t) (emb t))
    (hCA : ∀ cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O, MatrixPassNatural (cellLiftPass Y N R' X E x)
      (((1 : Matrix XLY XLY ℂ) ⊗ₖ (BMY cB)ᴴ) * PRY * ((BMY cB) ⊗ₖ (1 : Matrix XLY XLY ℂ))) ((BMY cB)ᴴ * IRY))
    (hCB : ∀ cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O, MatrixPassNatural (cellLiftPass Y N R' X E x)
      (cellLiftPass Y N R' X E x)
      ((IRY)ᴴ * (bundleMergeRange S.outer Y.O Cd.RankZero cB ⊗ₖ (1 : Matrix WNY WNY ℂ)) * IRY))
    (hLL : ∀ (cB : {a // Cd.RankZero a} → PositionPair S.outer Y.O) (v : Matrix (Fin k') Unit ℂ),
      ∃ σ : Matrix ((Fin Y.O.k × ({a // ¬ Cd.RankZero a} →
        S.outer.X false × S.outer.X true)) × WNY) ((Fin Y.O.k × ({a // ¬ Cd.RankZero a} →
        S.outer.X false × S.outer.X true)) × WNY) ℂ,
      (BMY cB)ᴴ * IRY * Fine.frobRight (Cd.compMul R'.ι) v = σ * ((BMY cB)ᴴ * IRY) ∧
      ∀ a, LAY a * σ = σ * LAY a)
    (HL : ∀ (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O),
      (ONEX ⊗ₖ (mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ℂ))ᴴ) *
          listPresentedPass Y N Sw eI x Q ts *
          (listPresentProj Y N Sw x ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEX)) =
        besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort Y.O.res.ι)
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) *
          (copyTransport Y (copyStrandPassFAdj Y x (copyCellWord Y Sw (codesAtPairs Y N ts cs)))).submatrix
            (copyRowsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (codesAtPairs Y N ts cs)) (liftBaseEquiv Y x)
              (pairsEquiv Y N Sw ts cs))
            (copyColsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (codesAtPairs Y N ts cs)) (liftBaseEquiv Y x)
              (pairsEquiv Y N Sw ts cs)) *
          (listOldConj Y N Sw x ts * (listCopyJ Y N Sw eI emb ts cs ⊗ₖ ONEX)))
    (hNat : CellNatural Y N R' X E (𝟙 (cellLiftLetter Y x))) :
    CellC2SL Y N R' X E Sw eI emb x := by
  kernel_exact strandC2SL_of_bundle Y N R' X E Sw eI emb (𝟙 (cellLiftLetter Y x)) ((EActZ).id_mem _) (Category.id_comp _) (copyLiftLetter Y x) (liftBaseEquiv Y x)
    (copyStrandPassF Y x) (copyStrandPassFAdj Y x) (𝟙 (copyLiftLetter Y x)) (Category.id_comp _)
    (by kernel_exact copyTransport_id_liftLetter Y x)
    (fun U => by rw [MonoidalCategory.id_whiskerRight, Category.id_comp])
    (copyTransport_strandAdj Y x)
    (vac_copyAdj_pass Y x)
    (by kernel_exact compPass_copyBase Y (cellPair₀ Y) (FreeMonoidalCategory.of (Sum.inr (Sum.inr x))))
    hm Q hT hCA hCB hLL HL hNat

/-- **(C2) at the single-strand cable from the relations of the pairs at the bundle codes**
(Lemmas 15.16 and 15.17): `RelLeft` at the codes of rank `0` only, `RelMix`, `RelCross`, the relative units passing the
record word of the lift as the pairs pass its base word (`hY`), the cut of every list of codes and the naturality of
the realized identity of the lift give (C2) at the single-lift cable: the copy laws hold at every bundle copy
(`merge_natural_bundle`, `presentReg_copyPass_bundle`, `copy_presentReg_leftLin_bundle`). -/
theorem strandC2SL_of_bundle_rel {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A)
    (ha : e.hom ∈ (EActZ).actual) (he : e ≫ e = e) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z)
    (κ : ∀ U, U ⊗ Z ⟶ Z ⊗ U) (e' : Z ⟶ Z) (he' : e' ≫ e' = e')
    (hX : (copyTransport Y e').submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm) = (CTY) e)
    (habs : ∀ U, (e' ▷ U) ≫ p U = p U) (hadj : ∀ U, copyTransport Y (κ U) = (copyTransport Y (p U))ᴴ)
    (hκp : ∀ U, κ U ≫ p U = @CategoryStruct.id (CopyWords Y) _ U ⊗ₘ e')
    (hZ : S.outer.compPass (Fine.wordCar (PcY) (copyBase Y Z)) Y.O.sort Y.O.res.ι =
      (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι).submatrix
        (eZ.prodCongr (Equiv.refl _)) ((Equiv.refl _).prodCongr eZ))
    (rel : ∀ t, Matrix (N.G.code t).H (S.outer.X false × S.outer.X true) ℂ)
    (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hRL : FrameChain.RelLeftOn S.outer N.G emb (fun t => (CBaseY) (Sw t)) eI rel
      (fun t => Cd.rank (Sum.inr t) = 0))
    (hRM : FrameChain.RelMix S.outer N.G N.mixed rel)
    (hRC : FrameChain.RelCross S.outer N.G (PcY) emb (fun t => (CBaseY) (Sw t)) eI rel)
    (hm : FrameChain.RelMixOpened S.outer N.G N.mixed (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    (hY : ∀ t, MatrixPassNatural (slotPairPass (Fine.wordCar (PcY) ((CBaseY) A)))
      ((strandRecordCar Y N R' X E A).pass (Sum.inr t)) (rel t))
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ)
    (hT : ∀ t, MatrixPassNatural ((strandRecordCar Y N R' X E A).pass (Sum.inr t)) (Q t) (emb t))
    (HL : ∀ (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O),
      (ONEA ⊗ₖ (mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ℂ))ᴴ) *
          strandListPresentedPass Y N Sw eI A Q ts *
          (strandListPresentProj Y N Sw e ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEA)) =
        besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) *
          (copyTransport Y (κ (copyCellWord Y Sw (codesAtPairs Y N ts cs)))).submatrix
            (copyRowsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N ts cs)) eZ
              (pairsEquiv Y N Sw ts cs))
            (copyColsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N ts cs)) eZ
              (pairsEquiv Y N Sw ts cs)) *
          (strandListOldConj Y N Sw e ts * (listCopyJ Y N Sw eI emb ts cs ⊗ₖ ONEA)))
    (hNat : CellNatural Y N R' X E e) :
    StrandC2SL Y N R' X E Sw eI emb A e Z eZ p := by
  have hW : ∀ s, (strandRecordCar Y N R' X E A).pass (Sum.inl s) =
      (Fine.wordCar (PcY) ((CBaseY) A)).pass s := by
    kernel_exact relPassYOld_cell Y N R' X E ((AlphY).rword A)
  have hP := FrameChain.presentedPass_natural S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R'
    (Fine.wordCar (PcY) ((CBaseY) A)) (strandRecordCar Y N R' X E A) hW Q hT
  have hCB := fun cB => FrameChain.merge_natural_bundle (O := Y.O) (Pcar := PcY) (emb := emb)
    (lw := fun t => (CBaseY) (Sw t)) (eI := eI) (rel := rel) (strandRecordCar Y N R' X E A)
    (Fine.wordCar (PcY) ((CBaseY) A)) R' hemb hRL hRM hRC hW hY cB
  kernel_exact strandC2SL_of_bundle Y N R' X E Sw eI emb e ha he Z eZ p κ e' he' hX habs hadj hκp hZ hm Q hT
    (fun cB => FrameChain.presentReg_copyPass_bundle S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t))
      eI rel R' hemb hRL hRM hRC _ PRA hP cB (hCB cB)) hCB
    (fun cB v => FrameChain.copy_presentReg_leftLin_bundle S.outer N.G N.mixed Cd Y.O (PcY) emb
      (fun t => (CBaseY) (Sw t)) eI rel R' hemb hRL hRM hRC cB v) HL hNat

/-- **(C2) at the single-lift cable from the relations of the pairs at the bundle codes**
(Lemmas 15.16 and 15.17): `RelLeft` at the codes of rank `0` only, `RelMix`, `RelCross`, the relative units passing the
record word of the lift as the pairs pass its base word (`hY`), the cut of every list of codes and the naturality of
the realized identity of the lift give (C2) at the single-lift cable: the copy laws hold at every bundle copy
(`merge_natural_bundle`, `presentReg_copyPass_bundle`, `copy_presentReg_leftLin_bundle`). -/
theorem cellC2SL_of_bundle_rel (x : Bool) (rel : ∀ t, Matrix (N.G.code t).H (S.outer.X false × S.outer.X true) ℂ)
    (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hRL : FrameChain.RelLeftOn S.outer N.G emb (fun t => (CBaseY) (Sw t)) eI rel
      (fun t => Cd.rank (Sum.inr t) = 0))
    (hRM : FrameChain.RelMix S.outer N.G N.mixed rel)
    (hRC : FrameChain.RelCross S.outer N.G (PcY) emb (fun t => (CBaseY) (Sw t)) eI rel)
    (hm : FrameChain.RelMixOpened S.outer N.G N.mixed (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    (hY : ∀ t, MatrixPassNatural (slotPairPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))))
      ((cellLiftRecordCar Y N R' X E x).pass (Sum.inr t)) (rel t))
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (hT : ∀ t, MatrixPassNatural ((cellLiftRecordCar Y N R' X E x).pass (Sum.inr t)) (Q t) (emb t))
    (HL : ∀ (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O),
      (ONEX ⊗ₖ (mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ℂ))ᴴ) *
          listPresentedPass Y N Sw eI x Q ts *
          (listPresentProj Y N Sw x ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEX)) =
        besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort Y.O.res.ι)
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) *
          (copyTransport Y (copyStrandPassFAdj Y x (copyCellWord Y Sw (codesAtPairs Y N ts cs)))).submatrix
            (copyRowsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (codesAtPairs Y N ts cs)) (liftBaseEquiv Y x)
              (pairsEquiv Y N Sw ts cs))
            (copyColsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (codesAtPairs Y N ts cs)) (liftBaseEquiv Y x)
              (pairsEquiv Y N Sw ts cs)) *
          (listOldConj Y N Sw x ts * (listCopyJ Y N Sw eI emb ts cs ⊗ₖ ONEX)))
    (hNat : CellNatural Y N R' X E (𝟙 (cellLiftLetter Y x))) :
    CellC2SL Y N R' X E Sw eI emb x := by
  kernel_exact strandC2SL_of_bundle_rel Y N R' X E Sw eI emb (𝟙 (cellLiftLetter Y x)) ((EActZ).id_mem _) (Category.id_comp _) (copyLiftLetter Y x) (liftBaseEquiv Y x)
    (copyStrandPassF Y x) (copyStrandPassFAdj Y x) (𝟙 (copyLiftLetter Y x)) (Category.id_comp _)
    (by kernel_exact copyTransport_id_liftLetter Y x)
    (fun U => by rw [MonoidalCategory.id_whiskerRight, Category.id_comp])
    (copyTransport_strandAdj Y x)
    (vac_copyAdj_pass Y x)
    (by kernel_exact compPass_copyBase Y (cellPair₀ Y) (FreeMonoidalCategory.of (Sum.inr (Sum.inr x))))
    rel hemb hRL hRM hRC hm hY Q hT HL hNat

/-- **The cut of the lists of codes for a strand** (Section 15): at every list of codes `ts` and every list of
position pairs `cs`, the merge at `cs` after the presented passage of the strand through the old frame and the codes,
on the realized cut of the strand read on the codes, is the passage of the old frame beside the cell word after the
transported adjoint passage `κ` of the carried word, on the cut passed back through the cell word after the copy at
`cs`. -/
def StrandListCuts (A : Detectors.Alpha.AWords (LObjY)) (e : A ⟶ A) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (κ : ∀ U, U ⊗ Z ⟶ Z ⊗ U)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t) (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ) : Prop :=
  ∀ (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O),
      (ONEA ⊗ₖ (mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ℂ))ᴴ) *
          strandListPresentedPass Y N Sw eI A Q ts *
          (strandListPresentProj Y N Sw e ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEA)) =
        besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) *
          (copyTransport Y (κ (copyCellWord Y Sw (codesAtPairs Y N ts cs)))).submatrix
            (copyRowsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N ts cs)) eZ (pairsEquiv Y N Sw ts cs))
            (copyColsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N ts cs)) eZ (pairsEquiv Y N Sw ts cs)) *
          (strandListOldConj Y N Sw e ts * (listCopyJ Y N Sw eI emb ts cs ⊗ₖ ONEA))

/-- **(C2) at the single-strand cable of a cut strand** (Theorem 15.20 at the printed cuts; Lemmas 15.16 and 15.17):
for a cut strand `T` with the laws of its carried word at the pair of the cell (`StrandCopyAdjLaws`: a cut `e'`
carried from the cut of `T`, adjoint passages `κ` with `p p† = 1 ⊗ e'` and `p† p = e' ⊗ 1`), `RelLeft` at the codes
of rank `0`, `RelMix`, `RelCross`, the relative units passing the record word of `T` as the pairs pass its base word,
the cut of the lists of codes and the naturality of the realized cut give (C2) at the single-strand cable of `T`. -/
theorem cutStrandC2SL_of_bundle_rel (T : CellCutStrand Y) (e' : T.copyObj ⟶ T.copyObj) (κ : CopyAdjPasses Y T)
    (hL : StrandCopyAdjLaws Y T e' κ)
    (rel : ∀ t, Matrix (N.G.code t).H (S.outer.X false × S.outer.X true) ℂ)
    (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hRL : FrameChain.RelLeftOn S.outer N.G emb (fun t => (CBaseY) (Sw t)) eI rel
      (fun t => Cd.rank (Sum.inr t) = 0))
    (hRM : FrameChain.RelMix S.outer N.G N.mixed rel)
    (hRC : FrameChain.RelCross S.outer N.G (PcY) emb (fun t => (CBaseY) (Sw t)) eI rel)
    (hm : FrameChain.RelMixOpened S.outer N.G N.mixed (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    (hY : ∀ t, MatrixPassNatural (slotPairPass (Fine.wordCar (PcY) ((CBaseY) T.obj)))
      ((strandRecordCar Y N R' X E T.obj).pass (Sum.inr t)) (rel t))
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) T.obj)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) T.obj))) ℂ)
    (hT : ∀ t, MatrixPassNatural ((strandRecordCar Y N R' X E T.obj).pass (Sum.inr t)) (Q t) (emb t))
    (HL : StrandListCuts Y N Sw eI emb T.obj T.cut T.copyObj T.copyCoords κ Q)
    (hNat : CellNatural Y N R' X E T.cut) :
    StrandC2SL Y N R' X E Sw eI emb T.obj T.cut T.copyObj T.copyCoords T.copyPass := by
  kernel_exact strandC2SL_of_bundle_rel Y N R' X E Sw eI emb T.cut (by kernel_exact T.cut_actual) T.cut_idem
    T.copyObj T.copyCoords T.copyPass κ e' hL.copyCut_idem (by kernel_exact hL.copyCut_reads)
    (by kernel_exact hL.copyCut_absorbs) (by kernel_exact hL.copyAdj_transport) (by kernel_exact hL.copyAdj_pass)
    (by kernel_exact hL.copyFrame) rel hemb hRL hRM hRC hm hY Q hT (by kernel_exact HL) hNat

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
