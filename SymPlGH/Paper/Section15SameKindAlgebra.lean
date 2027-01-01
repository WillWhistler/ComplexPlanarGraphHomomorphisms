module

public import SymPlGH.Paper.Section15Lemma1575PrintedT2eDefs
public import SymPlGH.Paper.Section15PiecesT3_1572StringL4Holds
public import SymPlGH.Paper.Section15PiecesChartArcPieces
public import SymPlGH.Paper.Section15BundlesNonempty
public import SymPlGH.Paper.Section15PiecesT2_1572TpLiftPassCore

/-!
# Lemma 15.75 (T2e): the maps of the lifts on a string form an algebra

* `stringLiftPassed_iff_liftPasses`: the passage of the lifts through an operator on the string, read as `LiftPasses`;
* `stringLiftOp_mul`, `stringLiftOp_pieceString`: products of maps of the lifts on a string are maps of the lifts,
  and the projection of a string of pieces is one;
* `span_stringLiftOp_mul`: the combinations of maps of the lifts on a string are closed under products.

Paper: Lemma 15.75 (T2e), *two spaces* and *closures in any order*.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DWn" => fun (n : ℕ) => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SLO" => StringLiftOp M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Nr" => numRightString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LA" => leftMulR (frobRegAlg R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cZ" Z:max => R.carrierPass (bundleJointCarrier lxfer Wc Z)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρS" Z:max n:max => bundlePassB M xfer roots conj keep positive d Z (doubledWord n)

/-- **The lift of every object of grade zero passes an operator on the string**, read as `LiftPasses` for the
passages of the bundle through the string. -/
theorem stringLiftPassed_iff_liftPasses (n : ℕ) (X : Matrix (Fin k × (DWn) n) (Fin k × (DWn) n) ℂ) :
    StringLiftPassed M xfer roots conj keep positive d lxfer hpc R n X ↔
      ∀ Z : LiftObj M xfer roots conj keep positive d hpc, LiftPasses (cZ Z) (ρS Z n) (ρS Z n) X :=
  Iff.rfl

/-- **Products of maps of the lifts on a string are maps of the lifts.** -/
theorem stringLiftOp_mul {n : ℕ} {X Y : Matrix (Fin k × (DWn) n) (Fin k × (DWn) n) ℂ} (hX : SLO n X) (hY : SLO n Y) :
    SLO n (X * Y) := by
  refine ⟨liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R hX.1 hY.1, fun z => ?_,
    fun z => ?_, fun Z => ?_⟩
  · rw [← Matrix.mul_assoc, hX.2.1 z, Matrix.mul_assoc, hY.2.1 z, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hY.2.2.1 z, ← Matrix.mul_assoc, hX.2.2.1 z, Matrix.mul_assoc]
  · exact LiftPasses.mul (R.carrierPass_unitary _).2 (hX.2.2.2 Z) (hY.2.2.2 Z)

/-- **The projection of a string of pieces is a map of the lifts on the string** (Lemma 15.75 (T2e), *two spaces*: a
realisable projection that commutes with the two actions is passed by the lifts). -/
theorem stringLiftOp_pieceString (O : OuterOpening (shoreFamily M)) (xs : List (Cs.X pieceSort)) :
    SLO xs.length (PS xs) := by
  have h := chart_arc_piece_proj M xfer roots conj keep positive d lxfer hpc hper R xs
  exact ⟨h.1, h.2.2.1, h.2.2.2, stringLiftPassed_holds M xfer roots conj keep positive d lxfer hpc hper R O
    ⟨Sum.inr (Sum.inl ()), partCFamily_bundle_nonempty M xfer roots conj keep positive d hpc _⟩ _ h⟩

/-- **The combinations of maps of the lifts on a string are closed under products.** -/
theorem span_stringLiftOp_mul {n : ℕ} {A B : Matrix (Fin k × (DWn) n) (Fin k × (DWn) n) ℂ}
    (hA : A ∈ Submodule.span ℂ {X | SLO n X}) (hB : B ∈ Submodule.span ℂ {X | SLO n X}) :
    A * B ∈ Submodule.span ℂ {X | SLO n X} := by
  induction hA using Submodule.span_induction with
  | mem X hX =>
    induction hB using Submodule.span_induction with
    | mem Y hY => exact Submodule.subset_span (stringLiftOp_mul M xfer roots conj keep positive d lxfer hpc hper R hX hY)
    | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
    | add Y Y' _ _ h h' => rw [Matrix.mul_add]; exact Submodule.add_mem _ h h'
    | smul c Y _ h => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c h
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add X X' _ _ h h' => rw [Matrix.add_mul]; exact Submodule.add_mem _ h h'
  | smul c X _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c h

end SymPlGH.Paper.Section15Steps
