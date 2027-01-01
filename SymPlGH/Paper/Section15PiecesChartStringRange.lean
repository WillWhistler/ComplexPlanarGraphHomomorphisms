module

public import SymPlGH.Paper.Section15PiecesChartUncutInside

/-!
# Lemma 15.75 · The chart range as a submodule in split coordinates
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier lxfer Wc Z₀
set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc


set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" =>  stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lc" => letterChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pr" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sc" => stringChartCore M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uw" => unitVecW M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pa" => passBlockDW M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ap" => afterPassDW M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun n => strType q (doubledWord n)


set_option quotPrecheck false in
set_option hygiene false in
local notation "SU" => stringChartU M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Qs" => wordNumPass M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cw" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pd" => liftWordPassDW M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cs₀" => stringCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sr" => stringSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ss" => stringNumPass M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "VV" => fun n => liftL M xfer roots conj keep positive d hpc k (Zw n) → ℂ

set_option quotPrecheck false in
set_option hygiene false in
local notation "EK" => fun (e : Fin k → ℂ) (n : ℕ) => leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Tn) n) ((Tn) n) ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GU" => fun x e => leftCut M xfer roots conj keep positive d lxfer hpc R e (Pr x)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => liftChart (frobRegAlg R) (frobRefPass R (V₀)) B₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "CC" => R.carrierPass (V₀)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ku" => fun n j => SU n (Uw (Zw n) j)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => numRightString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "AD" => afterDoubled M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sch" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

/-- The chart image in the coordinates in which the first wire has been separated. -/
def chartSplitRange (e : Fin k → ℂ) (x : Cs.X pieceSort) (xs : List (Cs.X pieceSort)) :
    Submodule ℂ (Matrix ((Fin k × DW) × (Tn) xs.length) ((Fin k × DW) × (Tn) xs.length) ℂ) where
  carrier := {X | ∃ v, Sch e (x :: xs) v = X.submatrix (doubledSplit xs.length) (doubledSplit xs.length)}
  zero_mem' := by
    refine ⟨0, ?_⟩
    rw [chart_string_eq_uncut, map_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero]
    rfl
  add_mem' := by
    rintro A B ⟨v,hv⟩ ⟨w,hw⟩
    refine ⟨v + w, ?_⟩
    change _ = A.submatrix (doubledSplit xs.length) (doubledSplit xs.length) +
      B.submatrix (doubledSplit xs.length) (doubledSplit xs.length)
    rw [← hv, ← hw, chart_string_eq_uncut, chart_string_eq_uncut,
      chart_string_eq_uncut, map_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add]
  smul_mem' := by
    rintro r A ⟨v,hv⟩
    refine ⟨r • v, ?_⟩
    change _ = r • A.submatrix (doubledSplit xs.length) (doubledSplit xs.length)
    rw [← hv, chart_string_eq_uncut, chart_string_eq_uncut,
      map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]

/-- Form of the string chart with the uncut string projection on the right. -/
theorem chart_string_split (e : Fin k → ℂ) (xs : List (Cs.X pieceSort)) (v : (VV) xs.length) :
    Sch e xs v = ((EK) e xs.length * Ps xs) * SU xs.length v * Ps xs := by
  rw [chart_string_eq_uncut]
  simp only [Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps

