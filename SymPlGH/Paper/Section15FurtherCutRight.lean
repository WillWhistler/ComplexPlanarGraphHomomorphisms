module

public import SymPlGH.Paper.Section15Lemma1571ClosedSelector
public import SymPlGH.Paper.Section15FurtherCutCarry

/-!
# A realisable selector at the right endpoint

The passage identifies the two actions of the selector. Taking the partial
trace after that passage realises its restriction to the right support.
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

section Family

open SymPlGH.Evaluation.Odd.Codes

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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) (hper : 2 < period)

local notation "DW" => strType q [false, true]
local notation "DR" => DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
local notation "cN" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R
local notation "NL" => numLeft M xfer roots conj keep positive d lxfer hpc R
local notation "NR" => numRight M xfer roots conj keep positive d lxfer hpc R
local notation "RE" => rightEndProj M xfer roots conj keep positive d lxfer hpc R

/-- A central selector natural for the doubled passage acts on the right.
Its restriction to the right end is realisable and gives the same cut. -/
theorem piece_selector_right (x : Cs.X pieceSort)
    (T : Matrix (Fin k × DW) (Fin k × DW) ℂ) (g : Fin k → ℂ)
    (hreal : DR T)
    (hgc : leftMulR (frobRegAlg R) g = rightMulR (frobRegAlg R) g)
    (hpass : MatrixPassNatural (cN) (cN) (leftMulR (frobRegAlg R) g))
    (hsel : T = NL g * GG x) {r : ℂ} (hr : r ≠ 0)
    (hL : Codes.ptrL (cN * GG x * (cN)ᴴ) = r • leftMulR (frobRegAlg R) (RE (GG x))) :
    T = NR g * GG x ∧
    NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (leftMulR (frobRegAlg R) (regAlgProd (frobRegAlg R) g (RE (GG x)))) ∧
    T = NR (regAlgProd (frobRegAlg R) g (RE (GG x))) * GG x := by
  have hp : cN * NL g = ((1 : Matrix DW DW ℂ) ⊗ₖ leftMulR (frobRegAlg R) g) * cN := hpass
  have hright : T = NR g * GG x := by
    rw [hsel, numRight_eq_carrierConj, ← hgc, Matrix.mul_assoc (cN)ᴴ, ← hp,
      ← Matrix.mul_assoc (cN)ᴴ, (R.carrierPass_unitary _).1, Matrix.one_mul]
  refine ⟨hright, ?_, ?_⟩
  · have hptr := partialTraceLNum_carry_realisable M xfer roots conj keep positive d lxfer hpc hper R hreal
    have heq : r⁻¹ • Codes.ptrL (cN * T * (cN)ᴴ) =
        leftMulR (frobRegAlg R) (regAlgProd (frobRegAlg R) g (RE (GG x))) := by
      rw [hsel, ← Matrix.mul_assoc (cN), hp, Matrix.mul_assoc _ (cN), Matrix.mul_assoc,
        ptrL_oneKron_mul, hL, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr, one_smul,
        leftMulR_regAlgProd _ (frobRegAlg_assoc R)]
    rw [← heq]
    exact numberingRealisable_smul M xfer roots conj keep positive d lxfer hpc hper R hptr (inv_ne_zero hr)
  · have hs := rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GG x)
    have hfix : GG x * NR (RE (GG x)) = GG x := hs.2.1
    rw [← regAlgProd_comm_of_central hs.1.1, numRight_prod, Matrix.mul_assoc,
      ← pieceProj_numRight_comm, hfix]
    exact hright

end Family

end SymPlGH.Paper.Section15Steps
