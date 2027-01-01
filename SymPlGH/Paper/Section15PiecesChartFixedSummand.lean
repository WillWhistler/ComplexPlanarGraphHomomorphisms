module

public import SymPlGH.Paper.Section15PiecesT2_1572T2cPass
public import SymPlGH.Paper.Section15PiecesChartFixedPass

/-!
# The numbered summands and the product identification pass the doubled wire

The passage of a lifted summand through the doubled wire is the naturality
equation for the passage preceded by the numbering. The identification
of the product and its adjoint are natural by the product rule for bundles.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (PassReaderNatural)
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Vc" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

local notation "Pa" => bundlePassB M xfer roots conj keep positive d (BA) [false, true]
local notation "Pz" => bundlePassB M xfer roots conj keep positive d (Z₀) [false, true]
local notation "CP" => R.carrierPass (Vc)
local notation "JU" => zeroAlgU M xfer roots conj keep positive d hpc

/-- The summand projection is natural for the passage of the numbering and the bundle. -/
theorem chart_fixed_summand (i : Cs.X centreSortJ) :
    MatrixPassNatural (successiveCablePassage CP Pa) (successiveCablePassage CP Pa)
      (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i) := by
  have hu := R.carrierPass_unitary (Vc)
  exact (chart_fixed_iff CP hu.1 hu.2 Pa _).mpr
    (liftDoubledPass_zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i)

/-- The identification of the pair bundle is natural for the doubled wire. -/
private theorem chart_juxt_natural : MatrixPassNatural Pz (successiveCablePassage Pa Pa) JU := by
  have hu := bundlePassB_juxt M xfer roots conj keep positive d (BA) (BA)
    (zeroAlgU_spec M xfer roots conj keep positive d hpc) [false, true]
  rw [successivePass_eq_cable] at hu
  exact hu.symm

/-- Naturality of the product identification beside the numbering. -/
theorem chart_fixed_juxt :
    MatrixPassNatural (successiveCablePassage CP Pz)
      (successiveCablePassage CP (successiveCablePassage Pa Pa))
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ JU) :=
  (MatrixPassNatural.one CP).kronecker (chart_juxt_natural M xfer roots conj keep positive d hpc)

/-- The adjoint identification is natural in the opposite direction. -/
theorem chart_fixed_juxt_adj :
    MatrixPassNatural (successiveCablePassage CP (successiveCablePassage Pa Pa))
      (successiveCablePassage CP Pz)
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ JUᴴ) := by
  have hz := bundlePassB_unitary M xfer roots conj keep positive d (Z₀) [false, true]
  have ha := bundlePassB_unitary M xfer roots conj keep positive d (BA) [false, true]
  have hp := successiveCablePassage_unitary Pa Pa ha.1 ha.2 ha.1 ha.2
  exact (MatrixPassNatural.one CP).kronecker
    ((chart_juxt_natural M xfer roots conj keep positive d hpc).adjoint hz.2 hp.1)

/-- The same equation with the adjoint taken on the entire matrix of the lift. -/
theorem chart_fixed_juxt_star :
    MatrixPassNatural (successiveCablePassage CP (successiveCablePassage Pa Pa))
      (successiveCablePassage CP Pz)
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ JU)ᴴ := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  exact chart_fixed_juxt_adj M xfer roots conj keep positive d lxfer hpc R

end SymPlGH.Paper.Section15Steps
