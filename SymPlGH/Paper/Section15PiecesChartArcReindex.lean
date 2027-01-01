module

public import SymPlGH.Paper.Section15PiecesT2_1572CalcProd

/-!
# Relabelling the two carriers of a realisable numbered map

Identifications with the same blocks give maps of carriers. Their lifts
compose on either side of the original map.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LNR" => LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R

variable {Y Y₀ Y' Y₀' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y₀] [DecidableEq Y₀] [Fintype Y'] [DecidableEq Y']
  [Fintype Y₀'] [DecidableEq Y₀']

include conj keep in
/-- Reading a realisable map of lifts through identifications of carriers
with the same blocks preserves realisability when both wires can be relabelled. -/
theorem liftNumberingRealisable_reindex {V : (Fp).Carrier Y} {V₀ : (Fp).Carrier Y₀} {V' : (Fp).Carrier Y'}
    {V₀' : (Fp).Carrier Y₀'} {W : WordChart (FramedCyclicPresentation.localPalette D period) Y}
    {W₀ : WordChart (FramedCyclicPresentation.localPalette D period) Y₀}
    {W' : WordChart (FramedCyclicPresentation.localPalette D period) Y'}
    {W₀' : WordChart (FramedCyclicPresentation.localPalette D period) Y₀'} {e : Y₀ ≃ Y} {e' : Y₀' ≃ Y'}
    (hV : SameBlocks V₀ V e) (hV' : SameBlocks V₀' V' e') (hW : W₀.Realisable W (coordRelabel e.symm))
    (hW' : W'.Realisable W₀' (coordRelabel e')) {T : Matrix (Fin k × Y') (Fin k × Y) ℂ} (hT : LNR V V' W W' T) :
    LNR V₀ V₀' W₀ W₀' (T.submatrix ((Equiv.refl (Fin k)).prodCongr e') ((Equiv.refl (Fin k)).prodCongr e)) := by
  have hi : FrobCodeFamily.Carrier.Hom V₀ V (coordRelabel e.symm) :=
    frobHom_submatrix (SameBlocks.refl V₀) hV.symm (frobHom_one V₀)
  have ho : FrobCodeFamily.Carrier.Hom V' V₀' (coordRelabel e') :=
    frobHom_submatrix (SameBlocks.refl V') hV' (frobHom_one V')
  have h₁ := liftNumberingRealisable_one_kron_hom M xfer roots conj keep positive d lxfer hpc hper R hi hW
  have h₂ := liftNumberingRealisable_one_kron_hom M xfer roots conj keep positive d lxfer hpc hper R ho hW'
  rw [one_kron_coordRelabel] at h₁ h₂
  rw [submatrix_eq_coordRelabel T]
  exact liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R
    (liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R h₂ hT) h₁

end SymPlGH.Paper.Section15Steps
