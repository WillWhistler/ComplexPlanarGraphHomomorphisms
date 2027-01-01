module

public import SymPlGH.Paper.Section15PiecesChartPiece1572

/-!
# The unnumbered chart action is a map of carriers

The block equation for passing through a reader is the intertwining
equation for the whole action with the two input passages taken successively.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

/-- Naturality of the slices makes the action a map of carriers. -/
theorem carrierHom_of_passReaderNatural {σ : Type} [Fintype σ] [DecidableEq σ]
    {F : FrobCodeFamily σ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (U : F.Carrier X) (V : F.Carrier Y) (ρ : Matrix Y (X × Y) ℂ)
    (hn : ∀ s, SymPlGH.Even.Record.PassReaderNatural (V.pass s) (U.pass s) (placeSlice ρ)) :
    FrobCodeFamily.Carrier.Hom (U.tensor V) V ρ := by
  intro s a c
  rw [FrobCodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Matrix.mul_sum]
  ext y ⟨x, w⟩
  change (passageBlock (V.pass s) a c * placeSlice ρ x) y w = _
  rw [hn s a c x]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum, placeSlice,
    Matrix.submatrix_apply, id]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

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

/-- The chart action intertwines every code passage of the joint family. -/
theorem chartAction_isHom :
    FrobCodeFamily.Carrier.Hom
      ((bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)
        (zeroAlgPairBundle M xfer roots conj keep positive d hpc)).tensor
        (doubledCarrier M xfer roots conj keep positive d lxfer hpc))
      (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
      (chartAction M xfer roots conj keep positive d hpc) :=
  carrierHom_of_passReaderNatural _ _ _ (chartSlices_natural M xfer roots conj keep positive d lxfer hpc)

end SymPlGH.Paper.Section15Steps
