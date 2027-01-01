module

public import SymPlGH.Paper.Section15BundlesGradeCharacter
public import SymPlGH.Paper.Section15BundlesActionsNatural

/-!
# Lemma 15.17(a) at the seven-wire family: the labels of `J` and of the grades act by projections

At the family of Lemma 15.67 (`partCFamily`, with the coarse label wires), with one numbering of the whole family
adjoined (every coordinates `Cs` and resolution `R` of the regular frame), for a dagger action `ρ_J` of the bundle of
`J` on a carrier of the family, natural for the passages of every code of the family through the carrier: the labels
of `J` act by orthogonal projections that add up to `1` and commute with the two actions of `𝒩`, and so do the labels
of the grades of each side, acting through `ρ_J` read through the lift of evaluation at the neutral label followed by
the unit of `J` (`partC_labels_project`).

Paper: Lemma 15.17(a); Lemma 15.68.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (PassReaderNatural)
open SymPlGH.Paper.Section15 (LabelProjections labelProjections_of)
open scoped Matrix Kronecker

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

/-- **Lemma 15.17(a), the labels of `J` and of the grades act by projections** at the seven-wire family: for a dagger
action `ρ_J` of the bundle of `J` on a carrier `V` of the family, natural for the passages of every code of the family
through `V`, at every numbering of the family the labels of `J`, and those of the grades of each side acting through
`ρ_J` read through the lift of `u_J χ₀`, act on `V` by orthogonal projections that add up to `1` and commute with the
two actions of `𝒩` (`LabelProjections`). -/
theorem partC_labels_project (lxfer : LocalToFine D period M.X hl hr) {Y : Type} [Fintype Y] [DecidableEq Y]
    (V : (Fp).Carrier Y)
    {ρJ : Matrix Y ((pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H × Y) ℂ}
    (hJ : (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.PlaceAction ρJ)
    (natJ : ∀ t, PassReaderNatural (V.pass t) ((Fp).T t (Sum.inr (Sum.inr (Sum.inr true)))) (placeSlice ρJ))
    (Cs : (Fp).Coords) {k : ℕ} (R : Cs.FrameResolution k) :
    LabelProjections R (Sum.inr (Sum.inr (Sum.inr true))) ρJ V ∧
      ∀ b : Bool, LabelProjections R (Sum.inr (Sum.inl b))
        (actionThrough (K := (gradeLabelWithProduct M xfer roots conj keep positive d hpc b).code)
          (K' := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code)
          (gradeJLift M xfer roots conj keep positive d hpc b) ρJ) V :=
  ⟨labelProjections_of (s := Sum.inr (Sum.inr (Sum.inr true))) R hJ V natJ, fun b =>
    labelProjections_of (s := Sum.inr (Sum.inl b)) R
    (gradeJLift_placeAction M xfer roots conj keep positive d hpc b hJ) V
    (joint_actionThrough_natural M xfer roots conj keep positive d lxfer
      (partCFamily M xfer roots conj keep positive d hpc) (Sum.inl b) (Sum.inr (Sum.inr true))
      (gradeMap_F0 M xfer roots conj keep positive d hpc b (pairLoopsWithProduct M xfer roots conj keep positive d hpc true))
      (gradeJLift M xfer roots conj keep positive d hpc b) (gradeJLift_isLift M xfer roots conj keep positive d hpc b)
      V natJ)⟩

end SymPlGH.Paper.Section15Steps
