module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsSliceRHS
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPointActionOne
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The slices of the action of the comparison code by the legs of a chart on the second fused letter
(Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

On the second fused letter the action of the comparison code by the legs of a chart is the action on `Wᵛ W` read
along the unitary `u` of the source (`openedActOne`). So the slice at a point `z` of the code of the action by the
legs of an actual chart `χ` scaled by `c` is the passed partition
`Σ_y (Σ_x emb(x, y) c u† (Σ_s Act_(s, x₂) (B_(x₁, s)† ⊗ 1)) u) (S_(y, z) ⊗ 1)` with `S` the passage of the code
through the first letter of the second pair (`RNatCell.placeSlice_legsPointAction_one`): the slice at the first fused
letter conjugated by the source in each term.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY

variable {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)

/-- **The slice of the action of the comparison code by the legs of a chart on the second fused letter**
(Lemmas 15.16 and 15.17). -/
theorem placeSlice_legsPointAction_one {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y)
    (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y (H ⊗ H)) (c : ℂ) (hχ : χ.hom ∈ (EActY).actual)
    (z : (Dt (RNatSort.comp 1)).code.H) :
    placeSlice (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt χ hw j x) 1) z =
      ∑ y, (∑ x, (Dt (RNatSort.comp 1)).emb x y • (c • ((pairOneSrc (period := period) D)ᴴ * (∑ s,
        cellMidAct Y (cellLegR Y χ) (cellLegL Y χ) (s, (cast (congrArg (openedIdx S) (hw 1)) x).2) *
          ((cellWvPinBlock Y (cast (congrArg (openedIdx S) (hw 1)) x).1 s)ᴴ ⊗ₖ
            (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))) * pairOneSrc (period := period) D))) *
        (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass
          (Sum.inr (RNatSort.comp 1))) y z ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) := by
  show refPassedPartition _ id (middleAction (Dt (RNatSort.comp 1)).emb _) z = _
  unfold refPassedPartition middleAction
  refine Finset.sum_congr rfl fun y _ => ?_
  refine congrArg (· * _) ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  refine congrArg (HSMul.hSMul _) ?_
  show c • (if (1 : Fin 2) = 0 then _ else _) = _
  simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, openedActOne]
  rw [cellPinAct_apply Y (cellLegR_actual Y hχ) (cellLegL_actual Y hχ)]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
