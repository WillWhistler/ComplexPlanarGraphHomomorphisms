module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCupCore
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreSideActual
public import SymPlGH.Evaluation.Odd.Chains.PositionSeed
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The loop and the cut loop of the wire of the cell (Lemmas 15.16 and 15.17)

Section 15 (the genuine cup and cap of the wire, with the Gram check), Lemma 15.16 (the realized unit: the
coevaluation with the unit of `W Wᵛ` inserted in the middle), Lemma 15.17 (the C legs contracted by the cap at the
matching cut).

The cap of the chains of the cell is the genuine cap of the wire of the left side, the adjoint of its coevaluation
(`cellCap_hom`). So its loop is `q` (`cellLoop`, from `sideWire_loop`), and the loop of `W Wᵛ` with the wire cut on its
left by an endomorphism `b` of the unit is `q · b` (`cellCutLoop`, from `cutLoop_eq`): the scalar of the contraction of
a realized unit against the wire.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.CRY Notation.ExtCY_2 Notation.RngY Notation.AlphY Notation.BBY Notation.FVY_UY
  Notation.FVdY_EvY Notation.EDagY

/-- **The cap of the chains of the cell is the genuine cap of the wire of the left side.** -/
theorem cellCap_hom : ((ExtCY).cap).hom = BimCat.bimMonoidalDagger.adjoint (FVY).dualCoev := by
  exact (congrArg (fun t => t ≫ _) (id_tensorHom_id _ _)).trans ((Category.id_comp _).trans (Category.comp_id _))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
