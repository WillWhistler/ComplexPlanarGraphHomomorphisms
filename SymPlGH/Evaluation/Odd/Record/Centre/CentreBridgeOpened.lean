module

public import SymPlGH.Evaluation.Odd.Codes.CentreBridgeNatural
public import SymPlGH.Evaluation.Odd.Record.CompReaderParts
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedRankedReaders
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPositionNatural

/-!
# The centre bridge of the composite head pieces from the position map (Lemma 15.17)

See Section 15.

The comparison code acts on the pair of a fused letter by the passed partition of the actions of its points
(`Θ_x = Σ_y Q_y (S_(y, x) ⊗ 1)`, `Σ_y Q_y = 1`), and the centre by an action `B` on the first letter beside the
identity. A map `M` of the code of the centre into the comparison code (the position map read in the codes),
natural for the passages through the first letter, with the centre passage read on its image the action `B`, gives the
bridge `ρ_Z(z) = Σ_h χ_(π h)(z) ρ_J(h)` of `RNatCell.composite_countsAt_heads_of_positions` with the points
`π j h = ⟨j, h⟩` and the characters the entries of `M` (`centreBridge_of_posMap`); with `Mᴴ` natural for the
passages through the pair and orthogonal carried fibres of the comparison code, the carried form `hposC` with
`χ^C = conj χ` (`centreBridgeC_of_posMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word
open ComplexRecordData (carriedFibre)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}

section HalfPasses

/-- **The adjoint of a map natural for the half-passages is natural, backwards, for the passages through the pair**
(the passages are unitary). -/
theorem openedNewCodes_pair_natural_adjoint {s t : RNatSort} {M : Matrix (Dt t).code.H (Dt s).code.H ℂ}
    (hV : ∀ m, MatrixPassNatural ((Dt s).passV m) ((Dt t).passV m) M)
    (hW : ∀ m, MatrixPassNatural ((Dt s).passW m) ((Dt t).passW m) M) (j : Fin 2) :
    MatrixPassNatural ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inr t))
      ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inr s)) Mᴴ :=
  (openedNewCodes_pair_natural Dt L hV hW j).adjoint
    (((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).laws (Sum.inr s)).coiso)
    (((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).laws (Sum.inr t)).iso)

end HalfPasses

end SymPlGH.Evaluation.Odd.Record
