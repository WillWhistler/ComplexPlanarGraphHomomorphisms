module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentSupportSum
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostOpenedLaws
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePasses
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The unit of the code of the centre is a bimodule map, and the supports at the bend datum (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

* `obimod_zWordUnit`: the realized unit of the code of the centre is an opened bimodule map when the unscaled unit of
  the host is natural for the passages of the extra words (the code of the centre has the unscaled unit of the host).
* `sum_centreSupp_bend_of_natural`: `sum_centreSupp_bend` with this unit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)


section BentSum

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws

include hO in
/-- **The realized unit of the code of the centre is an opened bimodule map** (Lemma 15.16): it is the realization
of the unscaled unit of the host, scaled. -/
theorem obimod_zWordUnit (hNu : CellNatural Y N R' X E (CellWordCode.uOf (wholeHostCode Y))) :
    (Rn).OBimod (RLaws) (cellHostUnit Y N R' X E hK hO (zWordCode Y)) :=
  obimod_cellHostUnit Y N R' X E hK hO (zWordCode Y) hNu

end BentSum

end SymPlGH.Evaluation.Odd.Record.RNatCell
