module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCoherence
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pinned reading of a right action on the record words of the cell, through the split of the juxtaposed word
Lemmas 15.17 and 13.19

See Lemmas 15.17 and 13.19.

For record words `v = cellWord U`, `h = cellWord U'` and `v ++ h = cellWord (U ⊗ U')`, the coordinates of the
juxtaposed record word, read on the base word of `U ⊗ U'`, are the pairs of coordinates of `v` and `h` read on the base
words of `U` and `U'`, through the split `appendEquiv` and the coordinates of the base word of the tensor product
(`cellWordEquiv_cast_append`). Hence the pinned reading at `s` of a map `g : U ⊗ U' → U`, renumbered on the record
words, is the reading with the columns split, renumbered by the coordinates of `v` and by the split of `v ++ h`
followed by the coordinates of `v` and `h` (`pinRead_submatrix_cast_append`): the form in which
`Fine.summed_law_reindex` carries the summed law at the pins from the cell to the record charts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Even.Record
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw

/-- **The coordinates of a juxtaposed record word along identifications with record words of the cell** (Lemma 13.19):
read on the base word of `U ⊗ U'`, they are the pairs of the coordinates of the two record words read on the base words
of `U` and `U'`. -/
theorem cellWordEquiv_cast_append {U U' : Detectors.Alpha.AWords (LObjY)} {v h : List (Fin (Rn).letters)}
    (hv : v = cellWord Y N R' X E U) (hh : h = cellWord Y N R' X E U') (hu : v ++ h = cellWord Y N R' X E (U ⊗ U')) :
    (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hu)).trans (cellWordEquiv Y N R' X E (U ⊗ U')) =
      (RecordDatum.appendIdx ((Equiv.cast (congrArg (WordIdx (Rn).letterDim) hv)).trans (cellWordEquiv Y N R' X E U))
        ((Equiv.cast (congrArg (WordIdx (Rn).letterDim) hh)).trans (cellWordEquiv Y N R' X E U'))).trans
        (cellAppendEquiv Y U U').symm := by
  subst hv hh
  have e := appendIdx_cellWordEquiv Y N R' X E U U'
  refine Eq.trans ?_ e.symm
  rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
