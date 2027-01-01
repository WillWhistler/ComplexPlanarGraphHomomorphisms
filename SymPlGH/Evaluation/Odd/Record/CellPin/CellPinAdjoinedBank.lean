module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedFrameSplit
public import SymPlGH.Evaluation.Odd.Record.Wire.WireReaderCoaction
public import SymPlGH.Evaluation.Odd.Record.R.RNatCell
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The old tuple beside the pairs is a member onto every frame with pairs at the cell (Lemma 15.17 and Section 13)

The proof of Lemma 15.17 (`A` presented by all the old slots, one old pair for every factor that is a
bundle, their product of old slots being `K′`), Section 13.

* `cellAdjoinedTup_bank`: **at the cell, for new codes placed by ranges, the tuples of the old slots beside the points
  of `n` pairs are a member onto the frame with `n` pairs adjoined**, at the base frame data
  (`CodeRanges.adjoinedTup_symm_bank` at the extended family placed by ranges; the premise `hA` of `cellPin_raw_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.DbY

/-- **At the cell, the tuples of the old slots beside the points of `n` pairs are a member onto the frame with `n`
pairs adjoined**, for new codes placed by ranges (`CodeRanges.adjoinedTup_symm_bank` at `familyRanges`). -/
theorem cellAdjoinedTup_bank {N : FrobNewCodes S} (Np : N.Placement) (n : ℕ) :
    ofEquiv (adjoinedTupEquiv S.outer Y.O n).symm ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append ((DbY).frameShores Y.O.sort) ((DbY).pairsShores n)) ((DbY).frameShores (adjoinedSort S.outer Y.O n))
      (Fin.append ((DbY).frameCurrents Y.O.sort) ((DbY).pairsCurrents n))
      ((DbY).frameCurrents (adjoinedSort S.outer Y.O n))
      (orderedProductChart ((DbY).frameChart Y.O.sort) ((DbY).pairsChart n))
      ((DbY).frameChart (adjoinedSort S.outer Y.O n)) :=
  CodeRanges.adjoinedTup_symm_bank (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep) (DbY)
    (Np.familyRanges_full Y.xfer Y.roots C Y.conj Y.keep) (fun h => local_adjoint C Y.conj Y.keep h)
    (local_emptyWire Y.xfer S.charts Y.roots C Y.conj Y.keep)
    (fun s => by
      rw [Np.familyRanges_codeChart_inl]
      exact outerCode_wire Y.xfer S.charts s) Y.O n

end RNatCell

end SymPlGH.Evaluation.Odd.Record
