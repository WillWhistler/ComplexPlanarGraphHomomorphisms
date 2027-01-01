module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealize
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMidActProduct
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedWireTurn
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The coordinates of the pair word `Wᵛ W` of the cell as those of the wire word (Lemmas 15.17 and 13.19)

Lemma 15.17 (the base change), Lemmas 13.19 and 15.17.

The record word of the pair word `Wᵛ ⊗ W` of the cell is the wire word `[wireDual, wire]`, and the identification of
its coordinates with those of the base word (`cellWordEquiv`), split into the two letters (`cellAppendEquiv`), is the
pair of the coordinates of the letters of the cell: `(v, w) ↦ (Cv⁻¹ (eV v), Cw⁻¹ (eW w))` with `Cv`, `Cw` the
coordinates of the letters at the datum with the wire (`RNatCell.cellPairWord_symm_apply`). Read on pairs of
coordinates it is the pair `(eV v, eW w)` of the coordinates of the two letters of the cell
(`RNatCell.wirePairEquiv_cellPairWord`), the renumbering under which the reading of a fused letter on the wire word is
read on the pair word of the cell.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

local notation "YB" => baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer))

open scoped Notation.CBaseY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
