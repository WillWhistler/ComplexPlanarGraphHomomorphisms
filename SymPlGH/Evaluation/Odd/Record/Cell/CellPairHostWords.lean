module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockPasses
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWordRead
public import SymPlGH.Evaluation.Odd.Record.HostWordKept
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pair word and the host word of the cell as record words (Lemma 15.17)

Lemma 15.17.

On the fused datum with the bent wire, the pair word `[d, dᵛ]` of the dual wire letter `d = Wᵛ` is the record word
`[Wᵛ, W]` of the word `Wᵛ ⊗ W` of the cell (`ResolvedChargedData.fusedBend_pairWord`, `RNatCell.cellWord_pairWires`),
and the host word `[d, dᵛ]` four times is the record word of the two blocks `B_true ⊗ B_false`
(`ResolvedChargedData.fusedBend_hostWord`, `RNatCell.cellWord_hostBlocks`), whose letters of charge `±1` are four pair
words of the shore `false` (`RNatCell.wireKept_rword_hostBlocks`).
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

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

open scoped Notation.AlphY Notation.cw Notation.Rj

set_option hygiene false in
local notation "wJ" => (RecordDatum.wire (R := X.fusedDatum E) : Fin (Rj).letters)

set_option hygiene false in
local notation "dJ" => ((Rj).dual wJ : Fin (Rj).letters)

/-- **The pair word of the dual wire letter is `[Wᵛ, W]`** on the fused datum with the bent wire. -/
theorem fusedBend_pairWord : ([dJ, (Rj).dual dJ] : List (Fin (Rj).letters)) = [cw true, cw false] := rfl

/-- **The host word of four pairs of the dual wire letter is the block `[Wᵛ, W, Wᵛ, W]` twice.** -/
theorem fusedBend_hostWord :
    ([dJ, (Rj).dual dJ, dJ, (Rj).dual dJ, dJ, (Rj).dual dJ, dJ, (Rj).dual dJ] : List (Fin (Rj).letters)) =
      ([true, false, true, false] ++ [true, false, true, false]).map (cw) := rfl

/-- **The host word of four pairs of the dual wire letter is four wire pairs `[Wᵛ, W]`** of the bend datum. -/
theorem fusedBend_hostWord_pairs :
    ([dJ, (Rj).dual dJ, dJ, (Rj).dual dJ, dJ, (Rj).dual dJ, dJ, (Rj).dual dJ] : List (Fin (Rj).letters)) =
      ([RecordDatum.wireDual, RecordDatum.wire] ++ ([RecordDatum.wireDual, RecordDatum.wire] ++
        ([RecordDatum.wireDual, RecordDatum.wire] ++ [RecordDatum.wireDual, RecordDatum.wire])) :
          List (Fin (X.bendWireDatum E false).letters)) := rfl

/-- **The record word of `Wᵛ ⊗ W` is `[Wᵛ, W]`.** -/
theorem cellWord_pairWires :
    cellWord Y N R' X E (wireListWord Y [true] ⊗ wireListWord Y [false]) = [cw true, cw false] := rfl

/-- **The realization list of the two blocks of the host** is the block `[Wᵛ, W, Wᵛ, W]` twice. -/
theorem rword_hostBlocks :
    (AlphY).rword (blockWord Y true ⊗ blockWord Y false) = [true, false, true, false] ++ [true, false, true, false] :=
  congrArg₂ (· ++ ·) (blockWord_rword Y true) (blockWord_rword Y false)

/-- **The record word of the two blocks of the host** is the block `[Wᵛ, W, Wᵛ, W]` twice. -/
theorem cellWord_hostBlocks :
    cellWord Y N R' X E (blockWord Y true ⊗ blockWord Y false) =
      ([true, false, true, false] ++ [true, false, true, false]).map (cw) :=
  congrArg (List.map (cw)) (rword_hostBlocks Y)

/-- **The letters of charge `±1` of the two blocks of the host are four pair words of the shore `false`.** -/
theorem wireKept_rword_hostBlocks :
    chargedPair period 0 ++ (chargedPair period 0 ++ (chargedPair period 0 ++ chargedPair period 0)) =
      wireKept period ((AlphY).rword (blockWord Y true ⊗ blockWord Y false)) :=
  (wireKept_hostBlocks period).symm.trans (congrArg (wireKept period) (rword_hostBlocks Y).symm)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
