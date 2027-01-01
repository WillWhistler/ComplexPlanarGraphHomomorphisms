module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCast
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaders

/-!
# The letters of charge `±1` of the host word of the cell (Lemma 15.17)

Lemma 15.17.

The host word of the cell is the block `[Wᵛ, W, Wᵛ, W]` twice; its letters of charge `±1` are four copies of the pair
word of the fused letter of the shore `false` (`wireKept_hostBlocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

variable {period : ℕ}

variable (period) in
/-- **The letters of charge `±1` of the host word of the cell are four pair words of the shore `false`.** -/
theorem wireKept_hostBlocks :
    wireKept period ([true, false, true, false] ++ [true, false, true, false]) =
      chargedPair period 0 ++ (chargedPair period 0 ++ (chargedPair period 0 ++ chargedPair period 0)) :=
  rfl

end SymPlGH.Evaluation.Odd.Record
