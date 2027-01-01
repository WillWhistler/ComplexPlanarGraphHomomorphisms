module

public import SymPlGH.Problem.Checkerboard.CheckerboardDegreeTwoWordOwner

/-!
# Preserve the live word and coefficient reads at the degree-two splice
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2600

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  {Kind Binding : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind) (bindingBits : BitEncoding Binding)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (letter : Program (Binding × ℕ × (ℕ × Bool)) (Fin cols → Kind × (Fin a → Option CornerAddress))
    (prodBitEncoding bindingBits (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)))
    (finitePiBitEncoding (fun _ : Fin cols => prodBitEncoding kindBits
      (finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits)))))
  (route : Program (ℕ × Bool) (WordBlockRoute cols) (prodBitEncoding natBitEncoding boolBitEncoding)
    (wordBlockRouteBits cols))

local notation "Strip" => addressedWordStripRosterProgram kindBits bindingBits kinds ports letter route
local notation "Append" => appendCompiledWordOwnerTapeProgram kindBits bindingBits kinds ports letter route
local notation "Core" => CheckerboardReplayState G k
local notation "Owners" => NumberedWordReplayOwners Binding Kind a w cols

end SymPlGH.Record
