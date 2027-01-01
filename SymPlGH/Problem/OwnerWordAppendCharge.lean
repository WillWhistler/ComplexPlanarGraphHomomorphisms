module

public import SymPlGH.Problem.OwnerWordAddresses
public import SymPlGH.Encoding.FinListUniformSize

/-!
# Charge only the newly allocated word and owner rows
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2550

namespace SymPlGH.Record

open SymPlGH

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)

private abbrev N := natBitEncoding
private abbrev Names := listBitEncoding N
private abbrev Occ := optionBitEncoding cornerAddressBits
local notation "Rows" => finitePiBitEncoding (fun _ : Fin cols => ownerCornerInstructionBits kindBits a w cols)
local notation "Bundles" => Fin cols → OwnerCornerInstruction Kind a w cols

end SymPlGH.Record
