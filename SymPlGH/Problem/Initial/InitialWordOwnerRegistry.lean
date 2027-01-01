module

public import SymPlGH.Problem.OwnerWordAddresses

/-!
# Original word handles are the original owner seats
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)

local notation "Bundle" => Fin cols → OwnerCornerInstruction Kind a w cols
local notation "BundleBits" => finitePiBitEncoding (fun _ : Fin cols => ownerCornerInstructionBits kindBits a w cols)
local notation "Rows" => listBitEncoding BundleBits

/-- If all child addresses of a row lie below the length of a prefix, binding the row against the
    full list or the prefix gives the same result. -/
theorem bindWordOwnerAddresses_of_prefix {old full : List ℕ}
    (kept : old <+: full) (row : OwnerCornerInstruction Kind a w cols)
    (addresses : ∀ port child, row.2 port = some child → child.1 < old.length) :
    bindWordOwnerAddresses full row = bindWordOwnerAddresses old row := by
  obtain ⟨added,rfl⟩ := kept
  apply Prod.ext
  · rfl
  · funext port
    change ((row.2 port).bind (fun child => (old ++ added)[child.1]?.map (fun i => (i,child.2)))) =
      ((row.2 port).bind (fun child => old[child.1]?.map (fun i => (i,child.2))))
    cases atPort : row.2 port with
    | none => rfl
    | some child =>
      simp only [Option.bind_some,List.getElem?_append_left (addresses port child atPort)]

end SymPlGH.Record
