module

public import SymPlGH.Problem.Record.RecordActiveColumns
public import SymPlGH.Problem.Record.RecordPaddingFrame

/-!
# Project compact witnesses to the measured active coordinates
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxRecDepth 2500
set_option autoImplicit false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured

variable {LabelSort : Type} {n d : ℕ} (sortBits : BitEncoding LabelSort) (fallback : Fin d)

local notation "Profile" => listBitEncoding (optionBitEncoding sortBits)
local notation "Tags" => listBitEncoding (finBitEncoding d)
local notation "Rows" => listBitEncoding Tags
local notation "Markers" => listBitEncoding unitBitEncoding
local notation "Frame" => recordFrameCodeBits d
private abbrev Indices := listBitEncoding natBitEncoding

variable (profile : Fin n → Option LabelSort)

local notation "Columns" => recordActiveColumns (List.ofFn profile)
local notation "Active" => Fin (Columns).length
local notation "In" => recordActiveColumnOrder profile
local notation "Expand" => inflateRecordActiveAssignment profile fallback

end SymPlGH.Record
