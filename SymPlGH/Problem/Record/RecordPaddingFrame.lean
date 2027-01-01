module

public import SymPlGH.Problem.Record.RecordTypedProfileFrame

/-!
# Fix unused slots in the common record assignment and frame
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxRecDepth 2350
set_option autoImplicit false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP (zip_ofFn_pair)
open scoped Classical

variable {LabelSort : Type} {d n : ℕ} (sortBits : BitEncoding LabelSort) (fallback : Fin d)

local notation "Profile" => listBitEncoding (optionBitEncoding sortBits)
local notation "Word" => listBitEncoding (finBitEncoding d)
local notation "Words" => listBitEncoding Word
local notation "Markers" => listBitEncoding unitBitEncoding
local notation "Frame" => recordFrameCodeBits d

end SymPlGH.Record
