module

public import SymPlGH.Problem.Record.RecordActiveValue
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Compile one record entry and frame on the same active columns
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 2700

namespace SymPlGH.Record

open SymPlGH SymPlGH.Problem.CaiChen SymPlGH.Complexity.Structured
open scoped Classical BigOperators

variable {Context Cell LabelSort : Type} {n d : ℕ} (bits : BitEncoding Context)
  (cellBits : BitEncoding Cell) (sortBits : BitEncoding LabelSort) (fallback : Fin d)

local notation "Profile" => listBitEncoding (optionBitEncoding sortBits)
local notation "Tags" => listBitEncoding (finBitEncoding d)
local notation "Query" => prodBitEncoding bits Tags
local notation "CellBits" => optionBitEncoding cellBits
local notation "Frame" => recordFrameCodeBits d

variable (profile : Program Context (List (Option LabelSort)) bits (listBitEncoding (optionBitEncoding sortBits)))
  (entry : Program (Context × List (Fin d)) (Option Cell) (prodBitEncoding bits (listBitEncoding (finBitEncoding d)))
    (optionBitEncoding cellBits))
  (frame : Program Context (RecordFrameCode d) bits (recordFrameCodeBits d))

variable (p : Fin n → Option LabelSort)

local notation "Count" => (recordActiveColumns (List.ofFn p)).length
local notation "Expand" => inflateRecordActiveAssignment p fallback

end SymPlGH.Record
