module

public import SymPlGH.Problem.Record.RecordActiveFrame
public import SymPlGH.Problem.CaiChen.CaiChenClosedRecordFamily

/-!
# Value and native membership on the active record coordinates
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option autoImplicit false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Problem.CaiChen
open scoped Classical BigOperators

variable {LabelSort : Type} {n d : ℕ} (p : Fin n → Option LabelSort) (fallback : Fin d)

local notation "Columns" => recordActiveColumns (List.ofFn p)
local notation "Active" => Fin (Columns).length
local notation "FullTags" => Fin n → Fin d
local notation "ActiveTags" => Active → Fin d
local notation "In" => recordActiveColumnOrder p
local notation "Expand" => inflateRecordActiveAssignment p fallback

end SymPlGH.Record
