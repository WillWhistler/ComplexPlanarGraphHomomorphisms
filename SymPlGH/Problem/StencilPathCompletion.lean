module

public import SymPlGH.Problem.StencilPathCompiler

/-!
# Completions and messages of a stencil path

A completion of a path chooses one local symbol at the initial leaf
and one at each stencil. Both the postorder word and the numeric
message read those symbols in the original path order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

variable {K Local Tag : Type} [Field K] {width : ℕ}

/-- An entry instruction of a stencil path. -/
abbrev StencilPathInstruction (Local Tag : Type) := FixedRecordEntryInstruction Local Unit Tag Unit

/-- The chosen stencil tags and symbols, in numeric path order. -/
def stencilPathChoices (rows : List (AddressedFaceStencil Tag)) (values : Fin rows.length → Local) :
    List (Tag × Local) :=
  List.ofFn (fun i => (rows[i].1, values i))

local notation "Tree" => FixedRecordTree Local Unit Tag Unit
local notation "Array" => Fin width → K
local notation "Step" => fun (tables : FixedRecordTables K Local Unit Tag Unit width)
    (message : Fin width → K) (chosen : Tag × Local) =>
      FixedRecordTables.unaryMap tables (Prod.fst chosen) (Prod.snd chosen) message
local notation "Instruction" => fun (chosen : Tag × Local) => (Sum.inr (Sum.inl chosen) : StencilPathInstruction Local Tag)

variable (tables : FixedRecordTables K Local Unit Tag Unit width) (choices : List Local)

variable {seed : List Local} (rows : List (AddressedFaceStencil Tag))

end SymPlGH.Record
