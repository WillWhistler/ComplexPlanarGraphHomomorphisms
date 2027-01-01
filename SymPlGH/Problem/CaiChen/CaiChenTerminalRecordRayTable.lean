module

public import SymPlGH.Problem.CaiChen.CaiChenEntryRayTable
public import SymPlGH.Problem.CaiChen.CaiChenTerminalRecordRows
public import SymPlGH.Problem.PaperBOAlgorithm

/-!
# Terminal ray representatives of a record

The complete-assignment support witness is projected before the
search. At the terminal split all needed values are paid original
entry queries at one additional colour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity.Structured PlanarCounting.Statement

variable {Context : Type} {d : ℕ}
variable (F : ExactFieldPresentation) (contextBits : BitEncoding Context)
variable (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
variable (entry : Program (RecordEntryQuery Context d) F.K (recordEntryQueryBits contextBits)
  F.toValueCodecPresentation.bitEncoding)

local notation "P" => F.toMatrixValuePresentation d

section Exact

variable {t : ℕ} (source : EntryRaySource Context d)

local notation "value" => fun assignment => Program.run entry (Prod.fst source, assignment)
local notation "weight" => entryMarginalFunction (t := t + 1) (value) 0

end Exact

end SymPlGH.Problem.CaiChen
