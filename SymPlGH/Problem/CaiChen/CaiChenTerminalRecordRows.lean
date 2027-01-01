module

public import SymPlGH.Problem.CaiChen.CaiChenEntryOracleMarginalStep
public import SymPlGH.Problem.Nonplanar.NonplanarCSPNormalizedRowPacket
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Terminal rows of the entry-query evaluator

At the last split the row has one entry for each colour
in the fixed domain. The entries are read directly from
the source, then normalized at the first nonzero pivot.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH SymPlGH.Complexity.Structured PlanarCounting.Statement

variable {Context : Type} {d : ℕ}
variable (F : ExactFieldPresentation) (contextBits : BitEncoding Context) (fallback : Fin d)
variable (entry : Program (RecordEntryQuery Context d) F.K
  (recordEntryQueryBits contextBits) F.toValueCodecPresentation.bitEncoding)

local notation "Q" => recordEntryQueryBits (d := d) contextBits
local notation "E" => F.toValueCodecPresentation.bitEncoding
local notation "D" => finBitEncoding d

/-- Print the whole terminal row through the original
entry program, in the fixed domain's coordinate order. -/
def terminalRecordRowProgram : Program (RecordEntryQuery Context d) (List F.K) Q (listBitEncoding E) :=
  (retainedWordRow (entry.comp (recordEntryAppendProgram contextBits))).comp
    ((Program.identity Q).fanout (constant Q (listBitEncoding D) (List.finRange d)))

/-- The terminal record row program computes a terminal row. -/
theorem terminalRecordRowProgram_run (source : Context) (pre : List (Fin d)) :
    (terminalRecordRowProgram F contextBits entry).run (source, pre) =
      List.ofFn fun c : Fin d => entry.run (source, pre ++ [c]) := by
  change (List.finRange d).map (fun c => entry.run (source, pre ++ [c])) = _
  change ((List.ofFn (fun c : Fin d => c)).map (fun c => entry.run (source, pre ++ [c]))) = _
  rw [List.map_ofFn]
  rfl

end SymPlGH.Problem.CaiChen
