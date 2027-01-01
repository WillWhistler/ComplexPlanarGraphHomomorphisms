module

public import SymPlGH.Core.Native.NativeWordRelabel
public import SymPlGH.Problem.NormRecordNamespaces
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Independent norm bindings for the shared word tape

The norm query reuses the original word instructions and writes
its own binding row. It shares only the names of the actual seam.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

local notation "N" => listBitEncoding natBitEncoding
local notation "Rows" => listBitEncoding N

/-- Pay for just the binding row of each replica. -/
def normWordBindingsProgram : Program (List ℕ × (List ℕ × List ℕ)) (List ℕ × List ℕ)
    (prodBitEncoding N (prodBitEncoding N N)) (prodBitEncoding N N) := by
  let bothRows := (singletonFramedList N).parallel (singletonFramedList N)
  let packed := normRecordScopesProgram.comp (bothRows.mapSecond N)
  let read := (selectFramedListGetD N []).comp ((constant Rows natBitEncoding 0).fanout (Program.identity Rows))
  exact (read.parallel read).comp packed

/-- The norm word bindings program renames the original names and mirror names into the two norm
    record namespaces. -/
@[simp] theorem normWordBindingsProgram_run (boundary original mirror : List ℕ) :
    normWordBindingsProgram.run (boundary,original,mirror) =
      (original.map (normRecordName false boundary),mirror.map (normRecordName true boundary)) := by
  simp [normWordBindingsProgram]

end SymPlGH.TwoSorted
