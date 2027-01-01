module

public import SymPlGH.Problem.GraphMatrixPinned.GraphMatrixPinnedCode
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Source-paid empty pin graph code

The canonical graph word is retained and an empty physical pin row is
appended. The checked output has the same graph value for every matrix.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GraphMatrixEmptyPinProgram.PinList := listBitEncoding rawGraphPinBitEncoding
open GraphMatrixEmptyPinProgram

/-- Append an empty physical pin list to a checked graph word. -/
noncomputable def rawEmptyPinnedGraphProgram :
    Program Code RawPinnedGraphCode bitEncoding
      rawPinnedGraphCodeBitEncoding :=
  (Program.identity bitEncoding).fanout
    (constant bitEncoding PinList [])

/-- The raw program pairs the source with the empty pin list. -/
@[simp] theorem rawEmptyPinnedGraphProgram_run
    (source : Code) :
    rawEmptyPinnedGraphProgram.run source = (source, []) := by
  simp [rawEmptyPinnedGraphProgram]

/-- Standard-TM2 printer for the same graph with no singleton pins. -/
noncomputable def emptyPinnedGraphProgram (d : ℕ) :
    Program Code (PinnedGraphCode d) bitEncoding
      (pinnedGraphCodeBitEncoding d) := by
  have hpoly : PolytimeComputable bitEncoding
      (pinnedGraphCodeBitEncoding d)
      (fun source : Code => pinnedGraphCodeOfRows source []) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun source : Code => source)
      (function := fun source : Code =>
        pinnedGraphCodeOfRows source [])
      (raw := rawEmptyPinnedGraphProgram.polytime)
    · intro _; rfl
    · intro source
      change rawPinnedGraphCodeBitEncoding.encode
        (rawEmptyPinnedGraphProgram.run source) =
          rawPinnedGraphCodeBitEncoding.encode
            (pinnedGraphCodeOfRows source []).val
      rw [rawEmptyPinnedGraphProgram_run]
      rfl
  exact Program.ofPolytime _ _ _ hpoly

/-- The empty pin program adds no pins. -/
@[simp] theorem emptyPinnedGraphProgram_run
    {d : ℕ} (source : Code) :
    (emptyPinnedGraphProgram d).run source =
      pinnedGraphCodeOfRows source [] := rfl

end SymPlGH.Problem.GraphMatrix
