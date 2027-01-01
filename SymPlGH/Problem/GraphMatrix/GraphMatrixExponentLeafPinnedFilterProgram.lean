module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixExponentLeafPinnedCode
public import SymPlGH.Problem.GraphMatrix.GraphMatrixExponentLeafFilterProgram
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Costed pinned repeated-leaf graph writer

The source graph alone determines the source-paid repetition count.
The raw program transforms that graph and copies the physical pin row
byte for byte. Validation of the resulting pinned code follows from
the original in-range pins and the retained old vertex indices.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GraphMatrixExponentLeafPinnedFilterProgram.PinList := listBitEncoding rawGraphPinBitEncoding
open GraphMatrixExponentLeafPinnedFilterProgram
noncomputable abbrev PinnedRaw := rawPinnedGraphCodeBitEncoding

/-- Transform the graph field and retain the numeric pin field. -/
noncomputable def rawExponentLeafPinnedFilterProgram
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ) :
    Program RawPinnedGraphCode RawPinnedGraphCode
      PinnedRaw PinnedRaw :=
  ((exponentLeafFilterGraphProgram E).comp
    (projectFirst bitEncoding PinList)).fanout
      (projectSecond bitEncoding PinList)

/-- The pinned filter applies the leaf filter to the graph and keeps the pins. -/
@[simp] theorem rawExponentLeafPinnedFilterProgram_run
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : RawPinnedGraphCode) :
    (rawExponentLeafPinnedFilterProgram E).run source =
      ((exponentLeafFilterGraphProgram E).run source.1,
        source.2) := by
  simp [rawExponentLeafPinnedFilterProgram]

/-- The checked construction prints precisely the raw program's two
fields, including the complete original pin row. -/
theorem exponentLeafPinnedFilterCode_raw
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : PinnedGraphCode d) :
    (exponentLeafPinnedFilterCode E source).val =
      ((exponentLeafFilterGraphProgram E).run source.val.1,
        source.val.2) := by
  change
    (exponentLeafCode (edgesOfCode source.val.1)
        ((edgesOfCode source.val.1).length * exponentTableMax E + 1),
      (source.pins.map fun pin =>
        (exponentLeafOldVertex pin.1, pin.2)).map
          (fun pin => (pin.1.val, pin.2.val))) = _
  rw [exponentLeafFilterGraphProgram_run]
  congr 1
  calc
    _ = source.pins.map (fun pin =>
          (pin.1.val, pin.2.val)) := by
      simp [List.map_map, Function.comp_def,
        exponentLeafOldVertex]
    _ = source.val.2 := pinnedGraphCode_pins_raw source

/-- Standard-TM2 source-paid writer on complete checked pinned words. -/
noncomputable def exponentLeafPinnedFilterCodeProgram
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ) :
    Program (PinnedGraphCode d) (PinnedGraphCode d)
      (pinnedGraphCodeBitEncoding d)
      (pinnedGraphCodeBitEncoding d) := by
  have hpoly : PolytimeComputable
      (pinnedGraphCodeBitEncoding d)
      (pinnedGraphCodeBitEncoding d)
      (exponentLeafPinnedFilterCode E) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun source : PinnedGraphCode d => source.val)
      (function := exponentLeafPinnedFilterCode E)
      (raw := (rawExponentLeafPinnedFilterProgram E).polytime)
    · intro _; rfl
    · intro source
      change PinnedRaw.encode
        ((rawExponentLeafPinnedFilterProgram E).run source.val) =
          PinnedRaw.encode (exponentLeafPinnedFilterCode E source).val
      rw [rawExponentLeafPinnedFilterProgram_run,
        exponentLeafPinnedFilterCode_raw]
  exact Program.ofPolytime _ _ _ hpoly

/-- `exponentLeafPinnedFilterCodeProgram` computes `exponentLeafPinnedFilterCode`. -/
@[simp] theorem exponentLeafPinnedFilterCodeProgram_run
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : PinnedGraphCode d) :
    (exponentLeafPinnedFilterCodeProgram E).run source =
      exponentLeafPinnedFilterCode E source := rfl

end SymPlGH.Problem.GraphMatrix
