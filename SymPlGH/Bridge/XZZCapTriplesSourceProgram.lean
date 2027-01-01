module

public import SymPlGH.Bridge.XZZCapTripleFromMarkersProgram

/-! The complete rational cap-row list, paid for by the source-degree
marker frames through the explicit exponent-row writer. -/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.XZZ
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev U_xZZCapTriplesSourceProgram := listBitEncoding unitBitEncoding
abbrev XZZCapTriplesSourceProgram.T := prodBitEncoding
  (prodBitEncoding ratBitEncoding ratBitEncoding)
  ratBitEncoding
open XZZCapTriplesSourceProgram

/-- Standard-TM2 printer for all XZZ rational cap triples from one
physical source degree. -/
noncomputable def xzzCapTriplesFromMarkersProgram :
    Program (List Unit) (List ((ℚ × ℚ) × ℚ)) U_xZZCapTriplesSourceProgram
      (listBitEncoding T) :=
  xzzCapTriplesFromWordsProgram.comp
    xzzExplicitExponentWordsFromMarkersProgram

/-- The cap triples program lists the cap triples of the exponent words. -/
@[simp] theorem xzzCapTriplesFromMarkersProgram_run
    (markers : List Unit) :
    xzzCapTriplesFromMarkersProgram.run markers =
      (List.range
        (xzzExplicitExponentWordsFromMarkersProgram.run markers).length).map
        fun row =>
          ((xzzCappedTransfer (row + 1) 0,
            xzzCappedTransfer (row + 1) 1),
            xzzCappedTransfer (row + 1) 2) := by
  simp [xzzCapTriplesFromMarkersProgram]

/-- The physically printed list is exactly the interpolation matrix's
cap-row list in the explicit triple order. -/
theorem xzzCapTriplesFromMarkersProgram_explicit
    (n : ℕ) :
    xzzCapTriplesFromMarkersProgram.run
        (List.replicate n ()) =
      List.ofFn (xzzExplicitCapTriple n) := by
  rw [xzzCapTriplesFromMarkersProgram_run,
    xzzExplicitExponentWordsFromMarkersProgram_explicit]
  simp only [List.length_ofFn]
  rw [List.ofFn_eq_map]
  rw [← List.map_coe_finRange_eq_range,
    List.map_map]
  rfl

end SymPlGH.Bridge
