module

public import SymPlGH.Complexity.Structured.RationalCoboundaryRowsProgram
public import SymPlGH.Complexity.Structured.RationalAugmentedRowsProgram
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Physical zero-RHS coboundary source

The edge markers and ordered triangle triples supply every output
position. This machine prints the rational one-coboundary matrix
with a zero right-hand-side column, ready for the paired pivot source.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalCoboundaryAugmentedSourceProgram.N := natBitEncoding
open RationalCoboundaryAugmentedSourceProgram
abbrev RationalCoboundaryAugmentedSourceProgram.UL := listBitEncoding unitBitEncoding
abbrev RationalCoboundaryAugmentedSourceProgram.Q := ratBitEncoding
abbrev RationalCoboundaryAugmentedSourceProgram.QL := listBitEncoding Q
abbrev RationalCoboundaryAugmentedSourceProgram.QLL := listBitEncoding QL
abbrev RationalCoboundaryAugmentedSourceProgram.Triangle := (ℕ × ℕ) × ℕ
abbrev RationalCoboundaryAugmentedSourceProgram.TriangleEncoding := prodBitEncoding (prodBitEncoding N N) N
abbrev RationalCoboundaryAugmentedSourceProgram.Input := prodBitEncoding UL (listBitEncoding TriangleEncoding)

/-- Print the source-paid zero-RHS augmented one-coboundary rows. -/
noncomputable def rationalCoboundaryAugmentedSourceProgram :
    Program (List Unit × List Triangle) (List (List ℚ))
      Input QLL := by
  let matrix := rationalCoboundaryRowsProgram
  let zeros :=
    (mapFramedList (constant QL Q (0 : ℚ))).comp matrix
  exact rationalAugmentedRowsProgram.comp (matrix.fanout zeros)

/-- The program prints the rational coboundary matrix of the triangles with a zero right-hand-side
    column. -/
@[simp] theorem rationalCoboundaryAugmentedSourceProgram_run
    (edgeMarkers : List Unit)
    (triangles : List Triangle) :
    rationalCoboundaryAugmentedSourceProgram.run
      (edgeMarkers, triangles) =
      (triangles.map fun triangle =>
        (List.range edgeMarkers.length).map
          (rationalCoboundaryCoefficient triangle)).map
        fun row => row ++ [0] := by
  simp only [rationalCoboundaryAugmentedSourceProgram,
    Program.comp_run, Program.fanout_run, mapFramedList_run,
    rationalCoboundaryRowsProgram_run]
  rw [rationalAugmentedRowsProgram_run_eq_zip]
  · simp only [List.map_map, Function.comp_def,
      constant_run]
    induction triangles with
    | nil => rfl
    | cons triangle triangles ih =>
        simp only [List.map_cons, List.zip_cons_cons, ih]
  · simp

end SymPlGH.Complexity.Structured
