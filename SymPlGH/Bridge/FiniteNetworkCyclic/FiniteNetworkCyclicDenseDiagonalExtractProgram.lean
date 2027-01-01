module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicDenseDiagonalExtract
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCanonicalResidueProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Source-paid scalar extraction from a dense diagonal system

The unary variable width supplies one frame per scalar equation. Each
frame selects its physical row, its diagonal coefficient, and its target.
A missing physical row supplies `0·x=0`.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicDenseDiagonalExtractProgram.N := natBitEncoding
open FiniteNetworkCyclicDenseDiagonalExtractProgram
abbrev FiniteNetworkCyclicDenseDiagonalExtractProgram.NL := listBitEncoding N
abbrev FiniteNetworkCyclicDenseDiagonalExtractProgram.DenseRow := prodBitEncoding NL N
abbrev FiniteNetworkCyclicDenseDiagonalExtractProgram.DenseRows := listBitEncoding DenseRow
abbrev FiniteNetworkCyclicDenseDiagonalExtractProgram.SystemEncoding :=
  prodBitEncoding unaryNatBitEncoding DenseRows
abbrev Residue (modulus : ℕ) := finBitEncoding modulus
abbrev FiniteNetworkCyclicDenseDiagonalExtractProgram.Equation (modulus : ℕ) :=
  prodBitEncoding (Residue modulus) (Residue modulus)

/-- One source-paid diagonal entry from a retained physical row list
and its numbered variable coordinate. -/
noncomputable def denseDiagonalEntryProgram
    (modulus : ℕ) (hpositive : 0 < modulus) :
    Program (List (List ℕ × ℕ) × ℕ) (Fin modulus × Fin modulus)
      (prodBitEncoding DenseRows N) (Equation modulus) := by
  let I := prodBitEncoding DenseRows N
  let index : Program _ ℕ I N := projectSecond DenseRows N
  let rows : Program _ (List (List ℕ × ℕ)) I DenseRows :=
    projectFirst DenseRows N
  let row : Program _ (List ℕ × ℕ) I DenseRow :=
    (selectFramedListGetD DenseRow ([], 0)).comp
      (index.fanout rows)
  let coefficients : Program _ (List ℕ) I NL :=
    (projectFirst NL N).comp row
  let coefficient : Program _ ℕ I N :=
    (selectFramedListGetD N 0).comp
      (index.fanout coefficients)
  let target : Program _ ℕ I N :=
    (projectSecond NL N).comp row
  exact ((canonicalResidueProgram modulus hpositive).comp coefficient).fanout
    ((canonicalResidueProgram modulus hpositive).comp target)

/-- The diagonal entry program reads the diagonal entry and target of a row. -/
@[simp] theorem denseDiagonalEntryProgram_run
    (modulus : ℕ) (hpositive : 0 < modulus)
    (rows : List (List ℕ × ℕ)) (index : ℕ) :
    (denseDiagonalEntryProgram modulus hpositive).run (rows, index) =
      let row := rows[index]?.getD ([], 0)
      (⟨(row.1[index]?.getD 0) % modulus,
          Nat.mod_lt _ hpositive⟩,
        ⟨row.2 % modulus, Nat.mod_lt _ hpositive⟩) := by
  simp [denseDiagonalEntryProgram]

/-- Print one canonical scalar pair per declared variable from the
physical dense word, including rectangular systems. -/
noncomputable def denseDiagonalEquationsProgram
    (modulus : ℕ) (hpositive : 0 < modulus) :
    Program DenseSystemWord (List (Fin modulus × Fin modulus))
      SystemEncoding (listBitEncoding (Equation modulus)) := by
  let count : Program _ ℕ SystemEncoding unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding DenseRows
  let rows : Program _ (List (List ℕ × ℕ)) SystemEncoding DenseRows :=
    projectSecond unaryNatBitEncoding DenseRows
  exact (retainedWordRow
    (denseDiagonalEntryProgram modulus hpositive)).comp
      (rows.fanout (unaryRange.comp count))

/-- The diagonal equations program extracts the diagonal equations. -/
@[simp] theorem denseDiagonalEquationsProgram_run
    (modulus : ℕ) (hpositive : 0 < modulus)
    (system : DenseSystemWord) :
    (denseDiagonalEquationsProgram modulus hpositive).run system =
      denseDiagonalEquations modulus hpositive system := by
  simp [denseDiagonalEquationsProgram, denseDiagonalEquations,
    List.ofFn_eq_map]
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp [denseDiagonalEquationAt]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
