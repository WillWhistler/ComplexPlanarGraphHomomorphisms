module

public import SymPlGH.Bridge.Numeric.NumericMapComponentCountProgram
public import SymPlGH.Source.Numeric.NumericPermutationOrbitCountProgram
public import SymPlGH.Algorithm.Pfaffian.NumericMapFaceTableProgram
public import SymPlGH.Complexity.Structured.Natural

/-!
# Costed planar Euler criterion for finite map tables

For a well-formed numbered map, the componentwise planar equation is
`V + F = E + 2 C`. The program computes all four counts from complete
framed numeric successor tables. Its correctness theorem retains the
well-formed map hypothesis; malformed table pairs are just total input
words for the Boolean machine.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian

abbrev N_numericMapPlanarityCriterionProgram := natBitEncoding
abbrev NumericMapPlanarityCriterionProgram.LN := listBitEncoding N_numericMapPlanarityCriterionProgram
open NumericMapPlanarityCriterionProgram
abbrev NumericMapPlanarityCriterionProgram.Tables := prodBitEncoding LN LN

/-- Standard TM2 for the exact componentwise planar Euler equation on
two complete numeric dart tables. -/
noncomputable def numericMapPlanarEulerProgram :
    Program (List ℕ × List ℕ) Bool Tables boolBitEncoding := by
  let rotation : Program _ (List ℕ) Tables LN :=
    projectFirst LN LN
  let vertices := numericPermutationOrbitCountProgram.comp rotation
  let faceTable := numericMapFaceTableProgram
  let faces := numericPermutationOrbitCountProgram.comp faceTable
  let darts := (lengthFramedList N_numericMapPlanarityCriterionProgram).comp rotation
  let edges := divTwo.comp darts
  let components := numericMapComponentCountProgram
  let doubledComponents := add.comp
    (components.fanout components)
  let lhs := add.comp (vertices.fanout faces)
  let rhs := add.comp (edges.fanout doubledComponents)
  exact equal.comp (lhs.fanout rhs)

/-- The planarity program checks the Euler formula from the orbit counts. -/
@[simp] theorem numericMapPlanarEulerProgram_run
    (tables : List ℕ × List ℕ) :
    numericMapPlanarEulerProgram.run tables =
      decide
        ((numericPermutationOrbitCountProgram.run tables.1 +
          numericPermutationOrbitCountProgram.run
            (numericMapFaceTable tables)) =
          tables.1.length / 2 +
            2 * numericMapComponentCountProgram.run tables) := by
  simp [numericMapPlanarEulerProgram,
    lengthFramedList_run, divTwo_run,
    numericMapFaceTableProgram_run,
    Nat.two_mul]

/-- On the successor tables of a well-formed finite map, the
source-paid Boolean program accepts exactly the componentwise planar
rotation systems. -/
theorem numericMapPlanarEulerProgram_mapCode
    (code : MapCode) (hwell : code.WellFormed) :
    numericMapPlanarEulerProgram.run
        (numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing) = true ↔
      code.IsPlanar := by
  rw [numericMapPlanarEulerProgram_run,
    decide_eq_true_eq,
    numericPermutationOrbitCountProgram_vertexCount code hwell,
    numericMapFaceTable_mapCode,
    numericPermutationOrbitCountProgram_faceCount code hwell,
    numericMapComponentCountProgram_mapCode,
    numericSuccessorTable_length]
  change code.vertexCount + code.faceCount =
      code.dartCount / 2 + 2 * code.componentCount ↔
    code.WellFormed ∧
      (code.vertexCount : ℤ) + code.faceCount - code.edgeCount =
        2 * (code.componentCount : ℤ)
  simp only [hwell, true_and, MapCode.edgeCount]
  omega

end SymPlGH.Bridge
