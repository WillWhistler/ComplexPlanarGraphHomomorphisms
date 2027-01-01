module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixFixedRationalPowerNodes
public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetBISCenterQueryRowProgram
public import SymPlGH.Complexity.Structured.UnaryMultiplication

/-!
# Source-paid two-state interpolation nodes

An ordinary graph with `m` edge occurrences determines a rectangular
interpolation grid. The edge-copy coordinate has `m+1` nodes and the
degree-weighted leaf coordinate has `2m+1` nodes. Both bases are fixed
rationals supplied when the program is built.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GraphMatrixPositiveTwoStateNodeRows.U := unaryNatBitEncoding
open GraphMatrixPositiveTwoStateNodeRows
abbrev Q_graphMatrixPositiveTwoStateNodeRows := ratBitEncoding
abbrev GraphMatrixPositiveTwoStateNodeRows.QR := listBitEncoding Q_graphMatrixPositiveTwoStateNodeRows

/-- The two unary grid dimensions read only the checked source's
physical edge row. -/
noncomputable def positiveTwoStateGridDimensionsProgram :
    Program Code (ℕ × ℕ) bitEncoding
      (prodBitEncoding U U) := by
  let m := independentSetEdgeCountUnaryProgram
  let twice := mulUnary.comp
    (m.fanout (constant bitEncoding U 2))
  exact m.fanout twice

/-- The grid dimensions are the number of edges and twice that number. -/
@[simp] theorem positiveTwoStateGridDimensionsProgram_run
    (source : Code) :
    positiveTwoStateGridDimensionsProgram.run source =
      ((edgesOfCode source).length,
        2 * (edgesOfCode source).length) := by
  simp [positiveTwoStateGridDimensionsProgram,
    Nat.mul_comm]

/-- Print `(y^k)_{k=0}^m` and `(x^t)_{t=0}^{2m}` in the physical
row-major order used by the two-pass coefficient recovery. -/
noncomputable def positiveTwoStateNodeRowsProgram
    (x y : ℚ) :
    Program Code (List ℚ × List ℚ) bitEncoding
      (prodBitEncoding QR QR) := by
  let dimensions := positiveTwoStateGridDimensionsProgram
  let m := (projectFirst U U).comp dimensions
  let twice := (projectSecond U U).comp dimensions
  exact ((fixedRationalPowerNodeRowProgram y).comp m).fanout
    ((fixedRationalPowerNodeRowProgram x).comp twice)

/-- The node rows program writes the two-state interpolation nodes for each edge count up to that
    of the source. -/
@[simp] theorem positiveTwoStateNodeRowsProgram_run
    (x y : ℚ) (source : Code) :
    (positiveTwoStateNodeRowsProgram x y).run source =
      ((List.range ((edgesOfCode source).length + 1)).map
        fun k => y ^ k,
       (List.range (2 * (edgesOfCode source).length + 1)).map
        fun t => x ^ t) := by
  simp [positiveTwoStateNodeRowsProgram]

/-- Positive nonunit bases yield duplicate-free node rows. -/
theorem positiveTwoStateNodeRowsProgram_nodup
    (x y : ℚ) (source : Code)
    (hxpos : 0 < x) (hxne : x ≠ 1)
    (hypos : 0 < y) (hyne : y ≠ 1) :
    ((positiveTwoStateNodeRowsProgram x y).run source).1.Nodup ∧
      ((positiveTwoStateNodeRowsProgram x y).run source).2.Nodup := by
  simp only [positiveTwoStateNodeRowsProgram,
    Program.fanout_run, Program.comp_run,
    projectFirst_run, projectSecond_run]
  exact ⟨fixedRationalPowerNodeRow_nodup y _ hypos hyne,
    fixedRationalPowerNodeRow_nodup x _ hxpos hxne⟩

/-- The two printed node rows agree exactly with their finite-indexed
semantic power lists. -/
theorem positiveTwoStateNodeRowsProgram_eq_ofFn
    (x y : ℚ) (source : Code) :
    (positiveTwoStateNodeRowsProgram x y).run source =
      (List.ofFn fun k : Fin ((edgesOfCode source).length + 1) =>
          y ^ k.val,
       List.ofFn fun t : Fin (2 * (edgesOfCode source).length + 1) =>
          x ^ t.val) := by
  rw [positiveTwoStateNodeRowsProgram_run]
  apply Prod.ext
  · apply List.ext_getElem
    · simp
    · intro index hleft hright
      simp only [List.getElem_map, List.getElem_range,
        List.getElem_ofFn]
  · apply List.ext_getElem
    · simp
    · intro index hleft hright
      simp only [List.getElem_map, List.getElem_range,
        List.getElem_ofFn]

end SymPlGH.Problem.GraphMatrix
