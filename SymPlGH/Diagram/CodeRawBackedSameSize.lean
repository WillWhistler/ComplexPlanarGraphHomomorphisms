module

public import SymPlGH.Diagram.CodeRawBackedSize

/-!
# Raw-backed size under changes to finite shape tables

Two numeric shapes with the same table dimensions and circle count have
polynomially related raw-backed lengths. The contents of their finite
tables may differ arbitrarily. This gives a stable size envelope for a
sequence of boundary rotations, whose table dimensions never change.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- A uniform size bound when two shapes have the same number of flags,
vertices, external ports, internal ports and free circles. -/
theorem rawBacked_size_le_of_same_dimensions
    (first second : ShapeCode)
    (hflags : second.flag_count = first.flag_count)
    (hvertices : second.vertexCount = first.vertexCount)
    (hboundary : second.boundaryCount = first.boundaryCount)
    (hports : second.portCount = first.portCount)
    (hcircles : second.circles = first.circles) :
    rawBackedBitEncoding.size second ≤
      (1000 * 125001 ^ 3) *
        (rawBackedBitEncoding.size first + 1) ^ 9 := by
  let raw := RawShapeCode.ofShapeCode first
  let length := rawBackedBitEncoding.size first
  have hsize : raw.TablesWellSized :=
    RawShapeCode.ofShapeCode_tablesWellSized first
  have hflagsBound : first.flag_count ≤ length := by
    change raw.flag_count ≤ RawShapeCode.bitEncoding.size raw
    exact hsize.flagCount_le_bitSize
  have hverticesBound : first.vertexCount ≤ length := by
    change raw.vertexCount ≤ RawShapeCode.bitEncoding.size raw
    exact hsize.vertexCount_le_bitSize
  have hboundaryBound : first.boundaryCount ≤ length := by
    change raw.boundaryCount ≤ RawShapeCode.bitEncoding.size raw
    exact hsize.boundaryCount_le_bitSize
  have hportsBound : first.portCount ≤ length := by
    have hitem := RawShapeCode.itemCount_le_bitSize raw
    have hraw : raw.itemCount =
        4 + 2 * first.flag_count + first.vertexCount +
          first.boundaryCount + first.portCount := by
      simp [raw, RawShapeCode.itemCount, RawShapeCode.ofShapeCode,
        portCount, List.map_ofFn, Fin.sum_ofFn]
      omega
    rw [hraw] at hitem
    change first.portCount ≤ RawShapeCode.bitEncoding.size raw
    omega
  have hcirclesBound : natBitEncoding.size first.circles ≤ length := by
    change natBitEncoding.size raw.circles ≤
      RawShapeCode.bitEncoding.size raw
    exact RawShapeCode.circles_bitSize_le raw
  have hbudget :
      second.flag_count + second.vertexCount +
        second.boundaryCount + second.portCount +
        natBitEncoding.size second.circles + 1 ≤
          5 * (length + 1) := by
    rw [hflags, hvertices, hboundary, hports, hcircles]
    omega
  have hdirect :
      bitEncoding.size second ≤
        125000 * (length + 1) ^ 3 := by
    calc
      _ ≤ 1000 *
          (second.flag_count + second.vertexCount +
            second.boundaryCount + second.portCount +
            natBitEncoding.size second.circles + 1) ^ 3 :=
        bitEncoding_size_le_cubic_tableBits second
      _ ≤ 1000 * (5 * (length + 1)) ^ 3 := by gcongr
      _ = 125000 * (length + 1) ^ 3 := by ring
  have hpower : 1 ≤ (length + 1) ^ 3 :=
    Nat.one_le_pow 3 (length + 1) (by omega)
  have hinner : bitEncoding.size second + 1 ≤
      125001 * (length + 1) ^ 3 := by
    calc
      _ ≤ 125000 * (length + 1) ^ 3 + 1 := by omega
      _ ≤ 125000 * (length + 1) ^ 3 +
          (length + 1) ^ 3 := by omega
      _ = 125001 * (length + 1) ^ 3 := by ring
  calc
    _ ≤ 1000 * (bitEncoding.size second + 1) ^ 3 :=
      rawBacked_size_le_direct_cubic second
    _ ≤ 1000 *
        (125001 * (length + 1) ^ 3) ^ 3 := by gcongr
    _ = (1000 * 125001 ^ 3) *
        (rawBackedBitEncoding.size first + 1) ^ 9 := by
      dsimp [length]
      ring

end SymPlGH.Diagram.ShapeCode
