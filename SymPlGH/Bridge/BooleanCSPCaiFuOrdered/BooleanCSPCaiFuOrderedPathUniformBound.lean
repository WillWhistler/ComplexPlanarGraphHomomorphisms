module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedPathStructure

/-!
# A uniform bound for every certified ordered-path prefix

The right-row path has at most one new binary chord per adjacent
sector. The original complete incidence word pays for its edge and
row counts; left labels were normalized to their original degrees.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- The number of adjacent chords added along an ordered path is at most the number of selected
    pairs. -/
theorem caiFuOriginalAdjacentChordCount_le_length
    {F : Type} [Field F]
    {right : List (Statement.Signature F 2)}
    (original : CaiFuEQcRawSource right)
    (pairs : List (CaiFuOriginalAdjacentRightPair original.val)) :
    caiFuOriginalAdjacentChordCount original pairs ≤ pairs.length := by
  induction pairs with
  | nil => rfl
  | cons pair rest ih =>
      simp only [caiFuOriginalAdjacentChordCount,
        List.length_cons]
      split_ifs <;> omega

/-- The number of edges of a raw source is at most its encoding size. -/
theorem caiFuEQcRawSource_edgeCount_le_sourceBits
    {F : Type} [Field F]
    {right : List (Statement.Signature F 2)}
    (input : CaiFuEQcRawSource right) :
    input.val.edgeCount ≤ rawCodeBitEncoding.size input.val := by
  have hports := sidePorts_length_of_count_one input.val.left
    input.property.leftOnce
  have hlist := sidePorts_length_le_encodedRows input.val.left
  have hword := encodeRawCode_length_le_rawCodeBitEncoding_size input.val
  rw [encodeRawCode_length] at hword
  omega

/-- The number of rows of a raw source is at most its encoding size. -/
theorem caiFuEQcRawSource_rows_le_sourceBits
    {F : Type} [Field F]
    {right : List (Statement.Signature F 2)}
    (input : CaiFuEQcRawSource right) :
    input.val.left.length + input.val.right.length ≤
      rawCodeBitEncoding.size input.val := by
  exact (vertexRows_le_encodeRawCode_length input.val).trans
    (encodeRawCode_length_le_rawCodeBitEncoding_size input.val)

/-- After normalizing the ignored left labels, every certified
physical path has cubic numeric bit size in the original word size,
the fixed right palette, and the number of input sectors. -/
theorem caiFuOrderedNormalizedPath_size_le
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (pairs : List (CaiFuOriginalAdjacentRightPair
      (input.arityNormalized right).val)) :
    let original := input.arityNormalized right
    let final := (caiFuOrderedPhysicalPath right original scalar
      binaryLabel htable pairs).1.val
    numericCodeBitEncoding.size final.toNumeric ≤
      256 * (rawCodeBitEncoding.size input.val + right.length +
        4 * pairs.length + 2) ^ 3 := by
  let original := input.arityNormalized right
  let final := (caiFuOrderedPhysicalPath right original scalar
    binaryLabel htable pairs).1.val
  let sourceBits := rawCodeBitEncoding.size input.val
  let bound := sourceBits + right.length + 4 * pairs.length + 1
  have hshape := caiFuOrderedPhysicalPath_structure right original
    scalar binaryLabel htable pairs
  have hright := caiFuOrderedPhysicalPath_rightLength right original
    scalar binaryLabel htable pairs
  have hchords := caiFuOriginalAdjacentChordCount_le_length original
    pairs
  have hedgeBase := caiFuEQcRawSource_edgeCount_le_sourceBits input
  have hrowsBase := caiFuEQcRawSource_rows_le_sourceBits input
  have hsameEdges : original.val.edgeCount = input.val.edgeCount := rfl
  have hsameLeft : original.val.left.length = input.val.left.length := by
    simp [original, CaiFuEQcRawSource.arityNormalized,
      caiFuLeftArityRelabel, RawCode.mapRowLabels]
  have hsameRight : original.val.right.length = input.val.right.length := by
    exact congrArg List.length (input.arityNormalized_right right)
  have hedge : final.edgeCount ≤ bound := by
    dsimp [final, bound]
    rw [hshape.1, hsameEdges]
    omega
  have hrows : final.left.length + final.right.length ≤ bound := by
    dsimp [final, bound]
    rw [hshape.2.1, hright, hsameLeft, hsameRight]
    omega
  have hleftLabels : ∀ row ∈ final.left,
      row.label ≤ bound := by
    intro row hrow
    have hmem : row.label ∈ final.left.map Row.label :=
      List.mem_map_of_mem hrow
    rw [hshape.2.2] at hmem
    obtain ⟨old, hold, heq⟩ := List.mem_map.mp hmem
    have hlabel := input.arityNormalized_leftLabels_le_edgeCount
      right old hold
    change old.label ≤ input.val.edgeCount at hlabel
    rw [← heq]
    omega
  have hrightLabels : ∀ row ∈ final.right,
      row.label ≤ bound := by
    intro row hrow
    have hvalid :=
      (caiFuOrderedPhysicalPath right original scalar binaryLabel
        htable pairs).1.property.rightValid row hrow
    exact (Nat.le_of_lt hvalid.1).trans (by dsimp [bound]; omega)
  have hsize := caiFuNumericCode_size_le_structuralCube final bound
      (caiFuOrderedPhysicalPath right original scalar binaryLabel
        htable pairs).1.property.leftOnce
      (caiFuOrderedPhysicalPath right original scalar binaryLabel
        htable pairs).1.property.rightOnce
      hedge hrows hleftLabels hrightLabels
  convert hsize using 1 <;> simp [bound]

end SymPlGH.Bridge
