module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedPathUniformBound

/-!
# Source-paid cap certificate for every ordered-path prefix

The cap uses only the original raw word length and the selected
right-row degree. It covers every intermediate numeric state,
including arbitrary same-left cancellation sectors.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- The source-paid cap of the ordered path at the selected vertex. -/
def caiFuOrderedSourceCap
    {F : Type} [Field F]
    {right : List (Statement.Signature F 2)}
    (input : CaiFuEQcRawSource right)
    (selected : Fin (input.arityNormalized right).val.right.length) : ℕ :=
  256 * (rawCodeBitEncoding.size input.val + right.length +
    4 * ((input.arityNormalized right).val.right.get selected).ports.length +
    2) ^ 3

/-- The source cap fits the prefix of the ordered path. -/
theorem caiFuOrderedSourceCap_prefixFits
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right)
    (selected : Fin (input.arityNormalized right).val.right.length)
    (start steps : ℕ)
    (hbound : start + steps <
      ((input.arityNormalized right).val.right.get selected).ports.length)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    let original := input.arityNormalized right
    CaiFuOrderedNumericPrefixFits binaryLabel.val
      (caiFuOrderedSourceCap input selected)
      original.val.toNumeric
      (caiFuOriginalAdjacentNumericEntries original.val
        (caiFuOriginalAdjacentRightPath original.val selected start
          steps hbound)) := by
  let original := input.arityNormalized right
  let pairs := caiFuOriginalAdjacentRightPath original.val selected
    start steps hbound
  dsimp only [CaiFuOrderedNumericPrefixFits]
  intro consumed remaining hsplit
  have hconsumed : consumed =
      caiFuOriginalAdjacentNumericEntries original.val
        (pairs.take consumed.length) := by
    calc
      consumed = (consumed ++ remaining).take consumed.length := by simp
      _ = (caiFuOriginalAdjacentNumericEntries original.val pairs).take
          consumed.length := by rw [hsplit]
      _ = caiFuOriginalAdjacentNumericEntries original.val
          (pairs.take consumed.length) := by
            simp [caiFuOriginalAdjacentNumericEntries]
  rw [hconsumed]
  have hphysical := caiFuOrderedNumericFold_physical right original
    scalar binaryLabel htable (pairs.take consumed.length)
  rw [hphysical]
  have hsize := caiFuOrderedNormalizedPath_size_le right input
    scalar binaryLabel htable (pairs.take consumed.length)
  have hlength : pairs.length = steps := by
    simp [pairs, caiFuOriginalAdjacentRightPath]
  have hprefix : (pairs.take consumed.length).length ≤
      ((input.arityNormalized right).val.right.get selected).ports.length := by
    have htake : (pairs.take consumed.length).length ≤
        pairs.length := by simp
    omega
  have hbase :
      rawCodeBitEncoding.size input.val + right.length +
          4 * (pairs.take consumed.length).length + 2 ≤
        rawCodeBitEncoding.size input.val + right.length +
          4 * ((input.arityNormalized right).val.right.get selected).ports.length +
          2 := by omega
  have hpower := Nat.pow_le_pow_left hbase 3
  exact hsize.trans (Nat.mul_le_mul_left 256 hpower)

end SymPlGH.Bridge
