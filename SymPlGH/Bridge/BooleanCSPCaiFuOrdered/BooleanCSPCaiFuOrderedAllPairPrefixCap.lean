module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedPathPrefixCap

/-!
# Source-paid cap for adjacent pairs across multiple right rows

The certified physical fold already accepts any list of original
adjacent right-port pairs, including pairs from distinct rows. Its
numeric size bound depends only on the original encoded source and
the number of requested pairs. This certificate serves a paid
whole-instance scanner without a selected-row degree assumption.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- Cubic cap paid by the original complete code and the number of
original adjacent sectors, independent of their row distribution. -/
def caiFuOrderedAllPairSourceCap
    {F : Type} [Field F]
    {right : List (Statement.Signature F 2)}
    (input : CaiFuEQcRawSource right) (pairCount : ℕ) : ℕ :=
  256 * (rawCodeBitEncoding.size input.val + right.length +
    4 * pairCount + 2) ^ 3

/-- Every prefix of an arbitrary cross-row adjacent-pair schedule
fits the same source-paid cap. Same-left-row cancellations are covered
because they emit no additional code rows. -/
theorem caiFuOrderedAllPairSourceCap_prefixFits
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right)
    (pairs : List (CaiFuOriginalAdjacentRightPair
      (input.arityNormalized right).val))
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    let original := input.arityNormalized right
    CaiFuOrderedNumericPrefixFits binaryLabel.val
      (caiFuOrderedAllPairSourceCap input pairs.length)
      original.val.toNumeric
      (caiFuOriginalAdjacentNumericEntries original.val pairs) := by
  let original := input.arityNormalized right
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
  have hprefix : (pairs.take consumed.length).length ≤ pairs.length := by
    simp
  have hbase :
      rawCodeBitEncoding.size input.val + right.length +
          4 * (pairs.take consumed.length).length + 2 ≤
        rawCodeBitEncoding.size input.val + right.length +
          4 * pairs.length + 2 := by omega
  have hpower := Nat.pow_le_pow_left hbase 3
  exact hsize.trans (Nat.mul_le_mul_left 256 hpower)

end SymPlGH.Bridge
