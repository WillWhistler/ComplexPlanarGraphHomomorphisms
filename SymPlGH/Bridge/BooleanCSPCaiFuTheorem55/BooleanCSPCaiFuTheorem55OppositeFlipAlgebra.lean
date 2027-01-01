module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma54SecondStage
/-!
# The opposite-determinant branch after Lemma 5.4

The middle-pair and second-pair flips exchange the final diagonal
outer block with the inner block, in the two column orders used in
Cai–Fu Theorem 5.5. The following triple chains preserve the
resulting diagonal inner sector. The remaining interpolation step
must be paid on the actual four-port source.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

noncomputable section

variable {K : Type} [Field K]

/-- Both off-diagonal entries of the ordered inner parity block vanish. -/
def CaiFuFourInnerDiagonal (table : (Fin 4 → Fin 2) → K) : Prop :=
  table ![0,1,0,1] = 0 ∧ table ![1,0,1,0] = 0

/-- Both diagonal entries of the ordered inner parity block vanish. -/
def CaiFuFourInnerAntiDiagonal (table : (Fin 4 → Fin 2) → K) : Prop :=
  table ![0,1,1,0] = 0 ∧ table ![1,0,0,1] = 0

/-- The adjacent middle flip moves a diagonal outer block to a
diagonal inner block, with no port reversal. -/
theorem caiFuFourMiddlePair_innerDiagonal_of_outerDiagonal
    (table : (Fin 4 → Fin 2) → K)
    (hB : table ![0,0,1,1] = 0)
    (hC : table ![1,1,0,0] = 0) :
    CaiFuFourInnerDiagonal
      (caiFuFourMiddlePairFlippedTable 1 table) := by
  constructor
  · simpa [CaiFuFourInnerDiagonal, caiFuFourMiddlePairFlippedTable,
      caiFuPairFlipBit] using hB
  · simpa [CaiFuFourInnerDiagonal, caiFuFourMiddlePairFlippedTable,
      caiFuPairFlipBit] using hC

/-- The nonadjacent second-pair flip reverses the columns of the
outer block, hence makes the inner block anti-diagonal. -/
theorem caiFuFourSecondPair_innerAntiDiagonal_of_outerDiagonal
    (table : (Fin 4 → Fin 2) → K)
    (hB : table ![0,0,1,1] = 0)
    (hC : table ![1,1,0,0] = 0) :
    CaiFuFourInnerAntiDiagonal
      (caiFuFourSecondPairFlippedTable 1 table) := by
  constructor
  · simpa [CaiFuFourInnerAntiDiagonal, caiFuFourSecondPairFlippedTable,
      caiFuPairFlipBit] using hB
  · simpa [CaiFuFourInnerAntiDiagonal, caiFuFourSecondPairFlippedTable,
      caiFuPairFlipBit] using hC

/-- Diagonal marks and the ordered three-copy chain preserve a
diagonal inner parity block for all mark weights. -/
theorem caiFuLemma54TripleTable_innerDiagonal
    (table : (Fin 4 → Fin 2) → K) (u v : K)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      table bits = 0)
    (hdiag : CaiFuFourInnerDiagonal table) :
    CaiFuFourInnerDiagonal (caiFuLemma54TripleTable table u v) := by
  rcases hdiag with ⟨h01, h10⟩
  have hmid01 :
      (caiFuFourInnerBlock (caiFuLemma54DressedTable table u v)) 0 1 = 0 := by
    simp [caiFuFourInnerBlock, caiFuLemma54DressedTable, h01]
  have hmid10 :
      (caiFuFourInnerBlock (caiFuLemma54DressedTable table u v)) 1 0 = 0 := by
    simp [caiFuFourInnerBlock, caiFuLemma54DressedTable, h10]
  have hbase01 : (caiFuFourInnerBlock table) 0 1 = 0 := h01
  have hbase10 : (caiFuFourInnerBlock table) 1 0 = 0 := h10
  constructor
  · change (caiFuFourInnerBlock (caiFuLemma54TripleTable table u v)) 0 1 = 0
    rw [caiFuLemma54TripleTable_innerBlock table u v heven]
    simp [Matrix.mul_apply, Fin.sum_univ_two,
      hbase01, hmid01]
  · change (caiFuFourInnerBlock (caiFuLemma54TripleTable table u v)) 1 0 = 0
    rw [caiFuLemma54TripleTable_innerBlock table u v heven]
    simp [Matrix.mul_apply, Fin.sum_univ_two,
      hbase10, hmid10]

/-- Three anti-diagonal ordered inner blocks also compose to an
anti-diagonal block. This is the second-pair branch of Theorem 5.5. -/
theorem caiFuLemma54TripleTable_innerAntiDiagonal
    (table : (Fin 4 → Fin 2) → K) (u v : K)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      table bits = 0)
    (hanti : CaiFuFourInnerAntiDiagonal table) :
    CaiFuFourInnerAntiDiagonal (caiFuLemma54TripleTable table u v) := by
  rcases hanti with ⟨h00, h11⟩
  have hmid00 :
      (caiFuFourInnerBlock (caiFuLemma54DressedTable table u v)) 0 0 = 0 := by
    simp [caiFuFourInnerBlock, caiFuLemma54DressedTable, h00]
  have hmid11 :
      (caiFuFourInnerBlock (caiFuLemma54DressedTable table u v)) 1 1 = 0 := by
    simp [caiFuFourInnerBlock, caiFuLemma54DressedTable, h11]
  have hbase00 : (caiFuFourInnerBlock table) 0 0 = 0 := h00
  have hbase11 : (caiFuFourInnerBlock table) 1 1 = 0 := h11
  constructor
  · change (caiFuFourInnerBlock (caiFuLemma54TripleTable table u v)) 0 0 = 0
    rw [caiFuLemma54TripleTable_innerBlock table u v heven]
    simp [Matrix.mul_apply, Fin.sum_univ_two,
      hbase00, hmid11]
  · change (caiFuFourInnerBlock (caiFuLemma54TripleTable table u v)) 1 1 = 0
    rw [caiFuLemma54TripleTable_innerBlock table u v heven]
    simp [Matrix.mul_apply, Fin.sum_univ_two,
      hbase11, hmid00]

/-- The final opposite-determinant diagonal blocks give the exact
full-rank two-coordinate minor of Theorem 5.5's equality-four
interpolation. -/
theorem caiFuTheorem55_diagonalInterpolationMinor_nonzero
    [CharZero K]
    (table : (Fin 4 → Fin 2) → K)
    (hVac : table ![0,0,0,0] = 1)
    (hB : table ![0,0,1,1] = 0)
    (hC : table ![1,1,0,0] = 0)
    (hTop : table ![1,1,1,1] ≠ 0)
    (hOpposite : caiFuFourOuterDet table =
      -caiFuFourInnerDet table)
    (hInnerDiagonal : CaiFuFourInnerDiagonal table) :
    (!![1, table ![0,1,1,0];
      table ![1,0,0,1], table ![1,1,1,1]] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
  have hInner : caiFuFourInnerDet table =
      -(table ![1,1,1,1]) := by
    have hOuter : caiFuFourOuterDet table = table ![1,1,1,1] := by
      simp [caiFuFourOuterDet, hVac, hB, hC]
    have h := hOuter.symm.trans hOpposite
    simpa only [neg_neg] using congrArg Neg.neg h.symm
  have hprod : table ![0,1,1,0] * table ![1,0,0,1] =
      -(table ![1,1,1,1]) := by
    simpa [caiFuFourInnerDet, CaiFuFourInnerDiagonal,
      hInnerDiagonal.1, hInnerDiagonal.2] using hInner
  have hdet :
      (!![1, table ![0,1,1,0];
        table ![1,0,0,1], table ![1,1,1,1]] :
          Matrix (Fin 2) (Fin 2) K).det =
        (2 : K) * table ![1,1,1,1] := by
    rw [Matrix.det_fin_two]
    change (1 : K) * table ![1,1,1,1] -
      table ![0,1,1,0] * table ![1,0,0,1] =
        (2 : K) * table ![1,1,1,1]
    rw [hprod]
    ring
  rw [hdet]
  exact mul_ne_zero (by norm_num) hTop

end

end SymPlGH.Bridge
