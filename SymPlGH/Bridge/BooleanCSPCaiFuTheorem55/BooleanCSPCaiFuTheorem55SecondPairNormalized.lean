module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55OppositeFlipAlgebra
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma53TwoMarkedDiagonal
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualTwoPinDoubleDisequality
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDSquaredAdjacentPath
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedEQcResources
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma53OrderedTables
/-!
# The normalized second-pair source of Cai–Fu Theorem 5.5

When the outer block has already been cleared and the second inner
pivot is nonzero, the ordered `x₂,x₄` pair flip supplies the vacuum-one
anti-diagonal branch of Lemma 5.4. These identities retain the source's
ordered ports and the determinant sign.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {K : Type} [Field K]

/-- The projectively normalized second-pair mate has a nonzero
vacuum, nonsingular outer block, opposite determinants, and the
anti-diagonal inner shape needed by the crossover branch. -/
theorem caiFuFourSecondPair_normalizedOppositeAnti
    (table : (Fin 4 → Fin 2) → K)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      table bits = 0)
    (hB : table ![0,0,1,1] = 0)
    (hC : table ![1,1,0,0] = 0)
    (hPivot : table ![0,1,0,1] ≠ 0)
    (hOuter : caiFuFourOuterDet table ≠ 0)
    (hOpposite : caiFuFourOuterDet table =
      -caiFuFourInnerDet table) :
    let raw := caiFuFourSecondPairFlippedTable 1 table
    let normalized := caiFuFourNormalizeVacuum raw
    raw ![0,0,0,0] ≠ 0 ∧
      normalized ![0,0,0,0] = 1 ∧
      caiFuFourOuterDet normalized ≠ 0 ∧
      caiFuFourInnerDet normalized =
        -caiFuFourOuterDet normalized ∧
      CaiFuFourInnerAntiDiagonal normalized ∧
      (∀ bits, booleanHammingWeight bits % 2 = 1 →
        normalized bits = 0) := by
  let raw := caiFuFourSecondPairFlippedTable 1 table
  let normalized := caiFuFourNormalizeVacuum raw
  have hrawVac : raw ![0,0,0,0] ≠ 0 := by
    simpa [raw, caiFuFourSecondPairFlippedTable, caiFuPairFlipBit] using hPivot
  have hinner : caiFuFourInnerDet table =
      -caiFuFourOuterDet table := by
    have h := congrArg Neg.neg hOpposite
    simpa only [neg_neg] using h.symm
  have hrawOuter : caiFuFourOuterDet raw =
      caiFuFourOuterDet table := by
    calc
      caiFuFourOuterDet raw =
          -(1 : K) ^ 2 * caiFuFourInnerDet table :=
        caiFuFourSecondPair_outerDet 1 table
      _ = caiFuFourOuterDet table := by rw [hinner]; ring
  have hrawInner : caiFuFourInnerDet raw =
      -caiFuFourOuterDet table := by
    calc
      caiFuFourInnerDet raw =
          -(1 : K) ^ 2 * caiFuFourOuterDet table :=
        caiFuFourSecondPair_innerDet 1 table
      _ = -caiFuFourOuterDet table := by ring
  have hrawAnti : CaiFuFourInnerAntiDiagonal raw := by
    exact caiFuFourSecondPair_innerAntiDiagonal_of_outerDiagonal
      table hB hC
  have hrawEven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      raw bits = 0 := caiFuFourSecondPair_even 1 table heven
  change raw ![0,0,0,0] ≠ 0 ∧
      normalized ![0,0,0,0] = 1 ∧
      caiFuFourOuterDet normalized ≠ 0 ∧
      caiFuFourInnerDet normalized =
        -caiFuFourOuterDet normalized ∧
      CaiFuFourInnerAntiDiagonal normalized ∧
      (∀ bits, booleanHammingWeight bits % 2 = 1 →
        normalized bits = 0)
  refine ⟨hrawVac, ?_, ?_, ?_, ?_, ?_⟩
  · change (raw ![0,0,0,0])⁻¹ * raw ![0,0,0,0] = 1
    exact inv_mul_cancel₀ hrawVac
  · change caiFuFourOuterDet (caiFuFourNormalizeVacuum raw) ≠ 0
    rw [caiFuFourNormalizeVacuum_outerDet, hrawOuter]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hrawVac)) hOuter
  · change caiFuFourInnerDet (caiFuFourNormalizeVacuum raw) =
      -caiFuFourOuterDet (caiFuFourNormalizeVacuum raw)
    rw [caiFuFourNormalizeVacuum_outerDet,
      caiFuFourNormalizeVacuum_innerDet, hrawOuter, hrawInner]
    ring
  · rcases hrawAnti with ⟨h00, h11⟩
    constructor
    · change (raw ![0,0,0,0])⁻¹ * raw ![0,1,1,0] = 0
      rw [h00, mul_zero]
    · change (raw ![0,0,0,0])⁻¹ * raw ![1,0,0,1] = 0
      rw [h11, mul_zero]
  · intro bits hodd
    change (raw ![0,0,0,0])⁻¹ * raw bits = 0
    rw [hrawEven bits hodd, mul_zero]

/-- The alternative nonzero inner pivot uses the middle adjacent
flip. The normalized result has diagonal inner support, while the
opposite determinant relation retains its exact sign. -/
theorem caiFuFourMiddlePair_normalizedOppositeDiagonal
    (table : (Fin 4 → Fin 2) → K)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      table bits = 0)
    (hB : table ![0,0,1,1] = 0)
    (hC : table ![1,1,0,0] = 0)
    (hPivot : table ![0,1,1,0] ≠ 0)
    (hOuter : caiFuFourOuterDet table ≠ 0)
    (hOpposite : caiFuFourOuterDet table =
      -caiFuFourInnerDet table) :
    let raw := caiFuFourMiddlePairFlippedTable 1 table
    let normalized := caiFuFourNormalizeVacuum raw
    raw ![0,0,0,0] ≠ 0 ∧
      normalized ![0,0,0,0] = 1 ∧
      caiFuFourOuterDet normalized ≠ 0 ∧
      caiFuFourInnerDet normalized =
        -caiFuFourOuterDet normalized ∧
      CaiFuFourInnerDiagonal normalized ∧
      (∀ bits, booleanHammingWeight bits % 2 = 1 →
        normalized bits = 0) := by
  let raw := caiFuFourMiddlePairFlippedTable 1 table
  let normalized := caiFuFourNormalizeVacuum raw
  have hrawVac : raw ![0,0,0,0] ≠ 0 := by
    simpa [raw, caiFuFourMiddlePairFlippedTable, caiFuPairFlipBit] using hPivot
  have hinner : caiFuFourInnerDet table =
      -caiFuFourOuterDet table := by
    have h := congrArg Neg.neg hOpposite
    simpa only [neg_neg] using h.symm
  have hrawOuter : caiFuFourOuterDet raw =
      -caiFuFourOuterDet table := by
    calc
      caiFuFourOuterDet raw =
          (1 : K) ^ 2 * caiFuFourInnerDet table :=
        caiFuFourMiddlePair_outerDet 1 table
      _ = -caiFuFourOuterDet table := by rw [hinner]; ring
  have hrawInner : caiFuFourInnerDet raw =
      caiFuFourOuterDet table := by
    calc
      caiFuFourInnerDet raw =
          (1 : K) ^ 2 * caiFuFourOuterDet table :=
        caiFuFourMiddlePair_innerDet 1 table
      _ = caiFuFourOuterDet table := by ring
  have hrawDiag : CaiFuFourInnerDiagonal raw :=
    caiFuFourMiddlePair_innerDiagonal_of_outerDiagonal table hB hC
  have hrawEven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      raw bits = 0 := caiFuFourMiddlePair_even 1 table heven
  change raw ![0,0,0,0] ≠ 0 ∧
      normalized ![0,0,0,0] = 1 ∧
      caiFuFourOuterDet normalized ≠ 0 ∧
      caiFuFourInnerDet normalized =
        -caiFuFourOuterDet normalized ∧
      CaiFuFourInnerDiagonal normalized ∧
      (∀ bits, booleanHammingWeight bits % 2 = 1 →
        normalized bits = 0)
  refine ⟨hrawVac, ?_, ?_, ?_, ?_, ?_⟩
  · change (raw ![0,0,0,0])⁻¹ * raw ![0,0,0,0] = 1
    exact inv_mul_cancel₀ hrawVac
  · change caiFuFourOuterDet (caiFuFourNormalizeVacuum raw) ≠ 0
    rw [caiFuFourNormalizeVacuum_outerDet, hrawOuter]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hrawVac))
      (neg_ne_zero.mpr hOuter)
  · change caiFuFourInnerDet (caiFuFourNormalizeVacuum raw) =
      -caiFuFourOuterDet (caiFuFourNormalizeVacuum raw)
    rw [caiFuFourNormalizeVacuum_outerDet,
      caiFuFourNormalizeVacuum_innerDet, hrawOuter, hrawInner]
    ring
  · rcases hrawDiag with ⟨h01, h10⟩
    constructor
    · change (raw ![0,0,0,0])⁻¹ * raw ![0,1,0,1] = 0
      rw [h01, mul_zero]
    · change (raw ![0,0,0,0])⁻¹ * raw ![1,0,1,0] = 0
      rw [h10, mul_zero]
  · intro bits hodd
    change (raw ![0,0,0,0])⁻¹ * raw bits = 0
    rw [hrawEven bits hodd, mul_zero]

end SymPlGH.Bridge
