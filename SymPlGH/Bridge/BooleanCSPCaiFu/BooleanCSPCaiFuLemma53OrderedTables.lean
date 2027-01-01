module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma53PhysicalPairFlip
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPairChordOriginalPortLift
/-!
# Cai–Fu Lemma 5.3: both ordered four-port table flips

The first pair `x2,x3` is adjacent. The second pair `x2,x4` uses the
two-chord paid path of Lemma 2.35. These algebraic identities do not
assert that the mixed-shore physical output is an all-right gadget.

For Theorem 5.5, the paper invokes Lemma 4.1 to obtain the double-one
row from a non-affine diagonal binary. That is a Turing/interpolation
claim; it does not by itself supply a fixed actual double-one boundary.
The source-paid path must also be extended from one selected right
occurrence to every occurrence of the new g or h label before this
algebraic normalization becomes the published language reduction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {K : Type} [Field K]

/-- The nonadjacent `x2,x4` flip from Cai–Fu Lemma 5.3. -/
def caiFuFourSecondPairFlippedTable
    (scalar : K) (table : (Fin 4 → Fin 2) → K)
    (bits : Fin 4 → Fin 2) : K :=
  scalar * table ![bits 0, caiFuPairFlipBit (bits 1),
    bits 2, caiFuPairFlipBit (bits 3)]

/-- Each determinant changes sign under the second flip because the
columns are reversed. -/
theorem caiFuFourSecondPair_outerDet
    (scalar : K) (table : (Fin 4 → Fin 2) → K) :
    caiFuFourOuterDet (caiFuFourSecondPairFlippedTable scalar table) =
      -(scalar ^ 2) * caiFuFourInnerDet table := by
  simp [caiFuFourOuterDet, caiFuFourInnerDet,
    caiFuFourSecondPairFlippedTable, caiFuPairFlipBit]
  ring

/-- The inner determinant of the second-pair flipped quaternary table is `-scalar²` times the outer
    determinant of the table. -/
theorem caiFuFourSecondPair_innerDet
    (scalar : K) (table : (Fin 4 → Fin 2) → K) :
    caiFuFourInnerDet (caiFuFourSecondPairFlippedTable scalar table) =
      -(scalar ^ 2) * caiFuFourOuterDet table := by
  simp [caiFuFourOuterDet, caiFuFourInnerDet,
    caiFuFourSecondPairFlippedTable, caiFuPairFlipBit]
  ring

/-- Both published flips preserve nonmatchgate determinant inequality
under a nonzero projective scale. The second flip keeps the sign of
the original defect. -/
theorem caiFuFourSecondPair_detDefect
    (scalar : K) (table : (Fin 4 → Fin 2) → K) :
    caiFuFourOuterDet (caiFuFourSecondPairFlippedTable scalar table) -
      caiFuFourInnerDet (caiFuFourSecondPairFlippedTable scalar table) =
      scalar ^ 2 *
        (caiFuFourOuterDet table - caiFuFourInnerDet table) := by
  rw [caiFuFourSecondPair_outerDet,
    caiFuFourSecondPair_innerDet]
  ring

/-- Package an arbitrary ordered four-port table as one signature.
This is only a numerical fixed-language symbol, not an actual gadget. -/
def caiFuFourTableSignature
    (table : (Fin 4 → Fin 2) → K) : Statement.Signature K 2 where
  arity := 4
  table := table

/-- In the zero outer-determinant case, nonmatchgate inequality
forces a nonzero inner determinant, hence one of the two source
vacuum entries reached by Lemma 5.3 is nonzero. -/
theorem caiFuFour_innerPivot_of_zeroOuter
    (table : (Fin 4 → Fin 2) → K)
    (houter : caiFuFourOuterDet table = 0)
    (hdefect : caiFuFourOuterDet table -
      caiFuFourInnerDet table ≠ 0) :
    caiFuFourInnerDet table ≠ 0 ∧
      (table ![0,1,1,0] ≠ 0 ∨ table ![0,1,0,1] ≠ 0) := by
  have hinner : caiFuFourInnerDet table ≠ 0 := by
    intro hzero
    exact hdefect (by rw [houter, hzero]; ring)
  refine ⟨hinner, ?_⟩
  by_contra h
  push Not at h
  exact hinner (by simp [caiFuFourInnerDet, h.1, h.2])

/-- The three source tables `f`, `flip(x2,x3) f`, and
`flip(x2,x4) f` contain a nonzero-vacuum, nonsingular-outer,
nonmatchgate member. This is the algebraic pivot used before
Cai–Fu Lemma 5.4; it does not construct a new all-right gadget. -/
theorem caiFuFour_chooseNonzeroOuterPivot
    (table : (Fin 4 → Fin 2) → K)
    (hvacuum : table ![0,0,0,0] ≠ 0)
    (hdefect : caiFuFourOuterDet table -
      caiFuFourInnerDet table ≠ 0) :
    ∃ target : (Fin 4 → Fin 2) → K,
      (target = table ∨
        target = caiFuFourMiddlePairFlippedTable 1 table ∨
        target = caiFuFourSecondPairFlippedTable 1 table) ∧
      target ![0,0,0,0] ≠ 0 ∧
      caiFuFourOuterDet target ≠ 0 ∧
      caiFuFourOuterDet target -
        caiFuFourInnerDet target ≠ 0 := by
  by_cases houter : caiFuFourOuterDet table = 0
  · obtain ⟨hinner, hpivot⟩ :=
      caiFuFour_innerPivot_of_zeroOuter table houter hdefect
    rcases hpivot with hmiddle | hsecond
    · refine ⟨caiFuFourMiddlePairFlippedTable 1 table,
        Or.inr (Or.inl rfl), ?_, ?_, ?_⟩
      · simpa [caiFuFourMiddlePairFlippedTable,
          caiFuPairFlipBit] using hmiddle
      · simpa only [caiFuFourMiddlePair_outerDet, one_pow,
          one_mul] using hinner
      · rw [caiFuFourMiddlePair_detDefect]
        simpa only [one_pow, neg_one_mul] using
          (neg_ne_zero.mpr hdefect)
    · refine ⟨caiFuFourSecondPairFlippedTable 1 table,
        Or.inr (Or.inr rfl), ?_, ?_, ?_⟩
      · simpa [caiFuFourSecondPairFlippedTable,
          caiFuPairFlipBit] using hsecond
      · rw [caiFuFourSecondPair_outerDet]
        simpa using hinner
      · rw [caiFuFourSecondPair_detDefect]
        simpa using hdefect
  · exact ⟨table, Or.inl rfl, hvacuum, houter, hdefect⟩

/-- Complementing two ordered Boolean ports preserves support
parity, including both adjacent and nonadjacent pairs. -/
private theorem caiFuFour_middlePair_preservesParity :
    ∀ bits : Fin 4 → Fin 2,
      booleanHammingWeight
        ![bits 0, caiFuPairFlipBit (bits 1),
          caiFuPairFlipBit (bits 2), bits 3] % 2 =
        booleanHammingWeight bits % 2 := by decide

private theorem caiFuFour_secondPair_preservesParity :
    ∀ bits : Fin 4 → Fin 2,
      booleanHammingWeight
        ![bits 0, caiFuPairFlipBit (bits 1),
          bits 2, caiFuPairFlipBit (bits 3)] % 2 =
        booleanHammingWeight bits % 2 := by decide

/-- Both Lemma 5.3 flips retain the even-parity support condition. -/
theorem caiFuFourMiddlePair_even
    (scalar : K) (table : (Fin 4 → Fin 2) → K)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      table bits = 0)
    (bits : Fin 4 → Fin 2)
    (hodd : booleanHammingWeight bits % 2 = 1) :
    caiFuFourMiddlePairFlippedTable scalar table bits = 0 := by
  simp only [caiFuFourMiddlePairFlippedTable]
  rw [heven _ (by rw [caiFuFour_middlePair_preservesParity bits]; exact hodd)]
  simp

/-- Flipping the second pair of an even quaternary table gives a table that vanishes on every word
    of odd weight. -/
theorem caiFuFourSecondPair_even
    (scalar : K) (table : (Fin 4 → Fin 2) → K)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      table bits = 0)
    (bits : Fin 4 → Fin 2)
    (hodd : booleanHammingWeight bits % 2 = 1) :
    caiFuFourSecondPairFlippedTable scalar table bits = 0 := by
  simp only [caiFuFourSecondPairFlippedTable]
  rw [heven _ (by rw [caiFuFour_secondPair_preservesParity bits]; exact hodd)]
  simp

/-- Projective normalization of an ordered four-port table. -/
def caiFuFourNormalizeVacuum
    (table : (Fin 4 → Fin 2) → K) :
    (Fin 4 → Fin 2) → K :=
  fun bits => (table ![0,0,0,0])⁻¹ * table bits

/-- Both determinant blocks scale by the same inverse vacuum square. -/
theorem caiFuFourNormalizeVacuum_outerDet
    (table : (Fin 4 → Fin 2) → K) :
    caiFuFourOuterDet (caiFuFourNormalizeVacuum table) =
      (table ![0,0,0,0])⁻¹ ^ 2 * caiFuFourOuterDet table := by
  simp [caiFuFourOuterDet, caiFuFourNormalizeVacuum]
  ring

/-- Normalising the vacuum of a four-port table scales its inner determinant by the inverse square
    of the vacuum value. -/
theorem caiFuFourNormalizeVacuum_innerDet
    (table : (Fin 4 → Fin 2) → K) :
    caiFuFourInnerDet (caiFuFourNormalizeVacuum table) =
      (table ![0,0,0,0])⁻¹ ^ 2 * caiFuFourInnerDet table := by
  simp [caiFuFourInnerDet, caiFuFourNormalizeVacuum]
  ring

/-- The selected table can be normalized to vacuum one while
retaining nonsingular outer block and nonzero matchgate defect. -/
theorem caiFuFour_chooseNormalizedOuterPivot
    (table : (Fin 4 → Fin 2) → K)
    (hvacuum : table ![0,0,0,0] ≠ 0)
    (hdefect : caiFuFourOuterDet table -
      caiFuFourInnerDet table ≠ 0) :
    ∃ raw : (Fin 4 → Fin 2) → K,
      (raw = table ∨
        raw = caiFuFourMiddlePairFlippedTable 1 table ∨
        raw = caiFuFourSecondPairFlippedTable 1 table) ∧
      raw ![0,0,0,0] ≠ 0 ∧
      let normalized := caiFuFourNormalizeVacuum raw
      normalized ![0,0,0,0] = 1 ∧
      caiFuFourOuterDet normalized ≠ 0 ∧
      caiFuFourOuterDet normalized -
        caiFuFourInnerDet normalized ≠ 0 := by
  obtain ⟨raw, hkind, hrawVac, hrawOuter, hrawDefect⟩ :=
    caiFuFour_chooseNonzeroOuterPivot table hvacuum hdefect
  refine ⟨raw, hkind, hrawVac, ?_⟩
  dsimp only
  have hscale : (raw ![0,0,0,0])⁻¹ ≠ 0 := inv_ne_zero hrawVac
  refine ⟨?_, ?_, ?_⟩
  · simp [caiFuFourNormalizeVacuum, inv_mul_cancel₀ hrawVac]
  · rw [caiFuFourNormalizeVacuum_outerDet]
    exact mul_ne_zero (pow_ne_zero 2 hscale) hrawOuter
  · rw [caiFuFourNormalizeVacuum_outerDet,
      caiFuFourNormalizeVacuum_innerDet]
    rw [← mul_sub]
    exact mul_ne_zero (pow_ne_zero 2 hscale) hrawDefect

/-- Lemma 5.3's full algebraic preparation for Theorem 5.5:
from an even nonmatchgate four-port table with nonzero vacuum,
choose either the original or one of the two ordered flips, then
normalize to vacuum one. The even support survives all choices. -/
theorem caiFuFour_chooseNormalizedEvenOuterPivot
    (table : (Fin 4 → Fin 2) → K)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      table bits = 0)
    (hvacuum : table ![0,0,0,0] ≠ 0)
    (hdefect : caiFuFourOuterDet table -
      caiFuFourInnerDet table ≠ 0) :
    ∃ raw : (Fin 4 → Fin 2) → K,
      (raw = table ∨
        raw = caiFuFourMiddlePairFlippedTable 1 table ∨
        raw = caiFuFourSecondPairFlippedTable 1 table) ∧
      raw ![0,0,0,0] ≠ 0 ∧
      let normalized := caiFuFourNormalizeVacuum raw
      normalized ![0,0,0,0] = 1 ∧
      caiFuFourOuterDet normalized ≠ 0 ∧
      caiFuFourOuterDet normalized -
        caiFuFourInnerDet normalized ≠ 0 ∧
      ∀ bits, booleanHammingWeight bits % 2 = 1 →
        normalized bits = 0 := by
  obtain ⟨raw, hkind, hrawVac, hnormVac, hnormOuter,
    hnormDefect⟩ :=
    caiFuFour_chooseNormalizedOuterPivot table hvacuum hdefect
  refine ⟨raw, hkind, hrawVac, hnormVac, hnormOuter,
    hnormDefect, ?_⟩
  have hrawEven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      raw bits = 0 := by
    rcases hkind with horiginal | hmiddle | hsecond
    · subst raw
      exact heven
    · subst raw
      exact caiFuFourMiddlePair_even 1 table heven
    · subst raw
      exact caiFuFourSecondPair_even 1 table heven
  intro bits hodd
  simp [caiFuFourNormalizeVacuum, hrawEven bits hodd]

end SymPlGH.Bridge
