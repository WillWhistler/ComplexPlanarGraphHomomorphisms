module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55SelectedRegularQuery

/-!
# The zero-top branch of Cai–Fu Theorem 5.5

When the selected even four-port table has top entry `d = 0`, its
nonzero outer determinant forces `bc ≠ 0`. The paper uses the same
ordered two-copy chord construction with weight `-2/(bc)`. Its child
has nonzero vacuum and top entries, and remains outside the
matchgate determinant equation. The opposite-determinant subcase is
subsequently handled by Lemma 5.4; this file stops at that exact
branch point.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu SymPlGH.Reduction.Exact

variable {K : Type} [Field K] [CharZero K]

/-- The ordered chord weight in the paper's `d = 0` case. -/
def caiFuFourZeroTopChordWeight (table : (Fin 4 → Fin 2) → K) : K :=
  -(2 : K) *
    (table ![0,0,1,1] * table ![1,1,0,0])⁻¹

/-- Exact zero-top matrix entries and the nonzero values needed for
the subsequent `d ≠ 0` or opposite-determinant branch. -/
theorem caiFuFourZeroTopChord_entries
    (table : (Fin 4 → Fin 2) → K)
    (hVac : table ![0,0,0,0] = 1)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      table bits = 0)
    (hTop : table ![1,1,1,1] = 0)
    (hOuter : caiFuFourOuterDet table ≠ 0) :
    let z := caiFuFourZeroTopChordWeight table
    let child := caiFuFourRegularChordChild table z
    child ![0,0,0,0] = -1 ∧
      child ![0,0,1,1] = table ![0,0,1,1] ∧
      child ![1,1,0,0] = table ![1,1,0,0] ∧
      child ![1,1,1,1] =
        table ![0,0,1,1] * table ![1,1,0,0] ∧
      child ![0,0,0,0] ≠ 0 ∧
      child ![1,1,1,1] ≠ 0 := by
  let b := table ![0,0,1,1]
  let c := table ![1,1,0,0]
  have hOuterEq : caiFuFourOuterDet table = -(b * c) := by
    simp [caiFuFourOuterDet, b, c, hVac, hTop]
  have hbc : b * c ≠ 0 := by
    intro h
    apply hOuter
    rw [hOuterEq, h]
    ring
  obtain ⟨h0, h1, h2, h3⟩ :=
    caiFuFourRegularChordChild_outerEntries table
      (caiFuFourZeroTopChordWeight table) hVac heven
  have hz : caiFuFourZeroTopChordWeight table = -(2 : K) * (b * c)⁻¹ := rfl
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0, hz]
    change 1 + (-(2 : K) * (b * c)⁻¹) * b * c = -1
    calc
      _ = 1 + (-(2 : K)) * ((b * c)⁻¹ * (b * c)) := by ring
      _ = -1 := by rw [inv_mul_cancel₀ hbc]; ring
  · rw [h1, hz, hTop]
    ring
  · rw [h2, hz, hTop]
    ring
  · rw [h3, hz, hTop]
    ring
  · rw [h0, hz]
    have hh : 1 + (-(2 : K) * (b * c)⁻¹) * b * c = -1 := by
      calc
        _ = 1 + (-(2 : K)) * ((b * c)⁻¹ * (b * c)) := by ring
        _ = -1 := by rw [inv_mul_cancel₀ hbc]; ring
    rw [hh]
    exact neg_ne_zero.mpr one_ne_zero
  · rw [h3, hz, hTop]
    simp only [mul_zero, add_zero]
    change c * b ≠ 0
    simpa only [mul_comm] using hbc

/-- The `d = 0` child stays outside the matchgate determinant
equation. The extra equality `det A' = -det B'` is deliberately left
for the published Lemma 5.4 branch. -/
theorem caiFuFourZeroTopChord_nonmatchgate
    (table : (Fin 4 → Fin 2) → K)
    (hVac : table ![0,0,0,0] = 1)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      table bits = 0)
    (hTop : table ![1,1,1,1] = 0)
    (hOuter : caiFuFourOuterDet table ≠ 0)
    (hDifferent : caiFuFourOuterDet table ≠ caiFuFourInnerDet table)
    (hOpposite : caiFuFourOuterDet table ≠ -caiFuFourInnerDet table) :
    let child := caiFuFourRegularChordChild table
      (caiFuFourZeroTopChordWeight table)
    child ![0,0,0,0] ≠ 0 ∧
      child ![1,1,1,1] ≠ 0 ∧
      caiFuFourOuterDet child ≠ 0 ∧
      caiFuFourOuterDet child - caiFuFourInnerDet child ≠ 0 ∧
      (∀ bits, booleanHammingWeight bits % 2 = 1 → child bits = 0) := by
  let b := table ![0,0,1,1]
  let c := table ![1,1,0,0]
  have hOuterEq : caiFuFourOuterDet table = -(b * c) := by
    simp [caiFuFourOuterDet, b, c, hVac, hTop]
  have hbc : b * c ≠ 0 := by
    intro h
    apply hOuter
    rw [hOuterEq, h]
    ring
  have hz : caiFuFourZeroTopChordWeight table ≠ 0 := by
    unfold caiFuFourZeroTopChordWeight
    exact mul_ne_zero (neg_ne_zero.mpr (by norm_num : (2 : K) ≠ 0))
      (inv_ne_zero hbc)
  have hsq : (caiFuFourOuterDet table) ^ 2 ≠
      (caiFuFourInnerDet table) ^ 2 := by
    intro heq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with heq | heq
    · exact hDifferent heq
    · exact hOpposite heq
  obtain ⟨_, _, _, _, hvac, htop⟩ :=
    caiFuFourZeroTopChord_entries table hVac heven hTop hOuter
  dsimp only at hvac htop ⊢
  refine ⟨hvac, htop, ?_, ?_, ?_⟩
  · rw [caiFuFourRegularChordChild_outerDet table _ hVac heven]
    exact mul_ne_zero hz (pow_ne_zero 2 hOuter)
  · rw [caiFuFourRegularChordChild_outerDet table _ hVac heven,
      caiFuFourRegularChordChild_innerDet table _ heven, ← mul_sub]
    exact mul_ne_zero hz (sub_ne_zero.mpr hsq)
  · exact caiFuFourRegularChordChild_even table _ heven

/-- Vacuum normalization of the zero-top child retains its nonzero
top, nonsingular outer block and matchgate defect. Its vacuum is one,
so it is the exact input for the subsequent regular or Lemma 5.4
branch. -/
theorem caiFuFourZeroTopChord_normalized
    (table : (Fin 4 → Fin 2) → K)
    (hVac : table ![0,0,0,0] = 1)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      table bits = 0)
    (hTop : table ![1,1,1,1] = 0)
    (hOuter : caiFuFourOuterDet table ≠ 0)
    (hDifferent : caiFuFourOuterDet table ≠ caiFuFourInnerDet table)
    (hOpposite : caiFuFourOuterDet table ≠ -caiFuFourInnerDet table) :
    let child := caiFuFourRegularChordChild table
      (caiFuFourZeroTopChordWeight table)
    let normalized := caiFuFourNormalizeVacuum child
    normalized ![0,0,0,0] = 1 ∧
      normalized ![1,1,1,1] ≠ 0 ∧
      caiFuFourOuterDet normalized ≠ 0 ∧
      caiFuFourOuterDet normalized - caiFuFourInnerDet normalized ≠ 0 ∧
      (∀ bits, booleanHammingWeight bits % 2 = 1 →
        normalized bits = 0) := by
  let child := caiFuFourRegularChordChild table
    (caiFuFourZeroTopChordWeight table)
  obtain ⟨hchildVac, hchildTop, hchildOuter, hchildDefect, hchildEven⟩ :=
    caiFuFourZeroTopChord_nonmatchgate table hVac heven hTop hOuter
      hDifferent hOpposite
  have hscale : (child ![0,0,0,0])⁻¹ ≠ 0 := inv_ne_zero hchildVac
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [caiFuFourNormalizeVacuum, inv_mul_cancel₀ hchildVac]
  · simp only [caiFuFourNormalizeVacuum]
    exact mul_ne_zero hscale hchildTop
  · rw [caiFuFourNormalizeVacuum_outerDet]
    exact mul_ne_zero (pow_ne_zero 2 hscale) hchildOuter
  · rw [caiFuFourNormalizeVacuum_outerDet,
      caiFuFourNormalizeVacuum_innerDet, ← mul_sub]
    exact mul_ne_zero (pow_ne_zero 2 hscale) hchildDefect
  · intro bits hodd
    simp [caiFuFourNormalizeVacuum, hchildEven bits hodd]

/-- Paid all-occurrence use of a vacuum-normalized chord child. The
nonzero physical vacuum is charged once per inserted child row; every
diagonal chord label is then interpolated away. -/
theorem cai_fu_regular_chord_normalized_paid_finite_query
    (Q : Presentation 2)
    (source : PaletteFormalBoundary Q.palette (fun _ : Fin 4 => false))
    (caps : ActualEqualityCaps Q.palette)
    (resources : CaiFuLemma53InterpolationResources Q)
    (z : Q.K)
    (hchildVac : caiFuFourRegularChordChild source.sourceValue z
      ![0,0,0,0] ≠ 0) :
    let diag := guoWilliamsMarkedDiagonalSignature (1 : Q.K) z
    let child := caiFuFourRegularChordChild source.sourceValue z
    let childSig := caiFuFourTableSignature (caiFuFourNormalizeVacuum child)
    Nonempty (StructuredFiniteQuery
      (planeInputBitEncoding ((Q.extend [] [diag]).extend [] [childSig]))
      (planeInputBitEncoding Q)
      (valueBitEncoding Q) (valueBitEncoding Q)
      (planarHolantTarget ((Q.extend [] [diag]).extend [] [childSig]))
      (planarHolantTarget Q)) := by
  let diag := guoWilliamsMarkedDiagonalSignature (1 : Q.K) z
  let child := caiFuFourRegularChordChild source.sourceValue z
  let childSig := caiFuFourTableSignature (caiFuFourNormalizeVacuum child)
  let physical := caiFuFourRegularChordFromMarked caps source z
  have hphysical : ∀ bits : Fin childSig.arity → Fin 2,
      physical.sourceValue bits =
        child ![0,0,0,0] * childSig.table bits := by
    intro bits
    change Fin 4 → Fin 2 at bits
    change physical.sourceValue bits =
      child ![0,0,0,0] * caiFuFourNormalizeVacuum child bits
    rw [caiFuFourRegularChordFromMarked_value]
    change child bits =
      child ![0,0,0,0] * ((child ![0,0,0,0])⁻¹ * child bits)
    rw [← mul_assoc, mul_inv_cancel₀ hchildVac, one_mul]
  let removeChild := caiFuRightSignatureStructuredFiniteQuery
    (Q.extend [] [diag]) childSig physical (child ![0,0,0,0])
    hchildVac hphysical
  obtain ⟨removeDiag⟩ := cai_fu_parity_diagonal_interpolation_finite_query
    Q 1 z resources.parity resources.wire resources.cap
    resources.scale resources.ratio resources.scaleNonzero
    resources.ratioNonzero resources.ratioFourth
    resources.parityValue resources.wireValue resources.capValue
  exact ⟨removeDiag.comp removeChild⟩

end SymPlGH.Bridge
