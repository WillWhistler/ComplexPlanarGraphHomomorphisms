module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOneBlockContraction

/-!
# Cai–Fu Theorem 3.5: extracting the retained binary core

After all other common blocks have been contracted, the retained
block is supported on an antipodal pair. Contracting all but one of
its physical ports against `[1,1]` reads the two antipodal entries
without cancellation. Hence an independent pair of retained factor
tables remains independent as a pair of unary vectors.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Every monomial in a tail contraction against `[1,1]` has
coefficient one. -/
theorem caiFuFiniteBlockTailWeight_one
    {K Port : Type} [Field K] [Fintype Port]
    (anchor : Port) (bits : Port → Fin 2) :
    caiFuFiniteBlockTailWeight anchor (1 : K) bits = 1 := by
  classical
  unfold caiFuFiniteBlockTailWeight
  simp

/-- The `[1,1]` tail contraction of an antipodal table reads its
value at either antipodal pattern in the corresponding anchor slice. -/
theorem caiFuFiniteBlockTailUnary_atAntipodes
    {K Port : Type} [Field K] [Fintype Port]
    (table : (Port → Fin 2) → K)
    (alpha beta : Port → Fin 2)
    (anchor : Port)
    (hanchor : alpha anchor ≠ beta anchor)
    (hsupport : ∀ bits, table bits ≠ 0 →
      bits = alpha ∨ bits = beta) :
    caiFuFiniteBlockTailUnary table anchor 1
        (alpha anchor) = table alpha ∧
      caiFuFiniteBlockTailUnary table anchor 1
        (beta anchor) = table beta := by
  constructor
  · rw [caiFuFiniteBlockTailUnary_atSupport
      table alpha beta anchor 1 hanchor hsupport,
      caiFuFiniteBlockTailWeight_one, one_mul]
  · have hsupport' : ∀ bits, table bits ≠ 0 →
        bits = beta ∨ bits = alpha := by
      intro bits hnonzero
      exact (hsupport bits hnonzero).symm
    rw [caiFuFiniteBlockTailUnary_atSupport
      table beta alpha anchor 1 hanchor.symm hsupport',
      caiFuFiniteBlockTailWeight_one, one_mul]

/-- If two tables are supported on the same antipodal pair, their
linear independence survives contracting every port but one with
`[1,1]`. This is the two-column independence used in the binary
matrix step of Cai–Fu Theorem 3.5. -/
theorem caiFuAntipodalPair_tailUnary_independent
    {K Port : Type} [Field K] [Fintype Port]
    (first second : (Port → Fin 2) → K)
    (alpha beta : Port → Fin 2)
    (anchor : Port)
    (hanchor : alpha anchor ≠ beta anchor)
    (hfirstSupport : ∀ bits, first bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (hsecondSupport : ∀ bits, second bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (hindependent :
      CaiFuTablePairIndependent first second) :
    CaiFuTablePairIndependent
      (caiFuFiniteBlockTailUnary first anchor 1)
      (caiFuFiniteBlockTailUnary second anchor 1) := by
  obtain ⟨hfirstAlpha, hfirstBeta⟩ :=
    caiFuFiniteBlockTailUnary_atAntipodes
      first alpha beta anchor hanchor hfirstSupport
  obtain ⟨hsecondAlpha, hsecondBeta⟩ :=
    caiFuFiniteBlockTailUnary_atAntipodes
      second alpha beta anchor hanchor hsecondSupport
  intro x y hrelation
  have hα : x * first alpha + y * second alpha = 0 := by
    simpa [hfirstAlpha, hsecondAlpha] using
      hrelation (alpha anchor)
  have hβ : x * first beta + y * second beta = 0 := by
    simpa [hfirstBeta, hsecondBeta] using
      hrelation (beta anchor)
  apply hindependent x y
  intro bits
  by_cases hfirst : first bits = 0
  · by_cases hsecond : second bits = 0
    · simp [hfirst, hsecond]
    rcases hsecondSupport bits hsecond with hαBits | hβBits
    · simpa [hαBits] using hα
    · simpa [hβBits] using hβ
  · rcases hfirstSupport bits hfirst with hαBits | hβBits
    · simpa [hαBits] using hα
    · simpa [hβBits] using hβ

/-- Tail contraction commutes with multiplying the entire block
table by a scalar. -/
theorem caiFuFiniteBlockTailUnary_const_mul
    {K Port : Type} [Field K] [Fintype Port]
    (table : (Port → Fin 2) → K)
    (scalar : K) (anchor : Port) (u : K)
    (state : Fin 2) :
    caiFuFiniteBlockTailUnary
        (fun bits => scalar * table bits)
        anchor u state =
      scalar * caiFuFiniteBlockTailUnary
        table anchor u state := by
  classical
  unfold caiFuFiniteBlockTailUnary
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro bits _
  ring

/-- After closing all irrelevant common blocks, the two retained
physical tables remain independent when all but one retained port is
contracted with `[1,1]`. The nonzero presentation and shrink scalars
are included in the proof. -/
theorem CaiFuCommonPartitionPresentation.binary_core_independent
    {K Port : Type} [Field K] [Fintype Port]
    {first second third : (Port → Fin 2) → K}
    (presentation : CaiFuCommonPartitionPresentation
      first second third)
    (hfirstNonzero : ∃ bits, first bits ≠ 0)
    (hsecondNonzero : ∃ bits, second bits ≠ 0)
    (retained : Quotient presentation.partition)
    (hretainedIndependent : CaiFuTablePairIndependent
      (presentation.factorFirst retained)
      (presentation.factorSecond retained))
    (anchor : (block : Quotient presentation.partition) →
      caiFuPartitionPorts presentation.partition block)
    (initial final : Quotient presentation.partition → K)
    (hfirstScalar :
      caiFuOtherBlockShrinkScalar presentation.partition
        presentation.factorFirst retained
        anchor initial final ≠ 0)
    (hsecondScalar :
      caiFuOtherBlockShrinkScalar presentation.partition
        presentation.factorSecond retained
        anchor initial final ≠ 0) :
    CaiFuTablePairIndependent
      (caiFuFiniteBlockTailUnary
        (caiFuOneBlockContractedTable
          presentation.partition first retained
          anchor initial final)
        (anchor retained) 1)
      (caiFuFiniteBlockTailUnary
        (caiFuOneBlockContractedTable
          presentation.partition second retained
          anchor initial final)
        (anchor retained) 1) := by
  classical
  obtain ⟨alpha, beta, hantipodal,
    hfirstSupport, hsecondSupport, _⟩ :=
    presentation.common_support retained
  have htailIndependent :=
    caiFuAntipodalPair_tailUnary_independent
      (presentation.factorFirst retained)
      (presentation.factorSecond retained)
      alpha beta (anchor retained)
      (hantipodal (anchor retained))
      hfirstSupport hsecondSupport hretainedIndependent
  have hscalarFirst : presentation.scalarFirst ≠ 0 := by
    intro hzero
    obtain ⟨bits, hbits⟩ := hfirstNonzero
    apply hbits
    rw [presentation.first_eq, hzero, zero_mul]
  have hscalarSecond : presentation.scalarSecond ≠ 0 := by
    intro hzero
    obtain ⟨bits, hbits⟩ := hsecondNonzero
    apply hbits
    rw [presentation.second_eq, hzero, zero_mul]
  let firstCoefficient := presentation.scalarFirst *
    caiFuOtherBlockShrinkScalar presentation.partition
      presentation.factorFirst retained
      anchor initial final
  let secondCoefficient := presentation.scalarSecond *
    caiFuOtherBlockShrinkScalar presentation.partition
      presentation.factorSecond retained
      anchor initial final
  have hscaled := caiFuTablePairIndependent_scale
    (caiFuFiniteBlockTailUnary
      (presentation.factorFirst retained)
      (anchor retained) 1)
    (caiFuFiniteBlockTailUnary
      (presentation.factorSecond retained)
      (anchor retained) 1)
    firstCoefficient secondCoefficient
    (mul_ne_zero hscalarFirst hfirstScalar)
    (mul_ne_zero hscalarSecond hsecondScalar)
    htailIndependent
  have hfirstEq : ∀ state : Fin 2,
      caiFuFiniteBlockTailUnary
        (caiFuOneBlockContractedTable
          presentation.partition first retained
          anchor initial final)
        (anchor retained) 1 state =
      firstCoefficient *
        caiFuFiniteBlockTailUnary
          (presentation.factorFirst retained)
          (anchor retained) 1 state := by
    intro state
    have htable :
        caiFuOneBlockContractedTable
          presentation.partition first retained
          anchor initial final =
        fun bits => firstCoefficient *
          presentation.factorFirst retained bits := by
      funext bits
      rw [caiFuOneBlockContractedTable_eq_factor
        presentation.partition first
        presentation.scalarFirst presentation.factorFirst
        presentation.first_eq retained anchor
        initial final bits]
      dsimp [firstCoefficient]
      ring
    rw [htable]
    exact caiFuFiniteBlockTailUnary_const_mul
      (presentation.factorFirst retained)
      firstCoefficient (anchor retained) 1 state
  have hsecondEq : ∀ state : Fin 2,
      caiFuFiniteBlockTailUnary
        (caiFuOneBlockContractedTable
          presentation.partition second retained
          anchor initial final)
        (anchor retained) 1 state =
      secondCoefficient *
        caiFuFiniteBlockTailUnary
          (presentation.factorSecond retained)
          (anchor retained) 1 state := by
    intro state
    have htable :
        caiFuOneBlockContractedTable
          presentation.partition second retained
          anchor initial final =
        fun bits => secondCoefficient *
          presentation.factorSecond retained bits := by
      funext bits
      rw [caiFuOneBlockContractedTable_eq_factor
        presentation.partition second
        presentation.scalarSecond presentation.factorSecond
        presentation.second_eq retained anchor
        initial final bits]
      dsimp [secondCoefficient]
      ring
    rw [htable]
    exact caiFuFiniteBlockTailUnary_const_mul
      (presentation.factorSecond retained)
      secondCoefficient (anchor retained) 1 state
  intro x y hrelation
  apply hscaled x y
  intro state
  simpa only [← hfirstEq state,
    ← hsecondEq state] using hrelation state

end SymPlGH.Bridge
