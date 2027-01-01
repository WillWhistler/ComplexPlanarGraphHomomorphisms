module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTwoIndependentBlocks

/-!
# The unique independent primitive block in Cai–Fu Theorem 3.5

For two nonzero tables factored over a common partition, global
linear independence forces at least one block to contain independent
local factors. The two-block rank contradiction proves there is at
most one such block under the third-contraction relation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Ordinary linear independence of two function tables. -/
def CaiFuTablePairIndependent
    {K I : Type} [Field K] (first second : I → K) : Prop :=
  ∀ x y : K,
    (∀ i, x * first i + y * second i = 0) →
      x = 0 ∧ y = 0

/-- An exact common-block presentation of three Boolean tables,
including the pairwise antipodal support of their local factors. -/
structure CaiFuCommonPartitionPresentation
    {K Port : Type} [Field K] [Fintype Port]
    (first second third : (Port → Fin 2) → K) where
  partition : Setoid Port
  scalarFirst : K
  scalarSecond : K
  scalarThird : K
  factorFirst : (block : Quotient partition) →
    (caiFuPartitionPorts partition block → Fin 2) → K
  factorSecond : (block : Quotient partition) →
    (caiFuPartitionPorts partition block → Fin 2) → K
  factorThird : (block : Quotient partition) →
    (caiFuPartitionPorts partition block → Fin 2) → K
  first_eq : ∀ bits,
    first bits = scalarFirst *
      ∏ block : Quotient partition,
        factorFirst block (fun port => bits port.val)
  second_eq : ∀ bits,
    second bits = scalarSecond *
      ∏ block : Quotient partition,
        factorSecond block (fun port => bits port.val)
  third_eq : ∀ bits,
    third bits = scalarThird *
      ∏ block : Quotient partition,
        factorThird block (fun port => bits port.val)
  common_support : ∀ block : Quotient partition,
    ∃ alpha beta : caiFuPartitionPorts partition block → Fin 2,
      (∀ port, alpha port ≠ beta port) ∧
      (∀ bits, factorFirst block bits ≠ 0 →
        bits = alpha ∨ bits = beta) ∧
      (∀ bits, factorSecond block bits ≠ 0 →
        bits = alpha ∨ bits = beta) ∧
      (∀ bits, factorThird block bits ≠ 0 →
        bits = alpha ∨ bits = beta)

/-- The signature-level Lemma 2.25 witnesses can be packaged as an
explicit presentation for subsequent blockwise reasoning. -/
theorem CaiFuCommonAntipodalFactorization.presentation
    {K Port : Type} [Field K] [Fintype Port]
    {first second third : (Port → Fin 2) → K}
    (hcommon : CaiFuCommonAntipodalFactorization
      first second third) :
    Nonempty (CaiFuCommonPartitionPresentation
      first second third) := by
  obtain ⟨partition, scalarFirst, scalarSecond,
    scalarThird, factorFirst, factorSecond,
    factorThird, hfirst, hsecond, hthird,
    hsupport⟩ := hcommon
  exact ⟨⟨partition, scalarFirst, scalarSecond,
    scalarThird, factorFirst, factorSecond,
    factorThird, hfirst, hsecond, hthird,
    hsupport⟩⟩

/-- When the first function is nonzero, failure of linear
independence says that the second is a constant multiple of it. -/
theorem caiFuTablePair_proportional_of_not_independent
    {K I : Type} [Field K]
    (first second : I → K)
    (hfirstNonzero : ∃ i, first i ≠ 0)
    (hnotIndependent :
      ¬ CaiFuTablePairIndependent first second) :
    ∃ ratio : K, ∀ i, second i = ratio * first i := by
  classical
  unfold CaiFuTablePairIndependent at hnotIndependent
  push Not at hnotIndependent
  obtain ⟨x, y, hrelation, hnotZero⟩ := hnotIndependent
  obtain ⟨witness, hwitness⟩ := hfirstNonzero
  have hy : y ≠ 0 := by
    intro hyzero
    have hxzero : x = 0 := by
      have h := hrelation witness
      simp only [hyzero, zero_mul, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hwitness
    exact hnotZero hxzero hyzero
  refine ⟨-x / y, ?_⟩
  intro i
  have hys : y * second i = -(x * first i) := by
    linear_combination hrelation i
  calc
    second i = y⁻¹ * (y * second i) := by
      field_simp
    _ = y⁻¹ * (-(x * first i)) := by rw [hys]
    _ = (-x / y) * first i := by ring

/-- If every block's second factor is proportional to its first,
then the two global tables are linearly dependent, including their
presentation scalars. -/
theorem caiFuCommonPartition_globalDependent_of_localDependent
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (tableFirst tableSecond : (Port → Fin 2) → K)
    (scalarFirst scalarSecond : K)
    (factorFirst factorSecond :
      (block : Quotient partition) →
        (caiFuPartitionPorts partition block → Fin 2) → K)
    (hfactorFirst : ∀ bits : Port → Fin 2,
      tableFirst bits = scalarFirst *
        ∏ block : Quotient partition,
          factorFirst block (fun port => bits port.val))
    (hfactorSecond : ∀ bits : Port → Fin 2,
      tableSecond bits = scalarSecond *
        ∏ block : Quotient partition,
          factorSecond block (fun port => bits port.val))
    (hfirstNonzero : ∃ bits, tableFirst bits ≠ 0)
    (hnoIndependentBlock : ∀ block : Quotient partition,
      ¬ CaiFuTablePairIndependent
        (factorFirst block) (factorSecond block)) :
    ¬ CaiFuTablePairIndependent tableFirst tableSecond := by
  classical
  have hscalarFirst : scalarFirst ≠ 0 := by
    intro hzero
    obtain ⟨bits, hbits⟩ := hfirstNonzero
    apply hbits
    rw [hfactorFirst, hzero, zero_mul]
  have hlocal : ∀ block : Quotient partition,
      ∃ ratio : K, ∀ bits,
        factorSecond block bits =
          ratio * factorFirst block bits := by
    intro block
    apply caiFuTablePair_proportional_of_not_independent
      (factorFirst block) (factorSecond block)
    · exact caiFuCommonPartition_factorNonzero
        partition tableFirst scalarFirst factorFirst
          hfactorFirst hfirstNonzero block
    · exact hnoIndependentBlock block
  choose ratio hratio using hlocal
  have hglobal : ∀ bits : Port → Fin 2,
      scalarFirst * tableSecond bits =
        (scalarSecond * ∏ block : Quotient partition,
          ratio block) * tableFirst bits := by
    intro bits
    rw [hfactorFirst bits, hfactorSecond bits]
    simp_rw [hratio]
    rw [Finset.prod_mul_distrib]
    ring
  intro hglobalIndependent
  have hzero := hglobalIndependent
    (-(scalarSecond * ∏ block : Quotient partition,
      ratio block)) scalarFirst
    (by
      intro bits
      have h := hglobal bits
      linear_combination h)
  exact hscalarFirst hzero.2

/-- Global independence of the first two tables produces an
independent pair of local factors in their common partition. -/
theorem caiFuCommonPartition_existsIndependentBlock
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (tableFirst tableSecond : (Port → Fin 2) → K)
    (scalarFirst scalarSecond : K)
    (factorFirst factorSecond :
      (block : Quotient partition) →
        (caiFuPartitionPorts partition block → Fin 2) → K)
    (hfactorFirst : ∀ bits : Port → Fin 2,
      tableFirst bits = scalarFirst *
        ∏ block : Quotient partition,
          factorFirst block (fun port => bits port.val))
    (hfactorSecond : ∀ bits : Port → Fin 2,
      tableSecond bits = scalarSecond *
        ∏ block : Quotient partition,
          factorSecond block (fun port => bits port.val))
    (hfirstNonzero : ∃ bits, tableFirst bits ≠ 0)
    (hglobalIndependent :
      CaiFuTablePairIndependent tableFirst tableSecond) :
    ∃ block : Quotient partition,
      CaiFuTablePairIndependent
        (factorFirst block) (factorSecond block) := by
  classical
  by_contra hnone
  push Not at hnone
  exact (caiFuCommonPartition_globalDependent_of_localDependent
    partition tableFirst tableSecond
    scalarFirst scalarSecond factorFirst factorSecond
    hfactorFirst hfactorSecond hfirstNonzero hnone)
      hglobalIndependent

/-- Multiplying each member of an independent pair by a nonzero
presentation scalar preserves independence. -/
theorem caiFuTablePairIndependent_scale
    {K I : Type} [Field K]
    (first second : I → K)
    (scalarFirst scalarSecond : K)
    (hscalarFirst : scalarFirst ≠ 0)
    (hscalarSecond : scalarSecond ≠ 0)
    (hindependent : CaiFuTablePairIndependent
      first second) :
    CaiFuTablePairIndependent
      (fun i => scalarFirst * first i)
      (fun i => scalarSecond * second i) := by
  intro x y hrelation
  have hbase := hindependent
    (x * scalarFirst) (y * scalarSecond)
    (by
      intro i
      have h := hrelation i
      linear_combination h)
  exact ⟨(mul_eq_zero.mp hbase.1).resolve_right
      hscalarFirst,
    (mul_eq_zero.mp hbase.2).resolve_right
      hscalarSecond⟩

/-- Under Cai–Fu's three-contraction relation, the first two
nonzero, globally independent tables have exactly one block whose
local factor pair is independent. This is the structural conclusion
of the first case in Theorem 3.5. -/
theorem CaiFuCommonPartitionPresentation.unique_independent_block
    {K Port : Type} [Field K] [Fintype Port]
    {first second third : (Port → Fin 2) → K}
    (presentation : CaiFuCommonPartitionPresentation
      first second third)
    (hfirstNonzero : ∃ bits, first bits ≠ 0)
    (hsecondNonzero : ∃ bits, second bits ≠ 0)
    (hglobalIndependent :
      CaiFuTablePairIndependent first second)
    (a b c : K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hrelation : ∀ bits : Port → Fin 2,
      (b - a) * third bits =
        (b - c) * first bits +
          (c - a) * second bits) :
    ∃! block : Quotient presentation.partition,
      CaiFuTablePairIndependent
        (presentation.factorFirst block)
        (presentation.factorSecond block) := by
  classical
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
  obtain ⟨block, hblock⟩ :=
    caiFuCommonPartition_existsIndependentBlock
      presentation.partition first second
      presentation.scalarFirst presentation.scalarSecond
      presentation.factorFirst presentation.factorSecond
      presentation.first_eq presentation.second_eq
      hfirstNonzero hglobalIndependent
  refine ⟨block, hblock, ?_⟩
  intro other hother
  by_contra hne
  have hscaled := caiFuTablePairIndependent_scale
    (presentation.factorFirst block)
    (presentation.factorSecond block)
    presentation.scalarFirst presentation.scalarSecond
    hscalarFirst hscalarSecond hblock
  exact caiFuCommonPartition_twoIndependentBlocks_impossible
    presentation.partition first second third
    presentation.scalarFirst presentation.scalarSecond
    presentation.scalarThird
    presentation.factorFirst presentation.factorSecond
    presentation.factorThird
    presentation.first_eq presentation.second_eq
    presentation.third_eq presentation.common_support
    hfirstNonzero hsecondNonzero
    a b c hab hac hbc hrelation
    block other (Ne.symm hne) hscaled hother

/-- Combining Lemma 2.25 with the exact tensor contraction gives a
source-facing presentation with one and only one independent block. -/
theorem caiFuCompatibleTypes_uniqueIndependentBlock
    {K Port : Type} [Field K] [Fintype Port]
    (first second third : (Port → Fin 2) → K)
    (hfirstNonzero : ∃ bits, first bits ≠ 0)
    (hsecondNonzero : ∃ bits, second bits ≠ 0)
    (hthirdNonzero : ∃ bits, third bits ≠ 0)
    (hfirstSecond : CaiFuCompatibleType first second)
    (hfirstThird : CaiFuCompatibleType first third)
    (hsecondThird : CaiFuCompatibleType second third)
    (hglobalIndependent :
      CaiFuTablePairIndependent first second)
    (a b c : K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hrelation : ∀ bits : Port → Fin 2,
      (b - a) * third bits =
        (b - c) * first bits +
          (c - a) * second bits) :
    ∃ presentation : CaiFuCommonPartitionPresentation
        first second third,
      ∃! block : Quotient presentation.partition,
        CaiFuTablePairIndependent
          (presentation.factorFirst block)
          (presentation.factorSecond block) := by
  classical
  let hcommon :=
    caiFuCompatibleTypes_commonAntipodalFactorization
      first second third hfirstNonzero
      hsecondNonzero hthirdNonzero
      hfirstSecond hfirstThird hsecondThird
  obtain ⟨presentation⟩ := hcommon.presentation
  exact ⟨presentation,
    presentation.unique_independent_block
      hfirstNonzero hsecondNonzero
      hglobalIndependent a b c
      hab hac hbc hrelation⟩

end SymPlGH.Bridge
