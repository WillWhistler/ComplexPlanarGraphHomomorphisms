module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTwoRetainedBlockTensorIdentity

/-!
# Cai–Fu Theorem 3.5: at most one independent common block

The common antipodal factorization of Lemma 2.25 yields the exact
two-block tensor relation. If two different blocks each contain an
independent pair of first and second factors, the finite contraction
and rank obstruction give a contradiction. The presentation scalars
are absorbed into the first retained block.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- A nonzero globally factored table has a nonzero local factor on
every block of its partition. -/
theorem caiFuCommonPartition_factorNonzero
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (table : (Port → Fin 2) → K)
    (scalar : K)
    (factor : (block : Quotient partition) →
      (caiFuPartitionPorts partition block → Fin 2) → K)
    (hfactor : ∀ bits : Port → Fin 2,
      table bits = scalar *
        ∏ block : Quotient partition,
          factor block (fun port => bits port.val))
    (hnonzero : ∃ bits, table bits ≠ 0)
    (block : Quotient partition) :
    ∃ localBits, factor block localBits ≠ 0 := by
  classical
  obtain ⟨bits, hbits⟩ := hnonzero
  refine ⟨fun port => bits port.val, ?_⟩
  have hproduct :
      (∏ block : Quotient partition,
        factor block (fun port => bits port.val)) ≠ 0 := by
    intro hzero
    apply hbits
    rw [hfactor, hzero, mul_zero]
  exact (Finset.prod_ne_zero_iff.mp hproduct) block
    (Finset.mem_univ block)

/-- A factor supported on the two common antipodal assignments
gives a nonzero two-entry vector on every non-retained block.
Retained blocks carry the nonzero vector `[1,0]`. -/
theorem caiFuOtherBlockVector_nonzero
    {K Port : Type} [Field K]
    (partition : Setoid Port)
    (first second : Quotient partition)
    (factor : (block : Quotient partition) →
      (caiFuPartitionPorts partition block → Fin 2) → K)
    (alpha beta : (block : Quotient partition) →
      caiFuPartitionPorts partition block → Fin 2)
    (hsupport : ∀ block localBits,
      factor block localBits ≠ 0 →
        localBits = alpha block ∨ localBits = beta block)
    (hnonzero : ∀ block, ∃ localBits,
      factor block localBits ≠ 0)
    (block : Quotient partition) :
    caiFuOtherBlockVector partition first second
        factor alpha beta block 0 ≠ 0 ∨
      caiFuOtherBlockVector partition first second
        factor alpha beta block 1 ≠ 0 := by
  classical
  by_cases hretained : block = first ∨ block = second
  · left
    simp [caiFuOtherBlockVector, hretained]
  obtain ⟨localBits, hvalue⟩ := hnonzero block
  rcases hsupport block localBits hvalue with halpha | hbeta
  · left
    simpa [caiFuOtherBlockVector, hretained,
      halpha] using hvalue
  · right
    simpa [caiFuOtherBlockVector, hretained,
      hbeta] using hvalue

/-- The two-independent-block case in Cai–Fu Theorem 3.5 is
impossible for actual Boolean tables with a common antipodal
factorization. The independence assumptions refer to the exact
factors, with the presentation scalars retained. -/
theorem caiFuCommonPartition_twoIndependentBlocks_impossible
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (tableFirst tableSecond tableThird :
      (Port → Fin 2) → K)
    (scalarFirst scalarSecond scalarThird : K)
    (factorFirst factorSecond factorThird :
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
    (hfactorThird : ∀ bits : Port → Fin 2,
      tableThird bits = scalarThird *
        ∏ block : Quotient partition,
          factorThird block (fun port => bits port.val))
    (hsupport : ∀ block : Quotient partition,
      ∃ alpha beta : caiFuPartitionPorts partition block → Fin 2,
        (∀ port, alpha port ≠ beta port) ∧
        (∀ bits, factorFirst block bits ≠ 0 →
          bits = alpha ∨ bits = beta) ∧
        (∀ bits, factorSecond block bits ≠ 0 →
          bits = alpha ∨ bits = beta) ∧
        (∀ bits, factorThird block bits ≠ 0 →
          bits = alpha ∨ bits = beta))
    (hfirstNonzero : ∃ bits, tableFirst bits ≠ 0)
    (hsecondNonzero : ∃ bits, tableSecond bits ≠ 0)
    (a b c : K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hrelation : ∀ bits : Port → Fin 2,
      (b - a) * tableThird bits =
        (b - c) * tableFirst bits +
          (c - a) * tableSecond bits)
    (first second : Quotient partition)
    (hdistinct : first ≠ second)
    (hfirstIndependent : ∀ x y : K,
      (∀ bits : caiFuPartitionPorts partition first → Fin 2,
        x * (scalarFirst * factorFirst first bits) +
          y * (scalarSecond * factorSecond first bits) = 0) →
      x = 0 ∧ y = 0)
    (hsecondIndependent : ∀ x y : K,
      (∀ bits : caiFuPartitionPorts partition second → Fin 2,
        x * factorFirst second bits +
          y * factorSecond second bits = 0) →
      x = 0 ∧ y = 0) : False := by
  classical
  choose alpha beta hantipodal hsupportFirst hsupportSecond
    hsupportThird using hsupport
  have hfirstFactorNonzero : ∀ block, ∃ bits,
      factorFirst block bits ≠ 0 := by
    intro block
    exact caiFuCommonPartition_factorNonzero
      partition tableFirst scalarFirst factorFirst
        hfactorFirst hfirstNonzero block
  have hsecondFactorNonzero : ∀ block, ∃ bits,
      factorSecond block bits ≠ 0 := by
    intro block
    exact caiFuCommonPartition_factorNonzero
      partition tableSecond scalarSecond factorSecond
        hfactorSecond hsecondNonzero block
  let p := caiFuOtherBlockVector partition first second
    factorFirst alpha beta
  let q := caiFuOtherBlockVector partition first second
    factorSecond alpha beta
  let r := caiFuOtherBlockVector partition first second
    factorThird alpha beta
  have hpVector : ∀ block,
      p block 0 ≠ 0 ∨ p block 1 ≠ 0 := by
    intro block
    exact caiFuOtherBlockVector_nonzero
      partition first second factorFirst alpha beta
      hsupportFirst hfirstFactorNonzero block
  have hqVector : ∀ block,
      q block 0 ≠ 0 ∨ q block 1 ≠ 0 := by
    intro block
    exact caiFuOtherBlockVector_nonzero
      partition first second factorSecond alpha beta
      hsupportSecond hsecondFactorNonzero block
  apply caiFuCommonPartition_rankContradiction
    (fun bits => scalarFirst * factorFirst first bits)
    (fun bits => scalarSecond * factorSecond first bits)
    (fun bits => scalarThird * factorThird first bits)
    (factorFirst second) (factorSecond second)
    (factorThird second) p q r a b c
    hab hac hbc hpVector hqVector
    hfirstIndependent hsecondIndependent
  intro firstBits secondBits choice
  simpa only [caiFuCommonBlockProduct] using
    caiFuCommonPartition_twoRetainedRelation
      partition tableFirst tableSecond tableThird
      scalarFirst scalarSecond scalarThird
      factorFirst factorSecond factorThird
      hfactorFirst hfactorSecond hfactorThird
      a b c hrelation first second hdistinct
      alpha beta firstBits secondBits choice

end SymPlGH.Bridge
