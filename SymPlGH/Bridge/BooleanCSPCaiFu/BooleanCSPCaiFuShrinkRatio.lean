module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuProductTypeClosure

/-!
# Cai–Fu Theorem 3.5: scalar ratio after shrinking other blocks

When each non-retained second factor is a fixed scalar multiple of
the first, applying the same unary contraction to both factors
preserves that scalar. Hence the full product of shrink coefficients
for the second table is the product of proportionality ratios times
the first table's shrink coefficient. This identifies the binary core
of the physically shrunken signature with a nonzero scalar multiple
of the retained component in equation (3.13).
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- The full unary contraction is linear in the factor table. -/
theorem caiFuFiniteBlockFullUnaryContraction_const_mul
    {K Port : Type} [Field K] [Fintype Port]
    (table : (Port → Fin 2) → K)
    (scalar : K) (anchor : Port)
    (initial final : K) :
    caiFuFiniteBlockFullUnaryContraction
        (fun bits => scalar * table bits)
        anchor initial final =
      scalar * caiFuFiniteBlockFullUnaryContraction
        table anchor initial final := by
  classical
  unfold caiFuFiniteBlockFullUnaryContraction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro bits _
  ring

/-- Proportionality of a pair of block factors survives the same
physical unary contraction, with exactly the original ratio. -/
theorem caiFuFiniteBlockFullUnaryContraction_proportional
    {K Port : Type} [Field K] [Fintype Port]
    (first second : (Port → Fin 2) → K)
    (ratio : K)
    (hratio : ∀ bits, second bits = ratio * first bits)
    (anchor : Port) (initial final : K) :
    caiFuFiniteBlockFullUnaryContraction
        second anchor initial final =
      ratio * caiFuFiniteBlockFullUnaryContraction
        first anchor initial final := by
  have htable : second = fun bits => ratio * first bits := by
    funext bits
    exact hratio bits
  rw [htable]
  exact caiFuFiniteBlockFullUnaryContraction_const_mul
    first ratio anchor initial final

/-- The products of all non-retained physical contraction scalars
have the same ratio as the products of their original block factors. -/
theorem CaiFuCommonPartitionPresentation.otherShrinkScalar_ratio
    {K Port : Type} [Field K] [Fintype Port]
    {first second third : (Port → Fin 2) → K}
    (presentation : CaiFuCommonPartitionPresentation
      first second third)
    (retained : Quotient presentation.partition)
    (ratio : Quotient presentation.partition → K)
    (hratio : ∀ block, block ≠ retained →
      ∀ bits,
        presentation.factorSecond block bits =
          ratio block *
            presentation.factorFirst block bits)
    (anchor : (block : Quotient presentation.partition) →
      caiFuPartitionPorts presentation.partition block)
    (initial final : Quotient presentation.partition → K) :
    caiFuOtherBlockShrinkScalar
        presentation.partition presentation.factorSecond
        retained anchor initial final =
      caiFuOtherBlockRatioProduct
        presentation.partition ratio retained *
      caiFuOtherBlockShrinkScalar
        presentation.partition presentation.factorFirst
        retained anchor initial final := by
  classical
  unfold caiFuOtherBlockShrinkScalar
    caiFuOtherBlockRatioProduct
  calc
    (∏ block : Quotient presentation.partition,
      if block = retained then 1
      else caiFuFiniteBlockFullUnaryContraction
        (presentation.factorSecond block)
        (anchor block) (initial block) (final block)) =
      ∏ block : Quotient presentation.partition,
        (if block = retained then 1 else ratio block) *
        (if block = retained then 1
          else caiFuFiniteBlockFullUnaryContraction
            (presentation.factorFirst block)
            (anchor block) (initial block) (final block)) := by
        apply Finset.prod_congr rfl
        intro block _
        by_cases hblock : block = retained
        · simp [hblock]
        · simp only [hblock, ite_false]
          exact caiFuFiniteBlockFullUnaryContraction_proportional
            (presentation.factorFirst block)
            (presentation.factorSecond block)
            (ratio block) (hratio block hblock)
            (anchor block) (initial block) (final block)
    _ = _ := by rw [Finset.prod_mul_distrib]

/-- Multiplying both unary contraction rows by the same scalar
multiplies the recovered binary core by that scalar. -/
theorem caiFuRecoveredBinaryCore_scale
    {K : Type} [Field K]
    (a b scalar : K)
    (first second : Fin 2 → K)
    (originalBit retainedBit : Fin 2) :
    caiFuRecoveredBinaryCore a b
        (fun state => scalar * first state)
        (fun state => scalar * second state)
        originalBit retainedBit =
      scalar * caiFuRecoveredBinaryCore
        a b first second originalBit retainedBit := by
  by_cases hbit : originalBit = 0
  · simp only [caiFuRecoveredBinaryCore,
      ite_eq_left hbit, caiFuRecoveredZeroSlice]
    ring
  · simp only [caiFuRecoveredBinaryCore,
      ite_eq_right hbit, caiFuRecoveredOneSlice]
    ring

/-- The physically shrunken binary core is exactly the first
non-retained shrink scalar times the binary core of the retained
component in equation (3.13). -/
theorem CaiFuCommonPartitionPresentation.physicalCore_eq_componentCore
    {K Port : Type} [Field K] [Fintype Port]
    {first second third : (Port → Fin 2) → K}
    (presentation : CaiFuCommonPartitionPresentation
      first second third)
    (retained : Quotient presentation.partition)
    (ratio : Quotient presentation.partition → K)
    (hratio : ∀ block, block ≠ retained →
      ∀ bits,
        presentation.factorSecond block bits =
          ratio block *
            presentation.factorFirst block bits)
    (anchor : (block : Quotient presentation.partition) →
      caiFuPartitionPorts presentation.partition block)
    (initial final : Quotient presentation.partition → K)
    (a b : K)
    (originalBit retainedBit : Fin 2) :
    caiFuRecoveredBinaryCore a b
      (caiFuFiniteBlockTailUnary
        (caiFuOneBlockContractedTable
          presentation.partition first retained
          anchor initial final)
        (anchor retained) 1)
      (caiFuFiniteBlockTailUnary
        (caiFuOneBlockContractedTable
          presentation.partition second retained
          anchor initial final)
        (anchor retained) 1)
      originalBit retainedBit =
    caiFuOtherBlockShrinkScalar
      presentation.partition presentation.factorFirst
      retained anchor initial final *
    caiFuRecoveredBinaryCore a b
      (caiFuFiniteBlockTailUnary
        (fun bits => presentation.scalarFirst *
          presentation.factorFirst retained bits)
        (anchor retained) 1)
      (caiFuFiniteBlockTailUnary
        (fun bits => presentation.scalarSecond *
          caiFuOtherBlockRatioProduct
            presentation.partition ratio retained *
          presentation.factorSecond retained bits)
        (anchor retained) 1)
      originalBit retainedBit := by
  let shrinkScalar :=
    caiFuOtherBlockShrinkScalar
      presentation.partition presentation.factorFirst
      retained anchor initial final
  have hfirstTable :
      caiFuOneBlockContractedTable
        presentation.partition first retained
        anchor initial final =
      fun bits => shrinkScalar *
        (presentation.scalarFirst *
          presentation.factorFirst retained bits) := by
    funext bits
    rw [caiFuOneBlockContractedTable_eq_factor
      presentation.partition first
      presentation.scalarFirst presentation.factorFirst
      presentation.first_eq retained anchor
      initial final bits]
    dsimp [shrinkScalar]
    ring
  have hsecondTable :
      caiFuOneBlockContractedTable
        presentation.partition second retained
        anchor initial final =
      fun bits => shrinkScalar *
        (presentation.scalarSecond *
          caiFuOtherBlockRatioProduct
            presentation.partition ratio retained *
          presentation.factorSecond retained bits) := by
    funext bits
    rw [caiFuOneBlockContractedTable_eq_factor
      presentation.partition second
      presentation.scalarSecond presentation.factorSecond
      presentation.second_eq retained anchor
      initial final bits,
      presentation.otherShrinkScalar_ratio
        retained ratio hratio anchor initial final]
    dsimp [shrinkScalar]
    ring
  rw [hfirstTable, hsecondTable]
  have htailFirst :
      caiFuFiniteBlockTailUnary
        (fun bits => shrinkScalar *
          (presentation.scalarFirst *
            presentation.factorFirst retained bits))
        (anchor retained) 1 =
      fun state => shrinkScalar *
        caiFuFiniteBlockTailUnary
          (fun bits => presentation.scalarFirst *
            presentation.factorFirst retained bits)
          (anchor retained) 1 state := by
    funext state
    exact caiFuFiniteBlockTailUnary_const_mul
      _ shrinkScalar (anchor retained) 1 state
  have htailSecond :
      caiFuFiniteBlockTailUnary
        (fun bits => shrinkScalar *
          (presentation.scalarSecond *
            caiFuOtherBlockRatioProduct
              presentation.partition ratio retained *
            presentation.factorSecond retained bits))
        (anchor retained) 1 =
      fun state => shrinkScalar *
        caiFuFiniteBlockTailUnary
          (fun bits => presentation.scalarSecond *
            caiFuOtherBlockRatioProduct
              presentation.partition ratio retained *
            presentation.factorSecond retained bits)
          (anchor retained) 1 state := by
    funext state
    exact caiFuFiniteBlockTailUnary_const_mul
      _ shrinkScalar (anchor retained) 1 state
  rw [htailFirst, htailSecond]
  change _ = shrinkScalar * _
  exact caiFuRecoveredBinaryCore_scale
    a b shrinkScalar _ _ originalBit retainedBit

/-- A nonzero common scalar cannot conceal an off-pattern entry of
a Boolean binary table. -/
theorem caiFuBinarySupportCases_of_scaled
    {K : Type} [Field K]
    (physical component : Fin 2 → Fin 2 → K)
    (scalar : K) (hscalar : scalar ≠ 0)
    (hscale : ∀ originalBit retainedBit,
      physical originalBit retainedBit =
        scalar * component originalBit retainedBit)
    (hphysical :
      (physical 0 1 = 0 ∧ physical 1 0 = 0) ∨
      (physical 0 0 = 0 ∧ physical 1 1 = 0)) :
    (component 0 1 = 0 ∧ component 1 0 = 0) ∨
      (component 0 0 = 0 ∧ component 1 1 = 0) := by
  have hzero : ∀ i j, physical i j = 0 →
      component i j = 0 := by
    intro i j hvalue
    rw [hscale i j] at hvalue
    exact (mul_eq_zero.mp hvalue).resolve_left hscalar
  rcases hphysical with ⟨h01, h10⟩ | ⟨h00, h11⟩
  · exact Or.inl ⟨hzero 0 1 h01, hzero 1 0 h10⟩
  · exact Or.inr ⟨hzero 0 0 h00, hzero 1 1 h11⟩

/-- The binary support alternatives obtained from a physical
shrinking transfer to the retained component of equation (3.13).
The nonzero scalar is exactly the product of the other block
contractions, so the transfer does not assume that the retained
table itself is invertible. -/
theorem CaiFuCommonPartitionPresentation.componentCore_supportCases
    {K Port : Type} [Field K] [Fintype Port]
    {first second third : (Port → Fin 2) → K}
    (presentation : CaiFuCommonPartitionPresentation
      first second third)
    (retained : Quotient presentation.partition)
    (ratio : Quotient presentation.partition → K)
    (hratio : ∀ block, block ≠ retained →
      ∀ bits,
        presentation.factorSecond block bits =
          ratio block *
            presentation.factorFirst block bits)
    (anchor : (block : Quotient presentation.partition) →
      caiFuPartitionPorts presentation.partition block)
    (initial final : Quotient presentation.partition → K)
    (a b : K)
    (hscalar : caiFuOtherBlockShrinkScalar
      presentation.partition presentation.factorFirst
      retained anchor initial final ≠ 0)
    (hphysical :
      let physical := caiFuRecoveredBinaryCore a b
        (caiFuFiniteBlockTailUnary
          (caiFuOneBlockContractedTable
            presentation.partition first retained
            anchor initial final)
          (anchor retained) 1)
        (caiFuFiniteBlockTailUnary
          (caiFuOneBlockContractedTable
            presentation.partition second retained
            anchor initial final)
          (anchor retained) 1)
      (physical 0 1 = 0 ∧ physical 1 0 = 0) ∨
        (physical 0 0 = 0 ∧ physical 1 1 = 0)) :
    let component := caiFuRecoveredBinaryCore a b
      (caiFuFiniteBlockTailUnary
        (fun bits => presentation.scalarFirst *
          presentation.factorFirst retained bits)
        (anchor retained) 1)
      (caiFuFiniteBlockTailUnary
        (fun bits => presentation.scalarSecond *
          caiFuOtherBlockRatioProduct
            presentation.partition ratio retained *
          presentation.factorSecond retained bits)
        (anchor retained) 1)
    (component 0 1 = 0 ∧ component 1 0 = 0) ∨
      (component 0 0 = 0 ∧ component 1 1 = 0) := by
  let physical := caiFuRecoveredBinaryCore a b
    (caiFuFiniteBlockTailUnary
      (caiFuOneBlockContractedTable
        presentation.partition first retained
        anchor initial final)
      (anchor retained) 1)
    (caiFuFiniteBlockTailUnary
      (caiFuOneBlockContractedTable
        presentation.partition second retained
        anchor initial final)
      (anchor retained) 1)
  let component := caiFuRecoveredBinaryCore a b
    (caiFuFiniteBlockTailUnary
      (fun bits => presentation.scalarFirst *
        presentation.factorFirst retained bits)
      (anchor retained) 1)
    (caiFuFiniteBlockTailUnary
      (fun bits => presentation.scalarSecond *
        caiFuOtherBlockRatioProduct
          presentation.partition ratio retained *
        presentation.factorSecond retained bits)
      (anchor retained) 1)
  exact caiFuBinarySupportCases_of_scaled
    physical component _ hscalar
    (fun originalBit retainedBit =>
      presentation.physicalCore_eq_componentCore
        retained ratio hratio anchor initial final
        a b originalBit retainedBit)
    hphysical

/-- The product-type classification of the physically extracted
binary signature extends to the entire retained component of the
original signature. The original port and every port of the retained
primitive block are included in this class witness. -/
theorem CaiFuCommonPartitionPresentation.retained_component_product_type
    (P : SymPlGH.Statement.Presentation 2)
    {Port : Type} [Fintype Port]
    {first second third : (Port → Fin 2) → P.K}
    (presentation : CaiFuCommonPartitionPresentation
      first second third)
    (retained : Quotient presentation.partition)
    (ratio : Quotient presentation.partition → P.K)
    (hratio : ∀ block, block ≠ retained →
      ∀ bits,
        presentation.factorSecond block bits =
          ratio block *
            presentation.factorFirst block bits)
    (anchor : (block : Quotient presentation.partition) →
      caiFuPartitionPorts presentation.partition block)
    (initial final : Quotient presentation.partition → P.K)
    (a b : P.K)
    (hscalar : caiFuOtherBlockShrinkScalar
      presentation.partition presentation.factorFirst
      retained anchor initial final ≠ 0)
    {n : ℕ}
    (equiv : Fin n ≃ Option
      (caiFuPartitionPorts presentation.partition retained))
    (hphysicalRows :
      let physical := caiFuRecoveredBinaryCore a b
        (caiFuFiniteBlockTailUnary
          (caiFuOneBlockContractedTable
            presentation.partition first retained
            anchor initial final)
          (anchor retained) 1)
        (caiFuFiniteBlockTailUnary
          (caiFuOneBlockContractedTable
            presentation.partition second retained
            anchor initial final)
          (anchor retained) 1)
      CaiFuTablePairIndependent (physical 0) (physical 1))
    (hphysicalProduct :
      let physical := caiFuRecoveredBinaryCore a b
        (caiFuFiniteBlockTailUnary
          (caiFuOneBlockContractedTable
            presentation.partition first retained
            anchor initial final)
          (anchor retained) 1)
        (caiFuFiniteBlockTailUnary
          (caiFuOneBlockContractedTable
            presentation.partition second retained
            anchor initial final)
          (anchor retained) 1)
      FixedLanguageProductType P
        (SymPlGH.Problem.GraphMatrix.matrixLanguage
          physical)) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuReindexedTable equiv
          (caiFuRecoveredWholeSignature a b
            (fun bits => presentation.scalarFirst *
              presentation.factorFirst retained bits)
            (fun bits => presentation.scalarSecond *
              caiFuOtherBlockRatioProduct
                presentation.partition ratio retained *
              presentation.factorSecond retained bits)))) := by
  let physical := caiFuRecoveredBinaryCore a b
    (caiFuFiniteBlockTailUnary
      (caiFuOneBlockContractedTable
        presentation.partition first retained
        anchor initial final)
      (anchor retained) 1)
    (caiFuFiniteBlockTailUnary
      (caiFuOneBlockContractedTable
        presentation.partition second retained
        anchor initial final)
      (anchor retained) 1)
  let componentFirst :
      (caiFuPartitionPorts presentation.partition retained →
        Fin 2) → P.K :=
    fun bits => presentation.scalarFirst *
      presentation.factorFirst retained bits
  let componentSecond :
      (caiFuPartitionPorts presentation.partition retained →
        Fin 2) → P.K :=
    fun bits => presentation.scalarSecond *
      caiFuOtherBlockRatioProduct
        presentation.partition ratio retained *
      presentation.factorSecond retained bits
  obtain ⟨alpha, beta, hantipodal,
    hfirstSupport, hsecondSupport, _⟩ :=
    presentation.common_support retained
  have hcomponentFirstSupport : ∀ bits,
      componentFirst bits ≠ 0 →
        bits = alpha ∨ bits = beta := by
    intro bits hvalue
    apply hfirstSupport bits
    intro hzero
    exact hvalue (by simp [componentFirst, hzero])
  have hcomponentSecondSupport : ∀ bits,
      componentSecond bits ≠ 0 →
        bits = alpha ∨ bits = beta := by
    intro bits hvalue
    apply hsecondSupport bits
    intro hzero
    exact hvalue (by simp [componentSecond, hzero])
  have hphysicalCases :=
    caiFuIndependentBinaryProductType_supportCases
      P physical hphysicalRows hphysicalProduct
  have hcomponentCases :=
    presentation.componentCore_supportCases
      retained ratio hratio anchor initial final
      a b hscalar hphysicalCases
  exact caiFuRecoveredWholeSignature_reindexedProductType
    P equiv a b componentFirst componentSecond
    alpha beta (anchor retained)
    hantipodal hcomponentFirstSupport
    hcomponentSecondSupport hcomponentCases

end SymPlGH.Bridge
