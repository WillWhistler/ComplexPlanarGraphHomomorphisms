module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAntipodalProductType

/-!
# Cai–Fu Theorem 3.5: proportional factors outside the unique block

The unique independent block leaves every other first/second factor
pair linearly dependent. Since the first table is globally nonzero,
each first factor is nonzero, so the second factor is a scalar
multiple of it. Since the second table is also globally nonzero, the
scalar is nonzero. These scalars are the coefficients absorbed into
the retained factor in Cai–Fu's equation (3.13).
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Choose one proportionality scalar on each common block other
than the unique independent block. -/
theorem CaiFuCommonPartitionPresentation.other_factors_proportional
    {K Port : Type} [Field K] [Fintype Port]
    {first second third : (Port → Fin 2) → K}
    (presentation : CaiFuCommonPartitionPresentation
      first second third)
    (hfirstNonzero : ∃ bits, first bits ≠ 0)
    (retained : Quotient presentation.partition)
    (hunique : ∀ block,
      CaiFuTablePairIndependent
        (presentation.factorFirst block)
        (presentation.factorSecond block) →
          block = retained) :
    ∃ ratio : Quotient presentation.partition → K,
      ∀ block, block ≠ retained →
        ∀ bits,
          presentation.factorSecond block bits =
            ratio block *
              presentation.factorFirst block bits := by
  classical
  have hlocal : ∀ block : Quotient presentation.partition,
      ∃ ratio : K,
        block ≠ retained →
          ∀ bits,
            presentation.factorSecond block bits =
              ratio * presentation.factorFirst block bits := by
    intro block
    by_cases hretained : block = retained
    · exact ⟨1, by intro hne; exact False.elim (hne hretained)⟩
    have hdependent :
        ¬ CaiFuTablePairIndependent
          (presentation.factorFirst block)
          (presentation.factorSecond block) := by
      intro hindependent
      exact hretained (hunique block hindependent)
    obtain ⟨ratio, hratio⟩ :=
      caiFuTablePair_proportional_of_not_independent
        (presentation.factorFirst block)
        (presentation.factorSecond block)
        (caiFuCommonPartition_factorNonzero
          presentation.partition first
          presentation.scalarFirst presentation.factorFirst
          presentation.first_eq hfirstNonzero block)
        hdependent
    exact ⟨ratio, by intro _; exact hratio⟩
  choose ratio hratio using hlocal
  exact ⟨ratio, hratio⟩

/-- Product of all second-to-first proportionality scalars except
at the retained block. -/
noncomputable def caiFuOtherBlockRatioProduct
    {K Port : Type} [CommMonoid K]
    [Fintype Port]
    (partition : Setoid Port)
    (ratio : Quotient partition → K)
    (retained : Quotient partition) : K :=
  ∏ block : Quotient partition,
    if block = retained then 1 else ratio block

/-- Product of first-factor values on all blocks other than the
retained independent block. -/
noncomputable def caiFuOtherBlockFactorProduct
    {K Port : Type} [CommMonoid K]
    [Fintype Port]
    (partition : Setoid Port)
    (factor : (block : Quotient partition) →
      (caiFuPartitionPorts partition block → Fin 2) → K)
    (retained : Quotient partition)
    (bits : Port → Fin 2) : K :=
  ∏ block : Quotient partition,
    if block = retained then 1
    else factor block (fun port => bits port.val)

/-- Separate the retained quotient factor while using the named
other-block product, independent of quotient decidable-instance
choices. -/
theorem caiFuPartitionFactorProduct_splitOne
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (factor : (block : Quotient partition) →
      (caiFuPartitionPorts partition block → Fin 2) → K)
    (retained : Quotient partition)
    (bits : Port → Fin 2) :
    (∏ block : Quotient partition,
      factor block (fun port => bits port.val)) =
      factor retained (fun port => bits port.val) *
        caiFuOtherBlockFactorProduct
          partition factor retained bits := by
  classical
  unfold caiFuOtherBlockFactorProduct
  calc
    (∏ block : Quotient partition,
      factor block (fun port => bits port.val)) =
      ∏ block : Quotient partition,
        (if block = retained then
          factor block (fun port => bits port.val) else 1) *
        (if block = retained then 1
          else factor block
            (fun port => bits port.val)) := by
        apply Finset.prod_congr rfl
        intro block _
        by_cases hblock : block = retained <;>
          simp [hblock]
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp

/-- Split the first table into its retained factor and the common
product of all other first factors. -/
theorem CaiFuCommonPartitionPresentation.first_separated
    {K Port : Type} [Field K] [Fintype Port]
    {first second third : (Port → Fin 2) → K}
    (presentation : CaiFuCommonPartitionPresentation
      first second third)
    (retained : Quotient presentation.partition)
    (bits : Port → Fin 2) :
    first bits =
      (presentation.scalarFirst *
        presentation.factorFirst retained
          (fun port => bits port.val)) *
      caiFuOtherBlockFactorProduct
        presentation.partition presentation.factorFirst
        retained bits := by
  classical
  rw [presentation.first_eq,
    caiFuPartitionFactorProduct_splitOne
      presentation.partition presentation.factorFirst
      retained bits]
  ring

/-- The other second factors differ from the corresponding first
factors by a product of proportionality scalars. -/
theorem CaiFuCommonPartitionPresentation.otherFactorProduct_eq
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
    (bits : Port → Fin 2) :
    caiFuOtherBlockFactorProduct
        presentation.partition presentation.factorSecond
        retained bits =
      caiFuOtherBlockRatioProduct
        presentation.partition ratio retained *
      caiFuOtherBlockFactorProduct
        presentation.partition presentation.factorFirst
        retained bits := by
  classical
  unfold caiFuOtherBlockFactorProduct
    caiFuOtherBlockRatioProduct
  calc
    (∏ block : Quotient presentation.partition,
      if block = retained then 1
      else presentation.factorSecond block
        (fun port => bits port.val)) =
      ∏ block : Quotient presentation.partition,
        (if block = retained then 1 else ratio block) *
        (if block = retained then 1
          else presentation.factorFirst block
            (fun port => bits port.val)) := by
          apply Finset.prod_congr rfl
          intro block _
          by_cases hblock : block = retained
          · simp [hblock]
          · simp only [hblock, ite_false]
            exact hratio block hblock
              (fun port => bits port.val)
    _ = _ := by rw [Finset.prod_mul_distrib]

/-- Absorb all non-retained proportionality scalars into the second
retained factor. Both contraction tables then share literally the
same product of all other primitive factors. -/
theorem CaiFuCommonPartitionPresentation.second_separated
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
    (bits : Port → Fin 2) :
    second bits =
      (presentation.scalarSecond *
        caiFuOtherBlockRatioProduct
          presentation.partition ratio retained *
        presentation.factorSecond retained
          (fun port => bits port.val)) *
      caiFuOtherBlockFactorProduct
        presentation.partition presentation.factorFirst
        retained bits := by
  classical
  rw [presentation.second_eq,
    caiFuPartitionFactorProduct_splitOne
      presentation.partition presentation.factorSecond
      retained bits,
    presentation.otherFactorProduct_eq
      retained ratio hratio bits]
  ring

/-- Cai–Fu equation (3.13) for the full recovered table: the
original port and the unique independent block form one component,
while every other primitive factor appears in a common tail product.
The second retained factor absorbs the product of proportionality
ratios from the other blocks. -/
theorem CaiFuCommonPartitionPresentation.recovered_whole_separated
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
    (a b : K)
    (originalBit : Fin 2)
    (bits : Port → Fin 2) :
    caiFuRecoveredWholeBlock a b first second
        originalBit bits =
      caiFuRecoveredWholeBlock a b
        (fun localBits => presentation.scalarFirst *
          presentation.factorFirst retained localBits)
        (fun localBits => presentation.scalarSecond *
          caiFuOtherBlockRatioProduct
            presentation.partition ratio retained *
          presentation.factorSecond retained localBits)
        originalBit (fun port => bits port.val) *
      caiFuOtherBlockFactorProduct
        presentation.partition presentation.factorFirst
        retained bits := by
  by_cases hbit : originalBit = 0
  · simp only [caiFuRecoveredWholeBlock, ite_eq_left hbit,
      caiFuRecoveredZeroSlice]
    rw [presentation.first_separated retained bits,
      presentation.second_separated retained ratio hratio bits]
    ring
  · simp only [caiFuRecoveredWholeBlock, ite_eq_right hbit,
      caiFuRecoveredOneSlice]
    rw [presentation.first_separated retained bits,
      presentation.second_separated retained ratio hratio bits]
    ring

/-- The recovered full table is the original two-slice table
whenever the supplied first and second tables are its contractions
against `[1,a]` and `[1,b]`. -/
theorem caiFuRecoveredWholeBlock_of_contractions
    {K Port : Type} [Field K]
    (a b : K) (hab : a ≠ b)
    (original : Fin 2 → (Port → Fin 2) → K)
    (first second : (Port → Fin 2) → K)
    (hfirst : ∀ bits,
      first bits = original 0 bits +
        a * original 1 bits)
    (hsecond : ∀ bits,
      second bits = original 0 bits +
        b * original 1 bits)
    (originalBit : Fin 2)
    (bits : Port → Fin 2) :
    caiFuRecoveredWholeBlock a b first second
      originalBit bits =
        original originalBit bits := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  fin_cases originalBit
  · change caiFuRecoveredWholeBlock a b first second
      0 bits = original 0 bits
    simp only [caiFuRecoveredWholeBlock,
      ite_true, caiFuRecoveredZeroSlice]
    rw [hfirst bits, hsecond bits]
    field_simp
    ring
  · change caiFuRecoveredWholeBlock a b first second
      1 bits = original 1 bits
    simp only [caiFuRecoveredWholeBlock,
      show (1 : Fin 2) ≠ 0 by decide,
      ite_false, caiFuRecoveredOneSlice]
    rw [hfirst bits, hsecond bits]
    field_simp
    ring

/-- Exact Cai–Fu equation (3.13) for the original full signature,
given the two actual unary-contraction equations. -/
theorem CaiFuCommonPartitionPresentation.original_table_separated
    {K Port : Type} [Field K] [Fintype Port]
    {first second third : (Port → Fin 2) → K}
    (presentation : CaiFuCommonPartitionPresentation
      first second third)
    (original : Fin 2 → (Port → Fin 2) → K)
    (a b : K) (hab : a ≠ b)
    (hfirst : ∀ bits,
      first bits = original 0 bits +
        a * original 1 bits)
    (hsecond : ∀ bits,
      second bits = original 0 bits +
        b * original 1 bits)
    (retained : Quotient presentation.partition)
    (ratio : Quotient presentation.partition → K)
    (hratio : ∀ block, block ≠ retained →
      ∀ bits,
        presentation.factorSecond block bits =
          ratio block *
            presentation.factorFirst block bits)
    (originalBit : Fin 2)
    (bits : Port → Fin 2) :
    original originalBit bits =
      caiFuRecoveredWholeBlock a b
        (fun localBits => presentation.scalarFirst *
          presentation.factorFirst retained localBits)
        (fun localBits => presentation.scalarSecond *
          caiFuOtherBlockRatioProduct
            presentation.partition ratio retained *
          presentation.factorSecond retained localBits)
        originalBit (fun port => bits port.val) *
      caiFuOtherBlockFactorProduct
        presentation.partition presentation.factorFirst
        retained bits := by
  rw [← caiFuRecoveredWholeBlock_of_contractions
    a b hab original first second
    hfirst hsecond originalBit bits]
  exact presentation.recovered_whole_separated
    retained ratio hratio a b originalBit bits

end SymPlGH.Bridge
