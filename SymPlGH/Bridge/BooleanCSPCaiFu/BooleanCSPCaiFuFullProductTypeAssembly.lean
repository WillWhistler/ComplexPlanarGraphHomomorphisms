module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuShrinkRatio

/-!
# Cai–Fu Theorem 3.5: assembling primitive product-type blocks

Each other primitive block has an antipodal two-point support and
therefore a product-type witness. The ports of each dependent
quotient block are ordered temporarily, then mapped to their physical
positions beside the original port. Closure under pullback and finite
products combines all factors on one fixed ordered port set.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- A finite quotient block can be temporarily ordered for applying
the fixed-arity product-type interface. -/
noncomputable def caiFuPartitionPortsOrder
    {Port : Type} [Fintype Port]
    (partition : Setoid Port)
    (block : Quotient partition) :
    Fin (Fintype.card
      (caiFuPartitionPorts partition block)) ≃
      caiFuPartitionPorts partition block :=
  (Fintype.equivFin _).symm

/-- Lift one antipodal quotient-block factor to its physical ports
in the ordered full signature, including a separate original port. -/
theorem caiFuAntipodalPartitionFactor_fullProductType
    (P : SymPlGH.Statement.Presentation 2)
    {Port : Type} [Fintype Port]
    (partition : Setoid Port)
    (block : Quotient partition)
    (factor :
      (caiFuPartitionPorts partition block → Fin 2) → P.K)
    (alpha beta :
      caiFuPartitionPorts partition block → Fin 2)
    (hantipodal : ∀ port, alpha port ≠ beta port)
    (hsupport : ∀ bits, factor bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    {n : ℕ}
    (fullOrder : Fin n ≃ Option Port) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (fun bits : Fin n → Fin 2 =>
          factor (fun port =>
            bits (fullOrder.symm (some port.val))))) := by
  classical
  let localOrder :=
    caiFuPartitionPortsOrder partition block
  let portMap :
      Fin (Fintype.card
        (caiFuPartitionPorts partition block)) → Fin n :=
    fun port => fullOrder.symm
      (some (localOrder port).val)
  have hlocal :=
    caiFuAntipodalTable_reindexedProductType
      P localOrder factor alpha beta
      (Classical.choice
        (caiFuPartitionPorts_nonempty partition block))
      hantipodal hsupport
  have hpull := caiFuOneTableProductType_pullback
    P portMap (caiFuReindexedTable localOrder factor)
    hlocal
  have htable :
      caiFuTablePullback portMap
        (caiFuReindexedTable localOrder factor) =
      (fun bits : Fin n → Fin 2 =>
        factor (fun port =>
          bits (fullOrder.symm (some port.val)))) := by
    funext bits
    simp [caiFuTablePullback, caiFuReindexedTable,
      portMap, localOrder]
  rw [← htable]
  exact hpull

/-- The common product of all primitive first factors outside the
unique retained block is product type on the full ordered port set. -/
theorem CaiFuCommonPartitionPresentation.otherFactorProduct_fullProductType
    (P : SymPlGH.Statement.Presentation 2)
    {Port : Type} [Fintype Port]
    {first second third : (Port → Fin 2) → P.K}
    (presentation : CaiFuCommonPartitionPresentation
      first second third)
    (retained : Quotient presentation.partition)
    {n : ℕ}
    (fullOrder : Fin n ≃ Option Port) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (fun bits : Fin n → Fin 2 =>
          caiFuOtherBlockFactorProduct
            presentation.partition presentation.factorFirst
            retained
            (fun port => bits
              (fullOrder.symm (some port))))) := by
  classical
  let lifted : Quotient presentation.partition →
      (Fin n → Fin 2) → P.K :=
    fun block bits =>
      if block = retained then 1
      else presentation.factorFirst block
        (fun port => bits
          (fullOrder.symm (some port.val)))
  have hlifted : ∀ block,
      FixedLanguageProductType P
        (caiFuOneTableLanguage (lifted block)) := by
    intro block
    by_cases hretained : block = retained
    · simpa [lifted, hretained] using
        caiFuOneTableProductType_one P n
    · obtain ⟨alpha, beta, hantipodal,
        hfirstSupport, _, _⟩ :=
        presentation.common_support block
      simpa [lifted, hretained] using
        caiFuAntipodalPartitionFactor_fullProductType
          P presentation.partition block
          (presentation.factorFirst block)
          alpha beta hantipodal hfirstSupport
          fullOrder
  have hproduct :=
    caiFuOneTableProductType_finiteProduct
      P lifted hlifted
  have htable :
      (fun bits : Fin n → Fin 2 =>
        ∏ block : Quotient presentation.partition,
          lifted block bits) =
      (fun bits : Fin n → Fin 2 =>
        caiFuOtherBlockFactorProduct
          presentation.partition presentation.factorFirst
          retained (fun port => bits
            (fullOrder.symm (some port)))) := by
    funext bits
    rfl
  rw [← htable]
  exact hproduct

/-- Transport the retained component from its own original-plus-
block ordering to the full original-plus-all-ports ordering. -/
theorem caiFuRetainedComponent_fullProductType
    (P : SymPlGH.Statement.Presentation 2)
    {Port : Type} [Fintype Port]
    (partition : Setoid Port)
    (retained : Quotient partition)
    (component :
      (Option (caiFuPartitionPorts partition retained) →
        Fin 2) → P.K)
    {m n : ℕ}
    (localOrder : Fin m ≃
      Option (caiFuPartitionPorts partition retained))
    (fullOrder : Fin n ≃ Option Port)
    (hcomponent : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuReindexedTable localOrder component))) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (fun bits : Fin n → Fin 2 =>
          component (fun port =>
            bits (fullOrder.symm
              (port.map Subtype.val))))) := by
  let portMap : Fin m → Fin n :=
    fun port => fullOrder.symm
      ((localOrder port).map Subtype.val)
  have hpull := caiFuOneTableProductType_pullback
    P portMap (caiFuReindexedTable localOrder component)
    hcomponent
  have htable :
      caiFuTablePullback portMap
        (caiFuReindexedTable localOrder component) =
      (fun bits : Fin n → Fin 2 =>
        component (fun port =>
          bits (fullOrder.symm
            (port.map Subtype.val)))) := by
    funext bits
    simp [caiFuTablePullback, caiFuReindexedTable,
      portMap]
  rw [← htable]
  exact hpull

/-- Assemble equation (3.13) at the official product-type class:
the entire original Boolean signature is product type once its
retained component is, since every other primitive block has the
common antipodal support supplied by the presentation. -/
theorem CaiFuCommonPartitionPresentation.original_product_type
    (P : SymPlGH.Statement.Presentation 2)
    {Port : Type} [Fintype Port]
    {first second third : (Port → Fin 2) → P.K}
    (presentation : CaiFuCommonPartitionPresentation
      first second third)
    (original : Fin 2 → (Port → Fin 2) → P.K)
    (retained : Quotient presentation.partition)
    (component :
      (Option
        (caiFuPartitionPorts presentation.partition retained) →
        Fin 2) → P.K)
    (hseparated : ∀ originalBit bits,
      original originalBit bits =
        component
          (fun port => match port with
            | none => originalBit
            | some localPort => bits localPort.val) *
          caiFuOtherBlockFactorProduct
            presentation.partition presentation.factorFirst
            retained bits)
    {m n : ℕ}
    (localOrder : Fin m ≃
      Option
        (caiFuPartitionPorts presentation.partition retained))
    (fullOrder : Fin n ≃ Option Port)
    (hcomponent : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuReindexedTable localOrder component))) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (fun bits : Fin n → Fin 2 =>
          original (bits (fullOrder.symm none))
            (fun port => bits
              (fullOrder.symm (some port))))) := by
  let liftedComponent : (Fin n → Fin 2) → P.K :=
    fun bits => component
      (fun port => bits
        (fullOrder.symm (port.map Subtype.val)))
  let liftedOther : (Fin n → Fin 2) → P.K :=
    fun bits => caiFuOtherBlockFactorProduct
      presentation.partition presentation.factorFirst
      retained (fun port => bits
        (fullOrder.symm (some port)))
  have hcomponentFull :
      FixedLanguageProductType P
        (caiFuOneTableLanguage liftedComponent) :=
    caiFuRetainedComponent_fullProductType
      P presentation.partition retained component
      localOrder fullOrder hcomponent
  have hotherFull :
      FixedLanguageProductType P
        (caiFuOneTableLanguage liftedOther) :=
    presentation.otherFactorProduct_fullProductType
      P retained fullOrder
  have htotal := caiFuOneTableProductType_mul
    P liftedComponent liftedOther
    hcomponentFull hotherFull
  have htable :
      (fun bits : Fin n → Fin 2 =>
        original (bits (fullOrder.symm none))
          (fun port => bits
            (fullOrder.symm (some port)))) =
      caiFuTableMul liftedComponent liftedOther := by
    funext bits
    have hoption :
        (fun port : Option
          (caiFuPartitionPorts presentation.partition retained) =>
          match port with
          | none => bits (fullOrder.symm none)
          | some localPort => bits
              (fullOrder.symm (some localPort.val))) =
        (fun port => bits
          (fullOrder.symm (port.map Subtype.val))) := by
      funext port
      cases port <;> rfl
    change _ = component
      (fun port => bits
        (fullOrder.symm (port.map Subtype.val))) *
      caiFuOtherBlockFactorProduct
        presentation.partition presentation.factorFirst
        retained (fun port => bits
          (fullOrder.symm (some port)))
    rw [← hoption]
    exact hseparated (bits (fullOrder.symm none))
      (fun port => bits
        (fullOrder.symm (some port)))
  rw [htable]
  exact htotal

/-- The compatible-type branch of Cai–Fu Theorem 3.5 at the exact
original ordered signature. The only external classification input
is that the physically extracted binary table belongs to product
type. Independence of its two rows follows from the retained
primitive block and the checked nonzero shrink scalars. -/
theorem CaiFuCommonPartitionPresentation.originalProductType_of_physicalBinary
    (P : SymPlGH.Statement.Presentation 2)
    {Port : Type} [Fintype Port]
    {first second third : (Port → Fin 2) → P.K}
    (presentation : CaiFuCommonPartitionPresentation
      first second third)
    (original : Fin 2 → (Port → Fin 2) → P.K)
    (a b : P.K) (hab : a ≠ b)
    (hfirstContraction : ∀ bits,
      first bits = original 0 bits +
        a * original 1 bits)
    (hsecondContraction : ∀ bits,
      second bits = original 0 bits +
        b * original 1 bits)
    (hfirstNonzero : ∃ bits, first bits ≠ 0)
    (hsecondNonzero : ∃ bits, second bits ≠ 0)
    (retained : Quotient presentation.partition)
    (hretainedIndependent : CaiFuTablePairIndependent
      (presentation.factorFirst retained)
      (presentation.factorSecond retained))
    (ratio : Quotient presentation.partition → P.K)
    (hratio : ∀ block, block ≠ retained →
      ∀ bits,
        presentation.factorSecond block bits =
          ratio block *
            presentation.factorFirst block bits)
    (anchor : (block : Quotient presentation.partition) →
      caiFuPartitionPorts presentation.partition block)
    (initial final : Quotient presentation.partition → P.K)
    (hfirstScalar : caiFuOtherBlockShrinkScalar
      presentation.partition presentation.factorFirst
      retained anchor initial final ≠ 0)
    (hsecondScalar : caiFuOtherBlockShrinkScalar
      presentation.partition presentation.factorSecond
      retained anchor initial final ≠ 0)
    {m n : ℕ}
    (localOrder : Fin m ≃ Option
      (caiFuPartitionPorts presentation.partition retained))
    (fullOrder : Fin n ≃ Option Port)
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
        (fun bits : Fin n → Fin 2 =>
          original (bits (fullOrder.symm none))
            (fun port => bits
              (fullOrder.symm (some port))))) := by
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
  have hphysicalRows :
      CaiFuTablePairIndependent
        (physical 0) (physical 1) :=
    caiFuRecoveredBinaryCore_rowsIndependent
      a b hab _ _
      (presentation.binary_core_independent
        hfirstNonzero hsecondNonzero retained
        hretainedIndependent anchor initial final
        hfirstScalar hsecondScalar)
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
  let component := caiFuRecoveredWholeSignature
    a b componentFirst componentSecond
  have hcomponent : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuReindexedTable localOrder component)) :=
    presentation.retained_component_product_type
      P retained ratio hratio anchor initial final
      a b hfirstScalar localOrder
      hphysicalRows hphysicalProduct
  have hseparated : ∀ originalBit bits,
      original originalBit bits =
        component
          (fun port => match port with
            | none => originalBit
            | some localPort => bits localPort.val) *
          caiFuOtherBlockFactorProduct
            presentation.partition presentation.factorFirst
            retained bits := by
    intro originalBit bits
    exact presentation.original_table_separated
      original a b hab hfirstContraction
      hsecondContraction retained ratio hratio
      originalBit bits
  exact presentation.original_product_type
    P original retained component hseparated
    localOrder fullOrder hcomponent

end SymPlGH.Bridge
