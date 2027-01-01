module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFullProductTypeAssembly

/-!
# Primitive presentations imply the official product-type class

Every nontrivial primitive block has the two-point antipodal anchor
required by the presentation. A singleton block has only two Boolean
assignments, so its arbitrary unary table has the same support
envelope. Each block lifts to the full ordered signature; a finite
product and the presentation scalar recover the original table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- An antipodal factor stays product type under any map from its
physical quotient-block ports into an ordered target port set. -/
theorem caiFuAntipodalPartitionFactor_pullbackProductType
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
    (portMap : caiFuPartitionPorts partition block → Fin n) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (fun bits : Fin n → Fin 2 =>
          factor (fun port => bits (portMap port)))) := by
  classical
  let localOrder :=
    caiFuPartitionPortsOrder partition block
  let orderedMap :
      Fin (Fintype.card
        (caiFuPartitionPorts partition block)) → Fin n :=
    fun port => portMap (localOrder port)
  have hlocal :=
    caiFuAntipodalTable_reindexedProductType
      P localOrder factor alpha beta
      (Classical.choice
        (caiFuPartitionPorts_nonempty partition block))
      hantipodal hsupport
  have hpull := caiFuOneTableProductType_pullback
    P orderedMap (caiFuReindexedTable localOrder factor)
    hlocal
  have htable :
      caiFuTablePullback orderedMap
        (caiFuReindexedTable localOrder factor) =
      (fun bits : Fin n → Fin 2 =>
        factor (fun port => bits (portMap port))) := by
    funext bits
    simp [caiFuTablePullback, caiFuReindexedTable,
      orderedMap, localOrder]
  rw [← htable]
  exact hpull

/-- On one physical port, the all-zero and all-one assignments
exhaust the Boolean assignment space. -/
theorem caiFuSingletonPort_antipodalEnvelope
    {Port : Type} [Nonempty Port]
    (hsingleton : ∀ first second : Port,
      first = second)
    (bits : Port → Fin 2) :
    bits = (fun _ => 0) ∨
      bits = (fun _ => 1) := by
  let anchor : Port := Classical.choice inferInstance
  by_cases hzero : bits anchor = 0
  · left
    funext port
    simpa [hsingleton port anchor] using hzero
  · right
    have hone : bits anchor = 1 := by
      have hlt := (bits anchor).isLt
      omega
    funext port
    simpa [hsingleton port anchor] using hone

/-- Every primitive factor has an antipodal support envelope:
from its genuine anchor when the block has multiple ports, and
from the two Boolean unary assignments for a singleton block. -/
theorem CaiFuPrimitivePresentation.factor_antipodal_envelope
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (block : Quotient presentation.partition) :
    ∃ alpha beta :
        caiFuPartitionPorts presentation.partition block → Fin 2,
      (∀ port, alpha port ≠ beta port) ∧
      ∀ bits, presentation.factor block bits ≠ 0 →
        bits = alpha ∨ bits = beta := by
  classical
  by_cases hmultiple :
      ∃ firstPort secondPort :
        caiFuPartitionPorts presentation.partition block,
        firstPort ≠ secondPort
  · obtain ⟨alpha, beta, hantipodal,
      _, _, _, hsupport⟩ :=
      presentation.nontrivial_anchor block hmultiple
    exact ⟨alpha, beta, hantipodal, hsupport⟩
  · let alpha :
        caiFuPartitionPorts presentation.partition block →
          Fin 2 := fun _ => 0
    let beta :
        caiFuPartitionPorts presentation.partition block →
          Fin 2 := fun _ => 1
    have hsingleton : ∀ firstPort secondPort :
        caiFuPartitionPorts presentation.partition block,
        firstPort = secondPort := by
      intro firstPort secondPort
      by_contra hne
      exact hmultiple ⟨firstPort, secondPort, hne⟩
    letI : Nonempty
        (caiFuPartitionPorts presentation.partition block) :=
      caiFuPartitionPorts_nonempty presentation.partition block
    refine ⟨alpha, beta, ?_, ?_⟩
    · intro port
      decide
    · intro bits _
      exact caiFuSingletonPort_antipodalEnvelope
        hsingleton bits

/-- Multiplying an ordered product-type table by one global scalar
preserves the official fixed-language class. -/
theorem caiFuOneTableProductType_const_mul
    (P : SymPlGH.Statement.Presentation 2)
    {n : ℕ}
    (scalar : P.K)
    (table : (Fin n → Fin 2) → P.K)
    (hproduct : FixedLanguageProductType P
      (caiFuOneTableLanguage table)) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (fun bits => scalar * table bits)) := by
  classical
  dsimp [FixedLanguageProductType,
    caiFuOneTableLanguage] at hproduct ⊢
  intro label
  obtain ⟨oldScalar, unary, relations, hvalue⟩ :=
    hproduct 0
  refine ⟨scalar * oldScalar, unary, relations, ?_⟩
  intro bits
  rw [hvalue bits]
  ring

/-- The primitive decomposition extracted from a product-type
signature also characterizes it in the reverse direction. Every
primitive presentation gives an official product-type witness at
every ordering of its physical ports. -/
theorem CaiFuPrimitivePresentation.reindexed_product_type
    (P : SymPlGH.Statement.Presentation 2)
    {Port : Type} [Fintype Port]
    {table : (Port → Fin 2) → P.K}
    (presentation : CaiFuPrimitivePresentation table)
    {n : ℕ}
    (order : Fin n ≃ Port) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuReindexedTable order table)) := by
  classical
  let lifted : Quotient presentation.partition →
      (Fin n → Fin 2) → P.K :=
    fun block bits =>
      presentation.factor block
        (fun port => bits (order.symm port.val))
  have hlifted : ∀ block,
      FixedLanguageProductType P
        (caiFuOneTableLanguage (lifted block)) := by
    intro block
    obtain ⟨alpha, beta, hantipodal,
      hsupport⟩ :=
      presentation.factor_antipodal_envelope block
    exact caiFuAntipodalPartitionFactor_pullbackProductType
      P presentation.partition block
      (presentation.factor block)
      alpha beta hantipodal hsupport
      (fun port => order.symm port.val)
  have hproduct :=
    caiFuOneTableProductType_finiteProduct
      P lifted hlifted
  have hscaled := caiFuOneTableProductType_const_mul
    P presentation.scalar
    (fun bits => ∏ block : Quotient presentation.partition,
      lifted block bits) hproduct
  have htable :
      caiFuReindexedTable order table =
      (fun bits : Fin n → Fin 2 =>
        presentation.scalar *
          ∏ block : Quotient presentation.partition,
            lifted block bits) := by
    funext bits
    exact presentation.table_eq
      (fun port => bits (order.symm port))
  rw [htable]
  exact hscaled

/-- The singleton-language class predicate and the older
signature-level product-type predicate are the same factorization
statement at a fixed ordered arity. -/
theorem caiFuOneTableProductType_iff_isBinaryProductType
    (P : SymPlGH.Statement.Presentation 2)
    {n : ℕ}
    (table : (Fin n → Fin 2) → P.K) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) ↔
      SymPlGH.GHStatement.IsBinaryProductType
        ({ arity := n, table := table } :
          SymPlGH.Statement.Signature P.K 2) := by
  constructor
  · intro hproduct
    dsimp [FixedLanguageProductType,
      caiFuOneTableLanguage] at hproduct
    exact hproduct 0
  · intro hproduct label
    dsimp [FixedLanguageProductType,
      caiFuOneTableLanguage] at *
    exact hproduct

/-- For a nonzero ordered Boolean signature, Cai–Fu's primitive
presentation and the official product-type class are equivalent.
The forward direction is the extraction; the reverse
direction is the quotient-block assembly above. -/
theorem caiFuNonzeroProductType_iff_primitivePresentation
    (P : SymPlGH.Statement.Presentation 2)
    {n : ℕ}
    (table : (Fin n → Fin 2) → P.K)
    (hnonzero : ∃ bits, table bits ≠ 0) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) ↔
      Nonempty (CaiFuPrimitivePresentation table) := by
  constructor
  · intro hproduct
    exact caiFuProductType_hasPrimitivePresentation
      ({ arity := n, table := table } :
        SymPlGH.Statement.Signature P.K 2)
      ((caiFuOneTableProductType_iff_isBinaryProductType
        P table).mp hproduct)
      hnonzero
  · rintro ⟨presentation⟩
    have hclass := presentation.reindexed_product_type
      P (Equiv.refl (Fin n))
    have htable :
        caiFuReindexedTable
          (Equiv.refl (Fin n)) table = table := by
      funext bits
      rfl
    rw [htable] at hclass
    exact hclass

/-- A compatible-type witness includes a primitive presentation of
each table, hence a product-type witness for either table after any
physical port ordering. -/
theorem CaiFuCompatibleType.first_reindexed_product_type
    (P : SymPlGH.Statement.Presentation 2)
    {Port : Type} [Fintype Port]
    {first second : (Port → Fin 2) → P.K}
    (hcompatible : CaiFuCompatibleType first second)
    {n : ℕ} (order : Fin n ≃ Port) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuReindexedTable order first)) := by
  obtain ⟨firstPresentation, _, _, _⟩ := hcompatible
  exact firstPresentation.reindexed_product_type P order

/-- A unary weight placed at one selected ordered port is a
product-type table at every arity. -/
theorem caiFuUnaryAtPort_productType
    (P : SymPlGH.Statement.Presentation 2)
    {n : ℕ} (port : Fin n)
    (unary : Fin 2 → P.K) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (fun bits : Fin n → Fin 2 =>
          unary (bits port))) := by
  classical
  dsimp [FixedLanguageProductType,
    caiFuOneTableLanguage]
  intro label
  refine ⟨1, (fun current state =>
    if current = port then unary state else 1),
    [], ?_⟩
  intro bits
  simp

/-- Cai–Fu's dependent-contraction case in the official fixed-
language class and with an arbitrary ordering of the original port.
The two-unary inversion expresses the original signature as one
unary at that port times the first product-type contraction. -/
theorem caiFuDependentContractions_fullProductType
    (P : SymPlGH.Statement.Presentation 2)
    {Port : Type} [Fintype Port]
    (original : Fin 2 → (Port → Fin 2) → P.K)
    (first second : (Port → Fin 2) → P.K)
    (a b ratio : P.K) (hab : a ≠ b)
    (hfirstContraction : ∀ bits,
      first bits = original 0 bits +
        a * original 1 bits)
    (hsecondContraction : ∀ bits,
      second bits = original 0 bits +
        b * original 1 bits)
    (hdependent : ∀ bits,
      second bits = ratio * first bits)
    {m n : ℕ}
    (tailOrder : Fin m ≃ Port)
    (fullOrder : Fin n ≃ Option Port)
    (hfirstProduct : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuReindexedTable tailOrder first))) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (fun bits : Fin n → Fin 2 =>
          original (bits (fullOrder.symm none))
            (fun port => bits
              (fullOrder.symm (some port))))) := by
  let unary : Fin 2 → P.K := fun state =>
    if state = 0 then
      (b - a * ratio) * (b - a)⁻¹
    else (ratio - 1) * (b - a)⁻¹
  have hfactor : ∀ originalBit bits,
      original originalBit bits =
        unary originalBit * first bits := by
    intro originalBit bits
    rw [← caiFuRecoveredWholeBlock_of_contractions
      a b hab original first second
      hfirstContraction hsecondContraction
      originalBit bits]
    fin_cases originalBit
    · change caiFuRecoveredZeroSlice a b
        first second bits = unary 0 * first bits
      unfold caiFuRecoveredZeroSlice
      rw [hdependent bits]
      simp [unary, div_eq_mul_inv]
      ring
    · change caiFuRecoveredOneSlice a b
        first second bits = unary 1 * first bits
      unfold caiFuRecoveredOneSlice
      rw [hdependent bits]
      simp [unary, div_eq_mul_inv]
      ring
  let portMap : Fin m → Fin n :=
    fun port => fullOrder.symm (some (tailOrder port))
  have htailLift := caiFuOneTableProductType_pullback
    P portMap (caiFuReindexedTable tailOrder first)
    hfirstProduct
  let tailTable : (Fin n → Fin 2) → P.K :=
    fun bits => first (fun port =>
      bits (fullOrder.symm (some port)))
  have htailEq :
      caiFuTablePullback portMap
        (caiFuReindexedTable tailOrder first) =
      tailTable := by
    funext bits
    simp [caiFuTablePullback, caiFuReindexedTable,
      portMap, tailTable]
  rw [htailEq] at htailLift
  let headTable : (Fin n → Fin 2) → P.K :=
    fun bits => unary (bits (fullOrder.symm none))
  have hhead := caiFuUnaryAtPort_productType
    P (fullOrder.symm none) unary
  have htotal := caiFuOneTableProductType_mul
    P headTable tailTable hhead htailLift
  have htable :
      (fun bits : Fin n → Fin 2 =>
        original (bits (fullOrder.symm none))
          (fun port => bits
            (fullOrder.symm (some port)))) =
      caiFuTableMul headTable tailTable := by
    funext bits
    exact hfactor (bits (fullOrder.symm none))
      (fun port => bits
        (fullOrder.symm (some port)))
  rw [htable]
  exact htotal

/-- In the non-product branch of Cai–Fu Theorem 3.5, two distinct
nonzero compatible product-type contractions cannot be linearly
dependent. A dependent pair would make the original table a unary
tensor of the first contraction. -/
theorem caiFuNonproductContractions_independent
    (P : SymPlGH.Statement.Presentation 2)
    {Port : Type} [Fintype Port]
    (original : Fin 2 → (Port → Fin 2) → P.K)
    (first second : (Port → Fin 2) → P.K)
    (a b : P.K) (hab : a ≠ b)
    (hfirstContraction : ∀ bits,
      first bits = original 0 bits +
        a * original 1 bits)
    (hsecondContraction : ∀ bits,
      second bits = original 0 bits +
        b * original 1 bits)
    (hfirstNonzero : ∃ bits, first bits ≠ 0)
    (hcompatible : CaiFuCompatibleType first second)
    {m n : ℕ}
    (tailOrder : Fin m ≃ Port)
    (fullOrder : Fin n ≃ Option Port)
    (hnotProduct : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage
        (fun bits : Fin n → Fin 2 =>
          original (bits (fullOrder.symm none))
            (fun port => bits
              (fullOrder.symm (some port)))))) :
    CaiFuTablePairIndependent first second := by
  by_contra hdependent
  obtain ⟨ratio, hratio⟩ :=
    caiFuTablePair_proportional_of_not_independent
      first second hfirstNonzero hdependent
  apply hnotProduct
  exact caiFuDependentContractions_fullProductType
    P original first second a b ratio hab
    hfirstContraction hsecondContraction
    hratio tailOrder fullOrder
    (hcompatible.first_reindexed_product_type
      P tailOrder)

end SymPlGH.Bridge
