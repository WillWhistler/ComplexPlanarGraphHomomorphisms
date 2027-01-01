module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCurriedProductObstruction

/-!
# Product type is closed under normalized unary contraction

The exact deleted-factor tensor identity works at every unary weight.
The selected factor may lose its genuine two-point anchor at weight
zero, but every deleted factor still has an antipodal support
envelope. Each such factor is product type, and their finite product
recovers the contracted whole table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Contracting any physical port of a primitive product-type table
by any normalized unary weight remains in the official product-type
class after an arbitrary ordering of the retained ports. -/
theorem CaiFuPrimitivePresentation.deletePort_reindexedProductType
    (P : SymPlGH.Statement.Presentation 2)
    {Port : Type} [Fintype Port]
    {table : (Port → Fin 2) → P.K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port) (weight : P.K)
    {n : ℕ}
    (order : Fin n ≃ {port : Port // port ≠ removed}) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuReindexedTable order
          (caiFuDeletePortUnary table removed weight))) := by
  classical
  by_cases hsingleton : ∀ port : Port,
      presentation.partition.r removed port →
        port = removed
  · exact (presentation.deleteSingletonPort
      removed hsingleton weight).reindexed_product_type
        P order
  · push Not at hsingleton
    obtain ⟨survivor, hrelated, hsurvivor⟩ :=
      hsingleton
    have hreverse : presentation.partition.r
        survivor removed :=
      presentation.partition.iseqv.symm hrelated
    let restricted := caiFuRestrictedPartition
      presentation.partition removed
    let factor := presentation.deletedFactor
      removed weight
    let lifted : Quotient restricted →
        (Fin n → Fin 2) → P.K :=
      fun block bits => factor block
        (fun port => bits (order.symm port.val))
    have hlifted : ∀ block : Quotient restricted,
        FixedLanguageProductType P
          (caiFuOneTableLanguage (lifted block)) := by
      intro block
      obtain ⟨alpha, beta, hantipodal,
        hsupport, _⟩ :=
        presentation.deletedFactor_pairEnvelope
          removed weight weight block
      exact caiFuAntipodalPartitionFactor_pullbackProductType
        P restricted block (factor block)
        alpha beta hantipodal hsupport
        (fun port => order.symm port.val)
    have hproduct :=
      caiFuOneTableProductType_finiteProduct
        P lifted hlifted
    have hscaled := caiFuOneTableProductType_const_mul
      P presentation.scalar
      (fun bits => ∏ block : Quotient restricted,
        lifted block bits) hproduct
    have hfactor : ∀ remaining,
        caiFuDeletePortUnary table removed
          weight remaining =
        presentation.scalar *
          ∏ block : Quotient restricted,
            factor block
              (fun port => remaining port.val) := by
      intro remaining
      rw [presentation.deletePort_tensorIdentity
        removed weight remaining]
      rw [presentation.deletedFactor_product
        removed survivor hsurvivor hreverse
        weight remaining]
      ring
    have htable :
        caiFuReindexedTable order
          (caiFuDeletePortUnary table removed weight) =
        (fun bits : Fin n → Fin 2 =>
          presentation.scalar *
            ∏ block : Quotient restricted,
              lifted block bits) := by
      funext bits
      exact hfactor
        (fun port => bits (order.symm port))
    rw [htable]
    exact hscaled

/-- Every nonzero unary contraction of a primitive table has an
actual primitive presentation, even when the chosen weight is zero.
The product-type closure above supplies the presentation through the
checked semantic equivalence. -/
theorem CaiFuPrimitivePresentation.deletePort_nonzero_hasPrimitivePresentation
    (P : SymPlGH.Statement.Presentation 2)
    {Port : Type} [Fintype Port]
    {table : (Port → Fin 2) → P.K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port) (weight : P.K)
    (hnonzero : ∃ bits,
      caiFuDeletePortUnary table removed weight bits ≠ 0) :
    Nonempty (CaiFuPrimitivePresentation
      (caiFuDeletePortUnary table removed weight)) := by
  classical
  let retained := {port : Port // port ≠ removed}
  let order : Fin (Fintype.card retained) ≃ retained :=
    (Fintype.equivFin retained).symm
  have hproduct := presentation.deletePort_reindexedProductType
    P removed weight order
  exact (caiFuPortOrderProductType_iff_primitivePresentation
    P order (caiFuDeletePortUnary table removed weight)
    hnonzero).mp hproduct

end SymPlGH.Bridge
