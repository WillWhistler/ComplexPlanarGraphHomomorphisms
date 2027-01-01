module

public import SymPlGH.Paper.Section14RecordKitCatalogueRotCovers
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCovered
public import SymPlGH.Paper.Section14RecordAssemblyConcreteMoves

/-!
# The catalogue of the expansion covers the forms and the rotations at the matrix of the datum (Lemma 14.23)

At the matrix of the datum the catalogue of the expansion (`concreteCat`) covers the base vectors, the gather maps
and the number `1` of the operations of the kit on base-vector forms (`concreteCat_formsCovered`), and the transports of their rotations
(`concreteCat_rotCovered'`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (r : ℕ)

/-- The operations on forms, read across an equality of the banks, keep the label of the number `1`. -/
theorem KitFormOps.unitTag_cast {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {b b' : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (e : b = b') (ops : KitFormOps K Kt letters b Gen) : (e ▸ ops).unitTag = ops.unitTag := by
  subst e
  rfl

/-- **The catalogue has the number `1` on the empty string** at the label of the operations on forms. -/
theorem concreteCat_unit_isSome (e : routeBank X = fun s b => (recordKit X r).bank s ((recordKit X r).wire b)) :
    ((plusCatalogue X (routeBlocks X) (routeBanks X)).fixed (e ▸ routeFormOps X r).unitTag [] []).isSome := by
  have hu : (e ▸ routeFormOps X r).unitTag = unitTag X := KitFormOps.unitTag_cast e (routeFormOps X r)
  rw [hu, plusCatalogue_fixed_eq, gatherOf_unit]
  exact keyAt_isSome X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
    (extra_mem_plusKeys _ _ _ (unitKey_mem_kitExtra X (routeBlocks X) (routeBanks X))) rfl

/-- **The catalogue covers the base vectors and the gather maps of the forms** at the matrix of the datum. -/
theorem concreteCat_formsCovered : (concreteCat X).FormsCovered (recordKit X r) (concreteFormOps X r) :=
  ⟨fun s N h => concreteCat_base_isSome X r (recordKit_bank_eq X r).symm s N h,
    fun R₁ L₁ R₂ L₂ h₁ h₂ h₃ h₄ => concreteCat_gather_isSome X r (recordKit_bank_eq X r).symm R₁ L₁ R₂ L₂ h₁ h₂ h₃ h₄,
    concreteCat_unit_isSome X r (recordKit_bank_eq X r).symm⟩

/-- **The catalogue covers the transports of the rotations** of the forms at the matrix of the datum. -/
theorem concreteCat_rotCovered' : (concreteCat X).RotCovered (recordKit X r) (concreteFormOps X r) :=
  concreteCat_rotCovered X r (recordKit_bank_eq X r).symm

end Route

end SymPlGH.Paper.Section14Record
