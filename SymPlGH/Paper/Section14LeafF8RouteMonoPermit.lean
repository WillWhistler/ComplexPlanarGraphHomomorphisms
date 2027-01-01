module

public import SymPlGH.Paper.Section14LeafF8RouteMono
public import SymPlGH.Paper.Section14LeafF8PermitInterface

/-!
# The fused crossing of the route of `F₈` is the exchange (Section 14)

Section 14, the paragraph on `F₈`, "The label wires": the four wires pass each other by the exchange. Every crossing
of the code family of the route is the exchange of its physical codes (`routeFamily_cross`), and for `F₈` each of
these is the exchange of the wires (`routeExchange_swap_F8`). So the fused crossing of the route is the exchange of
the two fused points (`fusedCross_route_F8`), and on distinct fused points it is monomial (`mono_F8`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LeafF8.Permit

open SymPlGH.Record.Direct SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Evaluation.Frames
open scoped Matrix

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (hL2 : D.residuePalette.leftOrder = 2) (hR2 : D.residuePalette.rightOrder = 2)
  (gL : ∀ i, Even (D.residuePalette.left_grade i)) (gR : ∀ i, Even (D.residuePalette.right_grade i))
  (fL : ∀ i (x : Fin 8), D.presentation.field.complexEmbedding (D.presentation.leftFields.get i (x + 4)) =
    D.presentation.field.complexEmbedding (D.presentation.leftFields.get i x))
  (fR : ∀ i (x : Fin 8), D.presentation.field.complexEmbedding (D.presentation.rightFields.get i (x + 4)) =
    D.presentation.field.complexEmbedding (D.presentation.rightFields.get i x))
  (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))

include hL2 hR2 gL gR fL fR fourier in
/-- **The fused crossing of the route of `F₈` is the exchange**: it carries `e_a ⊗ e_b` to `e_b ⊗ e_a` for every two
fused points. -/
theorem fusedCross_route_F8 (p q : (routeFamily X).Pt × (routeFamily X).Pt) :
    (routeFamily X).fusedCross q p = if q = (p.2, p.1) then 1 else 0 := by
  obtain ⟨⟨s, b⟩, ⟨t, z⟩⟩ := p
  obtain ⟨⟨t', y⟩, ⟨s', a⟩⟩ := q
  by_cases hs : s = s'
  · by_cases ht : t = t'
    · subst hs ht
      rw [CodeFamily.fusedCross_mk, routeFamily_cross,
        SymPlGH.Paper.LeafF8.routeExchange_swap_F8 hL2 hR2 gL gR fL fR fourier X]
      simp only [swapM, Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
      by_cases h1 : a = b <;> by_cases h2 : y = z <;> simp_all <;> tauto
    · rw [(routeFamily X).fusedCross_eq_zero _ _ (Or.inr ht)]
      simp [Ne.symm ht]
  · rw [(routeFamily X).fusedCross_eq_zero _ _ (Or.inl hs)]
    simp [Ne.symm hs]

include hL2 hR2 gL gR fL fR fourier in
/-- **The fused crossing of the route of `F₈` is monomial on distinct points** (`Mono`). -/
theorem mono_F8 : Mono X := by
  intro p q _ hne
  rw [fusedCross_route_F8 X hL2 hR2 gL gR fL fR fourier] at hne
  by_contra h
  exact hne (ite_eq_right_iff.mpr fun e => absurd e h)

end SymPlGH.Paper.LeafF8.Permit
