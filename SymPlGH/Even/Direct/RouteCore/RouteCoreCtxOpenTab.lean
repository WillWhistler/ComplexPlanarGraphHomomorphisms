module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripPremises
public import SymPlGH.Even.Direct.Route.RouteHandleRouteL

/-!
# The entries of the table of the route read their runs at the lifted letters of the route

Lemmas 14.34 and 14.37. Every entry of the table of the route off the leaves
reads one run from the left lift of its output, and an enlarged leaf reads the lifts of a leaf on its target word
(`routeTable_lifts`). Read at the lifted letters of the route over the letters of the untyped datum and at any leaf
labels equal to the leaves of the core kinds, this is the condition on the table of the open facts of a context
(`routeTable_htabT`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **Every entry of the table of the route reads its runs at the lifted letters of the route**
(Lemmas 14.34 and 14.37; `routeTable_lifts`): off the leaves one run from the left lift of its output, at a leaf the
lifts of a leaf, at any leaf labels equal to the leaves of the core kinds. -/
theorem routeTable_htabT (leafL : ℕ → Bool)
    (hleaf : leafL =
      leafOfCore (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) :
    ∀ l u v e, (routeTableSide X).table l u v = some e →
      (leafL l = false → ReadsInRunAt (routeLiftedL (routeDatumAt X (routeTyping X)) (routeTD X (routeTyping X))
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)) e) ∧
      (leafL l = true → ∃ Z, LeafReads (routeLiftedL (routeDatumAt X (routeTyping X)) (routeTD X (routeTyping X))
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)) (routeEx X).letterOf e
          Z) := by
  subst hleaf
  exact fun _ _ _ _ he => routeTable_lifts X he

end Route

end SymPlGH.Record.Direct
