module

public import SymPlGH.Even.Direct.Route.RouteWordTabs
public import SymPlGH.Even.Direct.Route.RouteMoritaLines

/-!
# A reader slot of the typed datum of the route

Lemma 14.37, at the typed datum of the route (Lemma 14.24). The letters of the route
have positive dimension, so they have readers (`routeReaders_pos`), and the typed letter of a letter at a lift has the
readers of the letter (`routeTD_readerCount_lifted`). So the typed datum of the route has a reader slot
(`routeS₀`): the first reader of the typed letter of the first letter at the unit lift, the default slot of the leaf
programs of the walk.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- The first letter of the route. -/
def routeLetter₀ : Fin (2 * (routeKeyData X (routeTyping X)).names.length) :=
  ⟨0, by have := routeNames_pos X (routeTyping X); omega⟩

/-- **A reader slot of the typed datum of the route**: the first reader of the typed letter of the first letter at the
unit lift. -/
def routeS₀ : Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a) :=
  ⟨(routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X)).lo 1 (routeLetter₀ X),
    ⟨0, by
      rw [routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X) 1 (routeLetter₀ X)]
      exact routeReaders_pos X (routeML X) (routeLetter₀ X)⟩⟩

end Route

end SymPlGH.Record.Direct
