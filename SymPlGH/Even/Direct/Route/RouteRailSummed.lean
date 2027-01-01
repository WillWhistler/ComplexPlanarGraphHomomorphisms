module

public import SymPlGH.Even.Direct.LabelledRouteData
public import SymPlGH.Even.Direct.Typed.TypedSelections
public import SymPlGH.Even.Direct.Route.RouteDatumFacts
public import SymPlGH.Even.Direct.Route.RouteTypedDatum

/-!
# The rails of the route are summed at every lift

Lemmas 14.36 and 14.37.

At the typed datum of the route the summed letters `railTyped` are read off the datum letters alone: the typed copy at
any lift of a datum letter is summed exactly when the datum letter is a rail letter of the catalogue, whatever the
permutations of the letters (`railTyped_routeLifted`). A rail of the route is a rail letter of the catalogue, so its
typed copy at every lift is summed (`routeRail_summed`), the converse of `routeSummed_rail`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record

section Rails

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (f : ℂ → (routeLetters X).K.K) (conj : (routeLetters X).K.K →+* (routeLetters X).K.K)
  (s : Letter → Equiv.Perm (ClassVariant D DL DR C))

/-- **A typed letter of the route is summed exactly when its datum letter is a rail letter of the catalogue**
(Lemmas 14.36 and 14.37), at every lift. -/
theorem railTyped_routeLifted (m : Equiv.Perm (ClassVariant D DL DR C))
    (j : Fin (2 * (routeKeyData X R).names.length)) :
    railTyped (ClassVariant D DL DR C) (routeKeyData X R).names (routeRail X)
      ((routeLifted (routeTD X R) f conj s).lo m j) =
        RouteCoupons.routeSm (routeKeyData X R) j := by
  have h3 : railTyped (ClassVariant D DL DR C) (routeKeyData X R).names (routeRail X)
      ((routeLifted (routeTD X R) f conj s).lo m j) =
      typedSm (routeKeyData X R) (ClassVariant D DL DR C)
        ((routeLifted (routeTD X R) f conj s).lo m j) := by
    unfold railTyped typedSm untypedOfTyped
    rw [routeRail_eq X R]
    exact decide_eq_decide.mpr (mem_routeRailLetters X R).symm
  rw [h3]
  exact typedSm_routeLifted (κ := routeKeyData X R) (routeTD X R) f conj (s := s) j m

/-- **The rails of the route are summed at every lift** (Lemmas 14.36 and 14.37): the typed copy at
every lift of the datum
letter of a rail is a summed letter. -/
theorem routeRail_summed (m : Equiv.Perm (ClassVariant D DL DR C)) (x : Letter) (hx : routeRail X x = true) :
    railTyped (ClassVariant D DL DR C) (routeKeyData X R).names (routeRail X)
      ((routeLifted (routeTD X R) f conj s).lo m ((routeDatumAt X R).lo x)) = true := by
  rw [railTyped_routeLifted X R f conj s]
  unfold RouteCoupons.routeSm
  exact decide_eq_true (routeRailIn X R x hx)

end Rails

end SymPlGH.Record.Direct
