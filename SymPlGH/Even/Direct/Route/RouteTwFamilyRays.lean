module

public import SymPlGH.Even.Direct.Route.RouteTDCouponsAt

/-!
# Finitely many rays of the family of the labelled frame of the route

Lemma 14.35, the finiteness of the bank in Lemma 14.37, Lemma 13.28 and Theorem 13.30, read in the
labelled frame of Lemma 14.24.

At a cyclic presentation of finite raw type, the code legs of the typed datum of the route on its slots have a physical
frame with its closure, its top wiring, finitely many rays of diagrams at every boundary and the realization of the
labelled twisted resolutions (`routeTD_parts`, the coupons of the datum being zero or bank members by
`routeTD_couponsMem`), so the family of the labelled frame of the route has finitely many rays in every arity
(`routeTwPlanarFamily_rays_finite`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- **The family of the labelled frame of the route has finitely many rays** (Lemmas 13.28 and 14.35, Theorem 13.30;
Lemma 14.24): at a cyclic presentation of finite raw type, in every arity, for the code legs of the typed datum
on its slots, the twists of the route and the action of the twists on the slot permutations. -/
theorem routeTwPlanarFamily_rays_finite (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (n : ℕ) :
    (projectiveRay ((routeLetters X).K.toMatrixValuePresentation ((routeTD X R).datum
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).slotWidth).K ''
      (twPlanarFamily (RecordCodeLegs.ofSlots ((routeTD X R).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)) (le_refl _) (routeTD_laws X R))
        (routeTwist X R)
        (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
          (routeSort_full X)))).functions n).Finite := by
  obtain ⟨-, PF, closure, top, rays, twist⟩ :=
    routeTD_parts X R Cp finite (routeTD_couponsMem X R)
  exact twPlanarFamily_rays_finite_of_physical closure top rays twist n

end Route

end SymPlGH.Record.Direct
