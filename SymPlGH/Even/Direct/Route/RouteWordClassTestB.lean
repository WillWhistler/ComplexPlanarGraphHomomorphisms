module

public import SymPlGH.Even.Direct.Route.RouteWordTabs
public import SymPlGH.Even.Direct.Route.RouteRestRows

/-!
# The class condition at the route at the reached test

Lemma 14.36.

The class condition on the lifted words of line letters from a reached block (`routeWordClassTestR`) holds at every
lift and column whose reached test is true (`routeWordClassTestRB`): the test decides the reached relation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
  (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
    (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X (routeTyping X))))
  (hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c)
  (hrow : ∀ x, M.isLine x → ∀ i b, ∃ c, 0 < M.mult x i b c)

set_option hygiene false in
/-- The lifted letters of the route on the letters of its untyped datum. -/
local notation "𝔗" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))

set_option hygiene false in
/-- The untyped datum of the route. -/
local notation "𝔘" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

set_option hygiene false in
/-- The action of the twists on the slot permutations of the route. -/
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))

/-- **The class condition at the route holds at every lift and column with a true reached test** (Lemma 14.36; the
hypothesis `htestR`): the reached test decides the reached relation (`reachedB_iff`), and the
condition holds from a reached block (`routeWordClassTestR`). -/
theorem routeWordClassTestRB
    (H : TypedCouponsOf (routeTD X (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X)))
    {op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
      Fin (routeTDatum X).slotWidth} (hmal : SymPlGH.IsMalTsev op)
    (hop' : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m →
        PreservesRelation op (fun a => F a ≠ 0)) :
    ∀ (W' : List (Fin (𝔘).letters)) (ρ' : Equiv.Perm (ClassVariant D DL DR C)) (c : Fin M.blocks)
      (Kc : Fin (routeWordClasses X M hML hcol hrow).classes), reachedB ((𝔗).Reached M) ρ' c = true →
      (∀ y ∈ (𝔗).word W' (leftLift (𝔗).σ W' ρ'), M.isLine y) →
      PreservesRelation op fun t : Fin ((𝔗).word W' (leftLift (𝔗).σ W' ρ')).length → Fin (routeTDatum X).slotWidth =>
        ∃ pos, t = posCode (le_refl _) ((𝔗).word W' (leftLift (𝔗).σ W' ρ')) pos ∧
          (M.leftOf (selectedAt ((𝔗).word W' (leftLift (𝔗).σ W' ρ')) pos) c).bind
            ((routeWordClasses X M hML hcol hrow).classOf (leftLift (𝔗).σ W' ρ')) = some Kc :=
  fun W' ρ' c Kc hb hW => routeWordClassTestR X M hML hcol hrow H hmal hop' W' ρ' c Kc
    ((reachedB_iff ((𝔗).Reached M) ρ' c).1 hb) hW

end Route

end SymPlGH.Record.Direct
