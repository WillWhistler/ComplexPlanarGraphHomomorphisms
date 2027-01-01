module

public import SymPlGH.Paper.Section14PermittedListsRoute
public import SymPlGH.Even.Direct.Route.RouteMoritaLines
public import SymPlGH.Even.Direct.Route.RouteWordTabs
public import SymPlGH.Even.Direct.Route.RouteTextFields
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessSmall

/-!
# Lemma 14.53 at the route, with no further hypothesis

`routeTD_permitted_and_actionGraph_preserved` proves the conclusion of Lemma 14.53 at the typed datum of the route
for any section, conjugation, twists, Morita lines, codes and slot twists satisfying the laws it lists. Here these
are the ones of the route itself: the section of the field of the letters and its conjugation, the permutations of
the table (`routePerm`), the twists of the route (`routeTwist`, `routeTwist_laws`), its Morita lines (`routeML`,
whose lines are the orientations of the typed names, total on the right), the code of the text labels
(`textLabelCode`) and the slot twist of the readers (`routeSlotTwistR`). The only hypothesis left is the one of the
conclusion: the operation preserves the supports of the members of the family of the labelled frame.

* `routeTD_permitted_and_actionGraph_preserved_printed`: **Lemma 14.53** at the route: (a) the slot blocks of the
  permitted lists `𝒮_Λ` of every coupon at every class and (b) their action graphs at every sort are preserved.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PermittedSupports

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.CopyPartition
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **Lemma 14.53 (the permitted lists and their graphs are supports; both are therefore preserved)**, at the
route: every operation preserving the supports of the members of the family of the labelled frame of the route
preserves (a) the slot blocks of the permitted lists `𝒮_Λ` of every coupon at every class, each list written as
the tuple of its values, and (b) the action graph of these permitted lists at every sort, the set of the triples
`(g, x, g(x))`. -/
theorem routeTD_permitted_and_actionGraph_preserved_printed
    {op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
      Fin (routeTDatum X).slotWidth}
    (hop : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots (routeTDatum X) (le_refl _) (routeTD_laws X (routeTyping X)))
        (routeTwist X (routeTyping X))
        (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
          (routeSort_full X)))).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (k : Fin (routeSignature (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).coupons)
    (β : (routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X)).ExtClass (routeML X)) :
    PreservesRelation op (SlotBlockRel (routeTDatum X) (le_refl _)
      ((routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routePerm X)).permitted (routeML X)
        (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
        (routeTwist X (routeTyping X)) (routeReaders X)
        ((routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
          (routePerm X)).liftedReader (routeReaders X)
          (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))) k β)) ∧
    ∀ x : (routeTDatum X).sorts,
      PreservesRelation op (ActionGraphRel (routeTDatum X) (le_refl _)
        (copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
        ((routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routePerm X)).permitted (routeML X)
          (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K))
          (routeTwist X (routeTyping X)) (routeReaders X)
          ((routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K) (routePerm X)).liftedReader (routeReaders X)
            (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))) k β)
        (nodeTwist (routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K) (routePerm X)).σ
          ((routeSignature (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K)).input k)
          ((routeSignature (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K)).output k) β.lift) x) :=
  routeTD_permitted_and_actionGraph_preserved (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routePerm X) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X)) (routeReaders X)
    (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeML X) (routeML_isLine X) (routeML_col X)
    (route_laws₀ X) (le_refl _) (routeTwist_laws X (routeTyping X))
    (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl)
      (tablePerm_dual D DL DR C X.fixed X.finite) (routeTD_laws X (routeTyping X)))
    (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X (routeTyping X)).one
    (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X))
    (routeTypedCouponsOf X (routeTyping X)) (textLabelCode (routeTDatum X))
    (readerCount_le_textLabelCount (routeTDatum X)) (routeLifted_dim_pos X) (routeSlotTwistR X) hop k β

end SymPlGH.Paper.PermittedSupports
