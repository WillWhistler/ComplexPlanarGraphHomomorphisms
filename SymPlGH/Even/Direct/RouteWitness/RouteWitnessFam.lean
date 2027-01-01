module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessWalk
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkFamily
public import SymPlGH.Even.Direct.Route.RouteRootWalk

/-!
# The support witness of the record of the text at the route from the walks of the route along its inputs

See Lemma 14.36, with Lemma 12.4.

The support witness from the walk of the route (`RouteWitnessAt.of_routeWalk`) at the walks of the route at the
inputs (`routeWalkFam`), the facts of the domain of the text at the root of every walk (`routeRootAt_walk`):
`RouteWitnessAt.of_routeFam`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped NumberField BigOperators

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Route

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
/-- The typed core of the route. -/
local notation "𝐂" => routeTD X (routeTyping X)
set_option hygiene false in
/-- The untyped core of the route. -/
local notation "𝐂₀" => routeDatumAt X (routeTyping X)
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
/-- The expansion of the route. -/
local notation "𝐗" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
set_option hygiene false in
/-- The compressed expressions of the route with the readers at the cuts. -/
local notation "𝐞" => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X)

set_option hygiene false in
/-- The action of the twists on the slot permutations of the route. -/
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
/-- The reorders of the slots of the copies of the route. -/
local notation "𝔱𝔰" => copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
/-- The twist laws of the route. -/
local notation "𝔥𝔄" => routeTwist_laws X (routeTyping X)
set_option hygiene false in
/-- The twists of the letters of the route. -/
local notation "𝔥𝔗" => routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl)
  (tablePerm_dual D DL DR C X.fixed X.finite) (routeTD_laws X (routeTyping X))
set_option hygiene false in
/-- The duals of the letter permutations of the route. -/
local notation "𝔪" => tablePerm_dual D DL DR C X.fixed X.finite
set_option hygiene false in
/-- The twist of the identity of the route. -/
local notation "𝔥𝔄₁" => (routeTwist_laws X (routeTyping X)).one
set_option hygiene false in
/-- The entries of the untyped core of the route in the range of the section. -/
local notation "𝔣₀" => routeDatum_rangeSection X (routeTyping X)
set_option hygiene false in
/-- The entries of the typed core of the route in the range of the section. -/
local notation "𝔣₁" => routeTD_rangeSection X (routeTyping X)

set_option hygiene false in
/-- The walks of the route at the inputs. -/
local notation "𝕎" => routeWalkFam 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (routeTDatum X)) hrd hrL M 𝐗 op hop couponOutL carries island tl loT un hun hunlo (routeActsOnSortsR X) hcountU
      hreaders₀ (routeSlotTwistR X) Pf cf mkf Tmf Wsf Wof wpf D₀f hEf hlo hdual hmate Hout Qw B dflt refOff hclosed hD
        hRD hwb hwn (routeReaders_pos X M) htvY hrailY hfitY hcover₀ hcover hcoup

/-- **The support witness of the record of the text at the route from the walks of the route at the inputs**
(Lemmas 12.4, 12.5 and 14.36): `RouteWitnessAt.of_routeWalk` at the walks of the route at the inputs,
with the facts of the domain of the text at their roots when every live labelling reads a turn tuple at the values of
the group words. -/
theorem RouteWitnessAt.of_routeFam (st : Input D → MacroState) (hq₀ : 0 < (routeTDatum X).slotWidth)
    (hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
    (hrL : ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X))
    (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X (routeTyping X))))
    (hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c) (hrow : ∀ x, M.isLine x → ∀ i b, ∃ c, 0 < M.mult x i b c)
            {op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
      Fin (routeTDatum X).slotWidth}
    {hop : TwistOperation ((routeTDatum X).sortFrame (le_refl _) Finset.univ) op}
    {couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons →
      (routeTDatum X).Perms → TSel (routeReaders X) → TSel (routeReaders X)}
    {carries : Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons → Bool} {island : CExpr ((𝐂₀).datum 𝐟 𝐜).signature → Bool}
        (tl : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter)
    (loT : Letter → Fin (𝐂.datum 𝐟 𝐜).letters)
    (un : Fin (𝐂.datum 𝐟 𝐜).letters → Fin (𝐂₀.datum 𝐟 𝐜).letters)
    (hun : ∀ x, (𝐂.datum 𝐟 𝐜).readerCount x = (routeReaders X) (un x))
    (hunlo : ∀ l a, un ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).lo l a) = a)
    (hcountU : ∀ a, (𝐂₀.datum 𝐟 𝐜).readerCount (un a) = (𝐂.datum 𝐟 𝐜).readerCount a)
    (hreaders₀ : ∀ l a, (𝐂.datum 𝐟 𝐜).readerCount ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).lo l a) =
    (𝐂₀.datum 𝐟 𝐜).readerCount a)
    (Pf : (Input D) → DecoProgram)
    (cf : (Input D) → CExpr (𝐂₀.datum 𝐟 𝐜).signature)
    (mkf : (Input D) → StartMarks)
    (Tmf : (Input D) → List (ℕ × DecoSel (𝐂₀.datum 𝐟 𝐜) ℕ))
    (Wsf Wof : (Input D) → List GroupWordNode)
    (wpf : (Input D) → CExpr (𝐂₀.datum 𝐟 𝐜).signature → List ℕ)
    (D₀f : (Input D) → List (Fin (textLabelCount (routeTDatum X))) → DecoReading (𝐂₀.datum 𝐟 𝐜))
    {e₀f : (Input D) → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []}
    {psf : (Input D) → List ℕ}
    (hEf : ∀ ξ, CExpr.expandVars 𝐗 (eraseDecorated (Pf ξ)) (cf ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ))
    (hlo : ∀ x l, loT (tl x l) = (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).lo l (𝐗.letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ (𝐗.letterOf x) * l) = dualLetter (tl x
      l))
    (hmate : ∀ x, (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ (𝐗.letterOf (dualLetter x)) =
    ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ (𝐗.letterOf x))⁻¹)
    (Hout : ∀ ξ, (Y : List (Fin (textLabelCount (routeTDatum X)))) → CExpr (𝐂₀.datum 𝐟 𝐜).signature → List (Fin
      (textLabelCount (routeTDatum X))) → ℕ → Equiv.Perm (ClassVariant D DL DR C) →
      (rwAL 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X
        (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 tl loT un hun hunlo (routeActsOnSortsR X)
        hcountU (routeSlotTwistR X) (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ)
        (D₀f ξ) hlo hdual hmate Y).Sel →
      (rwAL 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X
        (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 tl loT un hun hunlo (routeActsOnSortsR X)
        hcountU (routeSlotTwistR X) (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ)
        (D₀f ξ) hlo hdual hmate Y).Sel)
    (Qw : (Input D) → CExpr (𝐂₀.datum 𝐟 𝐜).signature → SelWord (𝐂.datum 𝐟 𝐜) → Prop)
    (B : ∀ ξ, RouteWalkLeafFacts 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
      X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode
        (routeTDatum X)) hrd hrL M 𝐗 couponOutL carries island tl
    loT
    un hun hunlo (routeActsOnSortsR X) hcountU hreaders₀ (routeSlotTwistR X) (Pf ξ) (cf ξ) (mkf ξ) (Tmf ξ) (Wsf ξ)
      (Wof ξ) (wpf ξ) (D₀f ξ) hlo hdual hmate
      (fun Y => rwHO 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
        (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 tl loT un
        hun hunlo (routeActsOnSortsR X) hcountU (routeSlotTwistR X) (Pf ξ) (cf ξ) (mkf ξ)
        (Wsf ξ) (D₀f ξ) hlo hdual hmate Y (Hout ξ Y)) (Qw ξ))
    (dflt : ∀ ξ, (r : Fin (Fintype.card ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).RdVar (e₀f ξ) (CExpr.selectOf 𝐗
      (eraseDecorated
    (Pf ξ)) (hEf ξ))))) →
    Fin ((𝐂.datum 𝐟 𝐜).slots ((𝐂.datum 𝐟 𝐜).sortFrameSort Finset.univ
      ((𝐂.datum 𝐟 𝐜).sortFrameCode Finset.univ ((𝐂.datum 𝐟 𝐜).letterSort
        ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).rdLetter (e₀f ξ) (CExpr.selectOf 𝐗 (eraseDecorated (Pf ξ)) (hEf ξ)) r))
        (Finset.mem_univ _)))))
    (refOff : (Input D) → ℕ × DecoLetter → Bool)
    (hclosed : ∀ ξ, hop.Closed ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).textLayout (routeTD_laws X (routeTyping X))
      (le_refl _) (e₀f ξ) (CExpr.selectOf 𝐗
    (eraseDecorated (Pf ξ)) (hEf ξ))
    Finset.univ 𝔱𝔰 (occTwist (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))
      (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (hEf ξ) M)
    (rwPi 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M 𝐗 (routeSlotTwistR X) (Pf ξ) (cf ξ) (hEf ξ))
    (rwPi_spec 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders
      X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M 𝐗 (routeSlotTwistR X) (Pf ξ) (cf ξ) (hEf ξ))
    (fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
    (occPermitted (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))
      (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (hEf ξ) M (routeMat 𝐂₀ 𝐟 𝐜)
        (routeTwist X (routeTyping X)) (routeReaders X)
        (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)))
    (fun _ => Finset.mem_univ _) []))
    (hD : ∀ ξ, PreservesRelation op (rwD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X
      (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _)
        M 𝐗 (routeSlotTwistR X) (Pf ξ) (cf ξ) (hEf ξ)))
    (hRD : ∀ ξ, ∀ z, rwD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) M 𝐗
        (routeSlotTwistR X) (Pf ξ) (cf ξ) (hEf ξ) z →
    RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟 𝐜).LiftNatural (routeTD_laws X
      (routeTyping X))
      (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜
        (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X)))
      (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗
        (eraseDecorated (Pf ξ))) (cf ξ)
      (rwY 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (le_refl _) (textLabelCode (routeTDatum X)) 𝐗 (Pf
        ξ) (cf ξ) (hEf ξ) z))
    (hwb : ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, IsWordNode g →
    ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {ps' : List ℕ},
    CExpr.expandVars 𝐗 (eraseDecorated (Pf ξ)) g = some (E, ps') →
      ∀ p ∈ (wpf ξ) g, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2)
    (hwn : ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, IsWordNode g → ((wpf ξ) g).Nodup)
    (htvY : ∀ ξ, ∀ Y, (RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟 𝐜).LiftNatural
      (routeTD_laws X (routeTyping X))
      (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜
        (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X)))
      (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗
        (eraseDecorated (Pf ξ))) (cf ξ) Y) →
    TurnValuesAtK (TurnRefOK (refOff ξ)
        (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ) (Pf
        ξ) (wpf
          ξ)))
      (fun j => ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).liftKinds 1 (e₀f ξ)).getD j .unit) (wordCoords (eraseDecorated
        (Pf ξ)) 𝐗
        (wpf ξ) (cf ξ)) (psf ξ)
      (turnStartVar (mkf ξ).1 (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (Pf ξ))
        hreaders₀ (cf
        ξ) (Tmf ξ) (Pf ξ) (wpf ξ)))
      (turnValue (Equiv.Perm (ClassVariant D DL DR C)) 𝔱𝔰 (Wof ξ) (Pf ξ)
        (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ) (Pf
        ξ) (wpf
          ξ))
        (liftLeaf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (textLabelCode (routeTDatum X))
          (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (cf ξ) Y))
      (turnLit (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf
        ξ) (Pf
        ξ) (wpf ξ))) Y
      (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗.letterOf tl (Pf ξ))
          (rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X
          (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 loT un hcountU (routeSlotTwistR X) (Pf
          ξ) (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y))
        (rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X
        (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 hreaders₀ (routeSlotTwistR X) (Pf ξ) (cf
        ξ) (Tmf ξ) (Wof ξ) (wpf ξ) Y) (cf ξ)
          0))
    (hrailY : ∀ ξ, ∀ m (_hm : m < (wordCoords (eraseDecorated (Pf ξ)) 𝐗 (wpf ξ) (cf ξ)).length),
    turnLit (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ)
      (Pf ξ)
      (wpf ξ)) m = none →
    ¬ TurnRefOK (refOff ξ) (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (Pf ξ)) hreaders₀
      (cf ξ)
      (Tmf ξ) (Pf ξ) (wpf ξ)) m →
    ∃ (w : FreeGroup ℕ) (s₀ : Σ t, Fin ((𝐂.datum 𝐟 𝐜).slots t)), ∀ Y, (RouteDom (routeReaders X) (textLabelCode
      (routeTDatum X))
      (fun k ρ => (𝐂.datum 𝐟 𝐜).LiftNatural (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ
        ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist
        X (routeTyping X)) ρ k)
      (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (cf ξ) Y) →
      ∀ (t : Fin (textLabelCount (routeTDatum X))) (x : Fin (𝐂.datum 𝐟 𝐜).letters) (i : Fin ((𝐂.datum 𝐟 𝐜).readerCount
        x)),
        (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗.letterOf tl (Pf ξ))
            (rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted
            X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 loT un hcountU (routeSlotTwistR X)
            (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y))
          (rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X
          (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 hreaders₀ (routeSlotTwistR X) (Pf ξ)
          (cf ξ) (Tmf ξ) (Wof ξ) (wpf ξ) Y) (cf
            ξ) 0)[m]? = some t →
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).kindAt 1 (e₀f ξ) (wordCoords (eraseDecorated (Pf ξ)) 𝐗 (wpf ξ) (cf
        ξ))[m] =
          .reader x →
        t.val = i.val →
          (⟨(𝐂.datum 𝐟 𝐜).letterSort x, i⟩ : Σ s, Fin ((𝐂.datum 𝐟 𝐜).slots s)) =
            FreeGroup.lift (fun j => twSlotList 𝔱𝔰 (liftLeaf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (textLabelCode
            (routeTDatum X))
              (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (cf ξ) Y j).1
                (liftLeaf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (textLabelCode (routeTDatum X))
                  (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (cf ξ) Y j).2) w s₀)
    (hfitY : ∀ ξ, ∀ Y, (RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟
      𝐜).LiftNatural (routeTD_laws X (routeTyping X))
      (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜
        (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X)))
      (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗
        (eraseDecorated (Pf ξ))) (cf ξ) Y) →
    OracleFits (wpf ξ) (decoAlg (typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗.letterOf tl (Pf ξ))
        (rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X
        (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 loT un hcountU (routeSlotTwistR X) (Pf ξ)
        (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y))
      (rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X
        (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 hreaders₀ (routeSlotTwistR X) (Pf ξ) (cf
        ξ) (Tmf ξ) (Wof ξ) (wpf ξ) Y)
      (fun g σ => (Qw ξ) g (DecoSel.den (typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗.letterOf tl (Pf ξ))
        (rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X
        (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 loT un hcountU (routeSlotTwistR X) (Pf ξ)
        (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y)
          σ)) (cf ξ) 0)
    (hcover₀ : ∀ ξ, ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity (e₀f ξ) →
    (j ∈ (psf ξ) ∨ j ∈ wordCoords (eraseDecorated (Pf ξ)) 𝐗 (wpf ξ) (cf ξ)) ∨
      (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).FreeCoord (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X
        (routeTyping X)) 1 (e₀f ξ) j)
    (hcover : ∀ ξ, ∀ (g : CExpr (𝐂₀.datum 𝐟 𝐜).signature) (ρ : Equiv.Perm (ClassVariant D DL DR C))
      {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {qs : List ℕ},
      CExpr.expandVars 𝐗 (eraseDecorated (Pf ξ)) g = some (E, qs) →
    ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2 →
      (j ∈ qs ∨ j ∈ wordCoords (eraseDecorated (Pf ξ)) 𝐗 (wpf ξ) g) ∨
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).FreeCoord (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist
        X (routeTyping X)) ρ E.2.2 j)
    (hcoup : ∀ ξ, ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (k : Fin (𝐂₀.datum 𝐟 𝐜).signature.coupons)
    (ℓ : (Fin (∑ j, LiftedLetters.textWidth (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X))
      (le_refl _) (e₀f ξ)
      (CExpr.selectOf 𝐗 (eraseDecorated (Pf ξ)) (hEf ξ)) j) → Fin (routeTDatum X).slotWidth) →
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (𝐂.datum 𝐟 𝐜).Perms (routeReaders X)
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := (𝐂₀.datum 𝐟 𝐜).signature) k)),
    CExpr.CouponOccurs 𝐗 (eraseDecorated (Pf ξ)) (cf ξ) k →
    PosNodes (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
      couponOutL 𝔱𝔰
      (fun z => liftLeaf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (textLabelCode (routeTDatum X))
        (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (cf ξ)
        (rwY 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (le_refl _) (textLabelCode (routeTDatum X)) 𝐗 (Pf
        ξ) (cf ξ) (hEf ξ) z))
      (LiftedLetters.textStart (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X)) (le_refl _) (e₀f
        ξ) (CExpr.selectOf 𝐗 (eraseDecorated (Pf ξ))
        (hEf ξ))
        Finset.univ 𝔱𝔰 (occTwist (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))
          (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (hEf ξ) M)
        (rwPi 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders
        X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M 𝐗 (routeSlotTwistR X) (Pf ξ) (cf ξ) (hEf
        ξ))
        (rwPi_spec 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
        (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M 𝐗 (routeSlotTwistR X) (Pf
        ξ) (cf ξ) (hEf ξ))
        (fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
        (occPermitted (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))
          (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (hEf ξ) M (routeMat 𝐂₀ 𝐟 𝐜)
          (routeTwist X (routeTyping X))
            (routeReaders X)
          (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)))
        (fun _ => Finset.mem_univ _) [] (dflt ξ))
      (rwD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
        (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) M 𝐗 (routeSlotTwistR X) (Pf ξ)
        (cf ξ) (hEf ξ)) ρ
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) ℓ)
    (harity : ∀ x, textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X)) (routeCodeLegs X) 𝐗
        (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 (st x) =
      ∑ j, LiftedLetters.textWidth (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X)) (le_refl _)
        (𝕎 x).e₀ (CExpr.selectOf 𝐗 (𝕎 x).ws (𝕎 x).hE) j)
    (WL : WordLines M) (hsize : ∀ b, 0 < M.size b)
    {r₀ : ℕ} [NeZero r₀]
    (hqr : (routeTDatum X).slotWidth ≤ r₀) (dfl : Fin r₀) {E A' : Type} (eE : BitEncoding E) (eA : BitEncoding A')
    (FI : RouteFoldInputs 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) hrd hrL M 𝔱𝔰 𝐗
        (SelAlg.explicit (routeTDatum X))
      Finset.univ [] op hop couponOutL carries island (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 st 𝕎 harity WL
        hsize 𝔥𝔄
      𝔥𝔗 𝔪 𝔥𝔄₁ 𝔣₀ 𝔣₁ (routeWordTotalLines X M hML hcol hrow) (InputBits D) hqr dfl eE eA)
    (laws₀ : ((𝐂₀).datum 𝐟 𝐜).Laws)
    (hcount : ∀ x, 0 < (routeTDatum X).readerCount x)
        (couponLetters : ∀ ρ k g (tu : TSel (routeReaders X)), tu.letters = ((𝐂₀).datum 𝐟 𝐜).signature.input k →
      (couponOutL ρ k g tu).letters = ((𝐂₀).datum 𝐟 𝐜).signature.output k)
    {couponOutLM : Equiv.Perm (ClassVariant D DL DR C) → Fin (routeSignatureM 𝐂₀ 𝐟 𝐜).coupons →
      (routeTDatum X).Perms → TSel (routeReaders X) → TSel (routeReaders X)}
    (hco : ∀ ρ k g tu, couponOutLM ρ (((𝐂₀).datum 𝐟 𝐜).embedIdx k) g tu = couponOutL ρ k g tu)
    (φK : (routeLetters X).K.K →+* (routeLetters X).K.K)
    (hφ : ∀ x, (routeLetters X).K.complexEmbedding (φK x) = (routeLetters X).K.complexEmbedding x)
    (hfam : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (hexp : ∀ x, CExpr.expandVars 𝐗 (EvenDatumCore.routeWordsC (routeCutsOf X) (st x)) (𝐞 (st x)) =
      CExpr.expandVars 𝐗 (𝕎 x).ws (𝕎 x).c)
    (hliveA : ∀ ξ Y, RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟 𝐜).LiftNatural
      (routeTD_laws X (routeTyping X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜
        (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X)))
        (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗
        (eraseDecorated (Pf ξ))) (cf ξ) Y → ∀ ℓ,
      (𝐂.datum 𝐟 𝐜).LiftConsistentNode (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ
          ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜)
          (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) 1 (e₀f ξ) ℓ →
        Agrees (textLabelCode (routeTDatum X)) hrL (e₀f ξ) ℓ (psf ξ) Y →
        twRecord (𝐂.datum 𝐟 𝐜) (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeMat 𝐂₀ 𝐟
        𝐜) (routeTwist X (routeTyping X)) (routeReaders X)
            ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).liftedReader (routeReaders X) (routeTD_readerCount_lifted X
            (routeTyping X) _ _ (routePerm X))) (e₀f ξ) ℓ ≠ 0 →
          Agrees (textLabelCode (routeTDatum X)) hrL (e₀f ξ) ℓ (wordCoords (eraseDecorated (Pf ξ)) 𝐗 (wpf ξ) (cf ξ))
            (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗.letterOf tl (Pf ξ))
                (rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
                (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 loT
                un hcountU (routeSlotTwistR X) (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y))
              (rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
              (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗
              hreaders₀ (routeSlotTwistR X) (Pf ξ) (cf ξ) (Tmf ξ) (Wof ξ) (wpf ξ) Y) (cf ξ) 0)) :
    RouteWitnessAt X st :=
  RouteWitnessAt.of_routeWalk X st hq₀ hrd hrL M hML hcol hrow 𝕎 harity WL hsize hqr dfl eE eA FI laws₀ hcount (fun _
    => Finset.mem_univ _) (fun _ _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) couponLetters hco φK hφ
      hfam hexp (fun x => routeRootAt_walk 𝐂 𝐟 𝐜
      (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
        (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode (routeTDatum X))
        hrd hrL M 𝐗 op hop couponOutL carries island tl loT un hun hunlo (routeActsOnSortsR X) hcountU hreaders₀
        (routeSlotTwistR X) (Pf x) (cf x) (mkf x) (Tmf x) (Wsf x) (Wof x) (wpf x) (D₀f x) (hEf x) hlo hdual hmate
        (Hout x) (Qw x) (B x) (dflt x) (refOff x) (hclosed x) (hD x) (hRD x) (hwb x) (hwn x) (routeReaders_pos X M)
        (htvY x) (hrailY x) (hfitY x) (hcover₀ x) (hcover x) (hcoup x) 𝔥𝔄 𝔥𝔗 (hliveA x))

set_option genInjectivity false
set_option genSizeOfSpec false

/-- **The parts of the support witness at the route** (Lemma 14.36): the data and the facts of
`RouteWitnessAt.of_routeFam` at the states `st`. -/
structure RouteWitnessParts (st : Input D → MacroState) : Type 1 where
  hq₀ : 0 < (routeTDatum X).slotWidth
  hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X)
  hrL : ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X)
  M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X))
  hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X (routeTyping X)))
  hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c
  hrow : ∀ x, M.isLine x → ∀ i b, ∃ c, 0 < M.mult x i b c
  op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
      Fin (routeTDatum X).slotWidth
  hop : TwistOperation ((routeTDatum X).sortFrame (le_refl _) Finset.univ) op
  couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons →
      (routeTDatum X).Perms → TSel (routeReaders X) → TSel (routeReaders X)
  carries : Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons → Bool
  island : CExpr ((𝐂₀).datum 𝐟 𝐜).signature → Bool
  tl : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter
  loT : Letter → Fin (𝐂.datum 𝐟 𝐜).letters
  un : Fin (𝐂.datum 𝐟 𝐜).letters → Fin (𝐂₀.datum 𝐟 𝐜).letters
  hun : ∀ x, (𝐂.datum 𝐟 𝐜).readerCount x = (routeReaders X) (un x)
  hunlo : ∀ l a, un ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).lo l a) = a
  hcountU : ∀ a, (𝐂₀.datum 𝐟 𝐜).readerCount (un a) = (𝐂.datum 𝐟 𝐜).readerCount a
  hreaders₀ : ∀ l a, (𝐂.datum 𝐟 𝐜).readerCount ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).lo l a) =
    (𝐂₀.datum 𝐟 𝐜).readerCount a
  Pf : (Input D) → DecoProgram
  cf : (Input D) → CExpr (𝐂₀.datum 𝐟 𝐜).signature
  mkf : (Input D) → StartMarks
  Tmf : (Input D) → List (ℕ × DecoSel (𝐂₀.datum 𝐟 𝐜) ℕ)
  Wsf : (Input D) → List GroupWordNode
  Wof : (Input D) → List GroupWordNode
  wpf : (Input D) → CExpr (𝐂₀.datum 𝐟 𝐜).signature → List ℕ
  D₀f : (Input D) → List (Fin (textLabelCount (routeTDatum X))) → DecoReading (𝐂₀.datum 𝐟 𝐜)
  e₀f : (Input D) → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []
  psf : (Input D) → List ℕ
  hEf : ∀ ξ, CExpr.expandVars 𝐗 (eraseDecorated (Pf ξ)) (cf ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ)
  hlo : ∀ x l, loT (tl x l) = (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).lo l (𝐗.letterOf x)
  hdual : ∀ x l, tl (dualLetter x) ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ (𝐗.letterOf x) * l) = dualLetter (tl x
      l)
  hmate : ∀ x, (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ (𝐗.letterOf (dualLetter x)) =
    ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ (𝐗.letterOf x))⁻¹
  Hout : ∀ ξ, (Y : List (Fin (textLabelCount (routeTDatum X)))) → CExpr (𝐂₀.datum 𝐟 𝐜).signature → List (Fin
      (textLabelCount (routeTDatum X))) → ℕ → Equiv.Perm (ClassVariant D DL DR C) →
      (rwAL 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X
        (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 tl loT un hun hunlo (routeActsOnSortsR X)
        hcountU (routeSlotTwistR X) (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ)
        (D₀f ξ) hlo hdual hmate Y).Sel →
      (rwAL 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X
        (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 tl loT un hun hunlo (routeActsOnSortsR X)
        hcountU (routeSlotTwistR X) (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ)
        (D₀f ξ) hlo hdual hmate Y).Sel
  Qw : (Input D) → CExpr (𝐂₀.datum 𝐟 𝐜).signature → SelWord (𝐂.datum 𝐟 𝐜) → Prop
  B : ∀ ξ, RouteWalkLeafFacts 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
      X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode
        (routeTDatum X)) hrd hrL M 𝐗 couponOutL carries island tl
    loT
    un hun hunlo (routeActsOnSortsR X) hcountU hreaders₀ (routeSlotTwistR X) (Pf ξ) (cf ξ) (mkf ξ) (Tmf ξ) (Wsf ξ)
      (Wof ξ) (wpf ξ) (D₀f ξ) hlo hdual hmate
      (fun Y => rwHO 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
        (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 tl loT un
        hun hunlo (routeActsOnSortsR X) hcountU (routeSlotTwistR X) (Pf ξ) (cf ξ) (mkf ξ)
        (Wsf ξ) (D₀f ξ) hlo hdual hmate Y (Hout ξ Y)) (Qw ξ)
  dflt : ∀ ξ, (r : Fin (Fintype.card ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).RdVar (e₀f ξ) (CExpr.selectOf 𝐗
      (eraseDecorated
    (Pf ξ)) (hEf ξ))))) →
    Fin ((𝐂.datum 𝐟 𝐜).slots ((𝐂.datum 𝐟 𝐜).sortFrameSort Finset.univ
      ((𝐂.datum 𝐟 𝐜).sortFrameCode Finset.univ ((𝐂.datum 𝐟 𝐜).letterSort
        ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).rdLetter (e₀f ξ) (CExpr.selectOf 𝐗 (eraseDecorated (Pf ξ)) (hEf ξ)) r))
        (Finset.mem_univ _))))
  refOff : (Input D) → ℕ × DecoLetter → Bool
  hclosed : ∀ ξ, hop.Closed ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).textLayout (routeTD_laws X (routeTyping X))
      (le_refl _) (e₀f ξ) (CExpr.selectOf 𝐗
    (eraseDecorated (Pf ξ)) (hEf ξ))
    Finset.univ 𝔱𝔰 (occTwist (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))
      (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (hEf ξ) M)
    (rwPi 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M 𝐗 (routeSlotTwistR X) (Pf ξ) (cf ξ) (hEf ξ))
    (rwPi_spec 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders
      X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M 𝐗 (routeSlotTwistR X) (Pf ξ) (cf ξ) (hEf ξ))
    (fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
    (occPermitted (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))
      (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (hEf ξ) M (routeMat 𝐂₀ 𝐟 𝐜)
        (routeTwist X (routeTyping X)) (routeReaders X)
        (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)))
    (fun _ => Finset.mem_univ _) [])
  hD : ∀ ξ, PreservesRelation op (rwD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X
      (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _)
        M 𝐗 (routeSlotTwistR X) (Pf ξ) (cf ξ) (hEf ξ))
  hRD : ∀ ξ, ∀ z, rwD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) M 𝐗
        (routeSlotTwistR X) (Pf ξ) (cf ξ) (hEf ξ) z →
    RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟 𝐜).LiftNatural (routeTD_laws X
      (routeTyping X))
      (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜
        (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X)))
      (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗
        (eraseDecorated (Pf ξ))) (cf ξ)
      (rwY 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (le_refl _) (textLabelCode (routeTDatum X)) 𝐗 (Pf
        ξ) (cf ξ) (hEf ξ) z)
  hwb : ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, IsWordNode g →
    ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {ps' : List ℕ},
    CExpr.expandVars 𝐗 (eraseDecorated (Pf ξ)) g = some (E, ps') →
      ∀ p ∈ (wpf ξ) g, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2
  hwn : ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, IsWordNode g → ((wpf ξ) g).Nodup
  htvY : ∀ ξ, ∀ Y, (RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟 𝐜).LiftNatural
      (routeTD_laws X (routeTyping X))
      (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜
        (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X)))
      (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗
        (eraseDecorated (Pf ξ))) (cf ξ) Y) →
    TurnValuesAtK (TurnRefOK (refOff ξ)
        (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ) (Pf
        ξ) (wpf
          ξ)))
      (fun j => ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).liftKinds 1 (e₀f ξ)).getD j .unit) (wordCoords (eraseDecorated
        (Pf ξ)) 𝐗
        (wpf ξ) (cf ξ)) (psf ξ)
      (turnStartVar (mkf ξ).1 (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (Pf ξ))
        hreaders₀ (cf
        ξ) (Tmf ξ) (Pf ξ) (wpf ξ)))
      (turnValue (Equiv.Perm (ClassVariant D DL DR C)) 𝔱𝔰 (Wof ξ) (Pf ξ)
        (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ) (Pf
        ξ) (wpf
          ξ))
        (liftLeaf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (textLabelCode (routeTDatum X))
          (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (cf ξ) Y))
      (turnLit (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf
        ξ) (Pf
        ξ) (wpf ξ))) Y
      (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗.letterOf tl (Pf ξ))
          (rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X
          (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 loT un hcountU (routeSlotTwistR X) (Pf
          ξ) (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y))
        (rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X
        (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 hreaders₀ (routeSlotTwistR X) (Pf ξ) (cf
        ξ) (Tmf ξ) (Wof ξ) (wpf ξ) Y) (cf ξ)
          0)
  hrailY : ∀ ξ, ∀ m (_hm : m < (wordCoords (eraseDecorated (Pf ξ)) 𝐗 (wpf ξ) (cf ξ)).length),
    turnLit (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ)
      (Pf ξ)
      (wpf ξ)) m = none →
    ¬ TurnRefOK (refOff ξ) (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (Pf ξ)) hreaders₀
      (cf ξ)
      (Tmf ξ) (Pf ξ) (wpf ξ)) m →
    ∃ (w : FreeGroup ℕ) (s₀ : Σ t, Fin ((𝐂.datum 𝐟 𝐜).slots t)), ∀ Y, (RouteDom (routeReaders X) (textLabelCode
      (routeTDatum X))
      (fun k ρ => (𝐂.datum 𝐟 𝐜).LiftNatural (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ
        ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist
        X (routeTyping X)) ρ k)
      (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (cf ξ) Y) →
      ∀ (t : Fin (textLabelCount (routeTDatum X))) (x : Fin (𝐂.datum 𝐟 𝐜).letters) (i : Fin ((𝐂.datum 𝐟 𝐜).readerCount
        x)),
        (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗.letterOf tl (Pf ξ))
            (rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted
            X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 loT un hcountU (routeSlotTwistR X)
            (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y))
          (rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X
          (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 hreaders₀ (routeSlotTwistR X) (Pf ξ)
          (cf ξ) (Tmf ξ) (Wof ξ) (wpf ξ) Y) (cf
            ξ) 0)[m]? = some t →
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).kindAt 1 (e₀f ξ) (wordCoords (eraseDecorated (Pf ξ)) 𝐗 (wpf ξ) (cf
        ξ))[m] =
          .reader x →
        t.val = i.val →
          (⟨(𝐂.datum 𝐟 𝐜).letterSort x, i⟩ : Σ s, Fin ((𝐂.datum 𝐟 𝐜).slots s)) =
            FreeGroup.lift (fun j => twSlotList 𝔱𝔰 (liftLeaf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (textLabelCode
            (routeTDatum X))
              (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (cf ξ) Y j).1
                (liftLeaf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (textLabelCode (routeTDatum X))
                  (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (cf ξ) Y j).2) w s₀
  hfitY : ∀ ξ, ∀ Y, (RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟
      𝐜).LiftNatural (routeTD_laws X (routeTyping X))
      (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜
        (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X)))
      (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗
        (eraseDecorated (Pf ξ))) (cf ξ) Y) →
    OracleFits (wpf ξ) (decoAlg (typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗.letterOf tl (Pf ξ))
        (rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X
        (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 loT un hcountU (routeSlotTwistR X) (Pf ξ)
        (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y))
      (rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X
        (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 hreaders₀ (routeSlotTwistR X) (Pf ξ) (cf
        ξ) (Tmf ξ) (Wof ξ) (wpf ξ) Y)
      (fun g σ => (Qw ξ) g (DecoSel.den (typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗.letterOf tl (Pf ξ))
        (rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X
        (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 loT un hcountU (routeSlotTwistR X) (Pf ξ)
        (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y)
          σ)) (cf ξ) 0
  hcover₀ : ∀ ξ, ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity (e₀f ξ) →
    (j ∈ (psf ξ) ∨ j ∈ wordCoords (eraseDecorated (Pf ξ)) 𝐗 (wpf ξ) (cf ξ)) ∨
      (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).FreeCoord (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X
        (routeTyping X)) 1 (e₀f ξ) j
  hcover : ∀ ξ, ∀ (g : CExpr (𝐂₀.datum 𝐟 𝐜).signature) (ρ : Equiv.Perm (ClassVariant D DL DR C))
      {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {qs : List ℕ},
      CExpr.expandVars 𝐗 (eraseDecorated (Pf ξ)) g = some (E, qs) →
    ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2 →
      (j ∈ qs ∨ j ∈ wordCoords (eraseDecorated (Pf ξ)) 𝐗 (wpf ξ) g) ∨
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).FreeCoord (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist
        X (routeTyping X)) ρ E.2.2 j
  hcoup : ∀ ξ, ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (k : Fin (𝐂₀.datum 𝐟 𝐜).signature.coupons)
    (ℓ : (Fin (∑ j, LiftedLetters.textWidth (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X))
      (le_refl _) (e₀f ξ)
      (CExpr.selectOf 𝐗 (eraseDecorated (Pf ξ)) (hEf ξ)) j) → Fin (routeTDatum X).slotWidth) →
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (𝐂.datum 𝐟 𝐜).Perms (routeReaders X)
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := (𝐂₀.datum 𝐟 𝐜).signature) k)),
    CExpr.CouponOccurs 𝐗 (eraseDecorated (Pf ξ)) (cf ξ) k →
    PosNodes (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
      couponOutL 𝔱𝔰
      (fun z => liftLeaf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (textLabelCode (routeTDatum X))
        (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (cf ξ)
        (rwY 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (le_refl _) (textLabelCode (routeTDatum X)) 𝐗 (Pf
        ξ) (cf ξ) (hEf ξ) z))
      (LiftedLetters.textStart (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X)) (le_refl _) (e₀f
        ξ) (CExpr.selectOf 𝐗 (eraseDecorated (Pf ξ))
        (hEf ξ))
        Finset.univ 𝔱𝔰 (occTwist (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))
          (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (hEf ξ) M)
        (rwPi 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders
        X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M 𝐗 (routeSlotTwistR X) (Pf ξ) (cf ξ) (hEf
        ξ))
        (rwPi_spec 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
        (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M 𝐗 (routeSlotTwistR X) (Pf
        ξ) (cf ξ) (hEf ξ))
        (fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
        (occPermitted (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))
          (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (hEf ξ) M (routeMat 𝐂₀ 𝐟 𝐜)
          (routeTwist X (routeTyping X))
            (routeReaders X)
          (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)))
        (fun _ => Finset.mem_univ _) [] (dflt ξ))
      (rwD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
        (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) M 𝐗 (routeSlotTwistR X) (Pf ξ)
        (cf ξ) (hEf ξ)) ρ
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) ℓ
  harity : ∀ x, textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X)) (routeCodeLegs X) 𝐗
        (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 (st x) =
      ∑ j, LiftedLetters.textWidth (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X)) (le_refl _)
        (𝕎 x).e₀ (CExpr.selectOf 𝐗 (𝕎 x).ws (𝕎 x).hE) j
  WL : WordLines M
  hsize : ∀ b, 0 < M.size b
  r₀ : ℕ
  nzr : NeZero r₀
  hqr : (routeTDatum X).slotWidth ≤ r₀
  dfl : Fin r₀
  E : Type
  A' : Type
  eE : BitEncoding E
  eA : BitEncoding A'
  FI : RouteFoldInputs 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) hrd hrL M 𝔱𝔰 𝐗
        (SelAlg.explicit (routeTDatum X))
      Finset.univ [] op hop couponOutL carries island (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 st 𝕎 harity WL
        hsize 𝔥𝔄
      𝔥𝔗 𝔪 𝔥𝔄₁ 𝔣₀ 𝔣₁ (routeWordTotalLines X M hML hcol hrow) (InputBits D) hqr dfl eE eA
  laws₀ : ((𝐂₀).datum 𝐟 𝐜).Laws
  hcount : ∀ x, 0 < (routeTDatum X).readerCount x
  couponLetters : ∀ ρ k g (tu : TSel (routeReaders X)), tu.letters = ((𝐂₀).datum 𝐟 𝐜).signature.input k →
      (couponOutL ρ k g tu).letters = ((𝐂₀).datum 𝐟 𝐜).signature.output k
  couponOutLM : Equiv.Perm (ClassVariant D DL DR C) → Fin (routeSignatureM 𝐂₀ 𝐟 𝐜).coupons →
      (routeTDatum X).Perms → TSel (routeReaders X) → TSel (routeReaders X)
  hco : ∀ ρ k g tu, couponOutLM ρ (((𝐂₀).datum 𝐟 𝐜).embedIdx k) g tu = couponOutL ρ k g tu
  φK : (routeLetters X).K.K →+* (routeLetters X).K.K
  hφ : ∀ x, (routeLetters X).K.complexEmbedding (φK x) = (routeLetters X).K.complexEmbedding x
  hfam : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m →
        PreservesRelation op (fun a => F a ≠ 0)
  hexp : ∀ x, CExpr.expandVars 𝐗 (EvenDatumCore.routeWordsC (routeCutsOf X) (st x)) (𝐞 (st x)) =
      CExpr.expandVars 𝐗 (𝕎 x).ws (𝕎 x).c
  hliveA : ∀ ξ Y, RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟 𝐜).LiftNatural
      (routeTD_laws X (routeTyping X))
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜
        (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X)))
        (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗
        (eraseDecorated (Pf ξ))) (cf ξ) Y → ∀ ℓ,
      (𝐂.datum 𝐟 𝐜).LiftConsistentNode (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ
          ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜)
          (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) 1 (e₀f ξ) ℓ →
        Agrees (textLabelCode (routeTDatum X)) hrL (e₀f ξ) ℓ (psf ξ) Y →
        twRecord (𝐂.datum 𝐟 𝐜) (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeMat 𝐂₀ 𝐟
        𝐜) (routeTwist X (routeTyping X)) (routeReaders X)
            ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).liftedReader (routeReaders X) (routeTD_readerCount_lifted X
            (routeTyping X) _ _ (routePerm X))) (e₀f ξ) ℓ ≠ 0 →
          Agrees (textLabelCode (routeTDatum X)) hrL (e₀f ξ) ℓ (wordCoords (eraseDecorated (Pf ξ)) 𝐗 (wpf ξ) (cf ξ))
            (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗.letterOf tl (Pf ξ))
                (rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
                (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 loT
                un hcountU (routeSlotTwistR X) (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y))
              (rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
              (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗
              hreaders₀ (routeSlotTwistR X) (Pf ξ) (cf ξ) (Tmf ξ) (Wof ξ) (wpf ξ) Y) (cf ξ) 0)

set_option genInjectivity true
set_option genSizeOfSpec true

/-- **The support witness of the record of the text at the route from its parts** (Lemma 14.36). -/
theorem RouteWitnessAt.of_parts (st : Input D → MacroState) (P : RouteWitnessParts X st) : RouteWitnessAt X st :=
  haveI := P.nzr
  RouteWitnessAt.of_routeFam X st (hq₀ := P.hq₀) (hrd := P.hrd) (hrL := P.hrL) (M := P.M) (hML := P.hML) (hcol :=
    P.hcol) (hrow := P.hrow) (op := P.op) (hop := P.hop) (couponOutL := P.couponOutL) (carries := P.carries) (island
      := P.island) (tl := P.tl) (loT := P.loT) (un := P.un) (hun := P.hun) (hunlo := P.hunlo) (hcountU := P.hcountU)
        (hreaders₀ := P.hreaders₀) (Pf := P.Pf) (cf := P.cf) (mkf := P.mkf) (Tmf := P.Tmf) (Wsf := P.Wsf) (Wof :=
        P.Wof) (wpf := P.wpf) (D₀f := P.D₀f) (e₀f := P.e₀f) (psf := P.psf) (hEf := P.hEf) (hlo := P.hlo) (hdual :=
        P.hdual) (hmate := P.hmate) (Hout := P.Hout) (Qw := P.Qw) (B := P.B) (dflt := P.dflt) (refOff := P.refOff)
        (hclosed := P.hclosed) (hD := P.hD) (hRD := P.hRD) (hwb := P.hwb) (hwn := P.hwn) (htvY := P.htvY) (hrailY :=
        P.hrailY) (hfitY := P.hfitY) (hcover₀ := P.hcover₀) (hcover := P.hcover) (hcoup := P.hcoup) (harity :=
        P.harity) (WL := P.WL) (hsize := P.hsize) (r₀ := P.r₀) (hqr := P.hqr) (dfl := P.dfl) (E := P.E) (A' := P.A')
        (eE := P.eE) (eA := P.eA) (FI := P.FI) (laws₀ := P.laws₀) (hcount := P.hcount) (couponLetters :=
        P.couponLetters) (couponOutLM := P.couponOutLM) (hco := P.hco) (φK := P.φK) (hφ := P.hφ) (hfam := P.hfam)
        (hexp := P.hexp) (hliveA := P.hliveA)

end Route

end SymPlGH.Record.Direct
