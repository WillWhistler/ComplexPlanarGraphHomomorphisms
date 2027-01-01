module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkFamily
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkTurns
public import SymPlGH.Even.Direct.Route.RouteLetterSorts
public import SymPlGH.Even.Direct.Route.RouteWordTabs
public import SymPlGH.Even.Direct.Route.RouteFullRowBank
public import SymPlGH.Even.Direct.Route.RouteOpenInputs

/-!
# The turn tuples of the walks of the route at its contexts

See Lemmas 13.27, 14.36 and 14.37, at
the typed datum and the expansion of the route, along any family of contexts with closed expansions (`routeWalkFam`):

* `routeTD_letterSort_dual`: dual typed letters of the route have the same sort;
* `routeFam_htvY`: the turn tuple of the oracle of every walk is at the values of the group words at the kinds of its
  coordinates, at every tuple of the domain of the entry (`rwTurnValues`);
* `routeFam_hrailY`: a reference slot whose label carries no start is at a fixed position (`rwRailSlots`).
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

variable (hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
  (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
  (tl : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter)
  (loT : Letter → Fin (𝐂.datum 𝐟 𝐜).letters)
  (un : Fin (𝐂.datum 𝐟 𝐜).letters → Fin (𝐂₀.datum 𝐟 𝐜).letters)
  (hun : ∀ x, (𝐂.datum 𝐟 𝐜).readerCount x = (routeReaders X) (un x))
  (hunlo : ∀ l a, un ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).lo l a) = a)
  (hcount : ∀ a, (𝐂₀.datum 𝐟 𝐜).readerCount (un a) = (𝐂.datum 𝐟 𝐜).readerCount a)
  (hreaders₀ : ∀ l a, (𝐂.datum 𝐟 𝐜).readerCount ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).lo l a) =
    (𝐂₀.datum 𝐟 𝐜).readerCount a)
  (Pf : (Input D) → DecoProgram)
  (cf : (Input D) → CExpr (𝐂₀.datum 𝐟 𝐜).signature)
  (mkf : (Input D) → StartMarks)
  (Tmf : (Input D) → List (ℕ × DecoSel (𝐂₀.datum 𝐟 𝐜) ℕ))
  (Wsf : (Input D) → List GroupWordNode)
  (Wof : (Input D) → List GroupWordNode)
  (wpf : (Input D) → CExpr (𝐂₀.datum 𝐟 𝐜).signature → List ℕ)
  (D₀f : (Input D) → List (Fin (textLabelCount (routeTDatum X))) → DecoReading (𝐂₀.datum 𝐟 𝐜))
  {e₀f : (Input D) → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []}
  {psf : (Input D) → List ℕ}
  (hEf : ∀ ξ, CExpr.expandVars 𝐗 (eraseDecorated (Pf ξ)) (cf ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ))
  (hlo : ∀ x l, loT (tl x l) = (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).lo l (𝐗.letterOf x))
  (hdual : ∀ x l, tl (dualLetter x) ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ (𝐗.letterOf x) * l) = dualLetter (tl x l))
  (refOff : (Input D) → ℕ × DecoLetter → Bool)

include M hlo hdual hEf in
/-- **The turn tuple of the oracle of every walk of the route is at the values of the group words**
(Lemmas 13.27 and 14.37;
`rwTurnValues` at every context, at the domain of the entry). -/
theorem routeFam_htvY
    (hext : ∀ ξ, ExtendsW (Wsf ξ) (Wof ξ))
    (hdec : ∀ ξ, ∀ g ∈ (Pf ξ).decos, g < (Wsf ξ).length)
    (hbase : ∀ ξ, (Wof ξ)[0]? = some .one)
    (hsd : ∀ y, (𝐂.datum 𝐟 𝐜).letterSort (loT (dualLetter y)) = (𝐂.datum 𝐟 𝐜).letterSort (loT y))
    (htyped : ∀ ξ, TypedRefsL (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗.letterOf
      (routeStart (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ)) (cf ξ) (mkf ξ) (labelDefault 𝐗 (Pf
        ξ)))
      (routeWordTw (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ)) (cf ξ) (Wof ξ)) (Pf ξ) (Tmf ξ)
      (slotLiftsC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ)) (wpf ξ)
        (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) 1 (cf ξ)) (cf ξ))
    (hfit : ∀ ξ, KindsFitC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ)) (wpf ξ) tl loT hreaders₀
      (Tmf ξ) (Pf ξ) 1 (cf ξ) 0)
    (hstart : ∀ ξ, ∀ Y, (RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟
      𝐜).LiftNatural (routeTD_laws X (routeTyping X))
      (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜
        (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X)))
      (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗
        (eraseDecorated (Pf ξ))) (cf ξ) Y) → ∀ m dl,
      (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ) (Pf
        ξ) (wpf ξ))[m]? =
        some (.inl dl) → (refOff ξ) dl = true →
      ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).liftKinds 1 (e₀f ξ)).getD ((psf ξ).getD (turnStartVar (mkf ξ).1
          (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ)
            (Pf ξ) (wpf ξ)) m) 0) .unit =
          .reader ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).lo
            (routeStart (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ)) (cf ξ) (mkf ξ) (labelDefault
              𝐗 (Pf ξ)) dl.2.2.1).1
            (routeStart (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ)) (cf ξ) (mkf ξ) (labelDefault
              𝐗 (Pf ξ)) dl.2.2.1).2) ∧
        (Y[turnStartVar (mkf ξ).1
          (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ)
            (Pf ξ) (wpf ξ)) m]?).map Fin.val =
          some (((D₀f ξ) Y).start dl.2.2.1 (un (loT dl.2.1))).val) :
    ∀ ξ, ∀ Y, (RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟 𝐜).LiftNatural
      (routeTD_laws X (routeTyping X))
      (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜
        (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X)))
      (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗
        (eraseDecorated (Pf ξ))) (cf ξ) Y) →
    TurnValuesAtK (TurnRefOK (refOff ξ)
        (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ)
          (Pf ξ) (wpf
          ξ)))
      (fun j => ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).liftKinds 1 (e₀f ξ)).getD j .unit) (wordCoords (eraseDecorated
        (Pf ξ)) 𝐗
        (wpf ξ) (cf ξ)) (psf ξ)
      (turnStartVar (mkf ξ).1 (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (Pf ξ))
        hreaders₀ (cf
        ξ) (Tmf ξ) (Pf ξ) (wpf ξ)))
      (turnValue (Equiv.Perm (ClassVariant D DL DR C)) 𝔱𝔰 (Wof ξ) (Pf ξ)
        (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ)
          (Pf ξ) (wpf
          ξ))
        (liftLeaf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (textLabelCode (routeTDatum X))
          (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (cf ξ) Y))
      (turnLit (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ)
        (Tmf ξ) (Pf
        ξ) (wpf ξ))) Y
      (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗.letterOf tl (Pf ξ))
          (rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted
            X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 loT un hcount (routeSlotTwistR X)
            (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y))
        (rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X
          (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 hreaders₀ (routeSlotTwistR X) (Pf ξ)
          (cf ξ) (Tmf ξ) (Wof ξ) (wpf ξ) Y) (cf ξ)
          0) :=
  fun ξ => rwTurnValues (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X)
    (C₀ := 𝐂₀) (A := routeTwist X (routeTyping X)) (act := 𝔞) (readers := routeReaders X)
    (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
    (code := textLabelCode (routeTDatum X)) (hrd := hrd) (X := 𝐗) (tl := tl) (loT := loT) (un := un)
    (hcount := hcount) (hreaders₀ := hreaders₀) (hτ := routeSlotTwistR X) (P := Pf ξ) (c := cf ξ) (mk := mkf ξ)
    (Tm := Tmf ξ) (Ws := Wsf ξ) (Wo := Wof ξ) (wp := wpf ξ) (D₀ := D₀f ξ) (hext := hext ξ) (hdec := hdec ξ) (hbase :=
      hbase ξ) (hpos := routeReaders_pos X M) (hlo := hlo) (hdual := hdual) (hsd := hsd) (htyped := htyped ξ) (hE :=
      hEf ξ) (hfit := hfit ξ) (refOff := refOff ξ) (Dom := fun Y => RouteDom (routeReaders X) (textLabelCode
      (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟 𝐜).LiftNatural (routeTD_laws X (routeTyping X))
            (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜
              (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X)))
            (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X)
              𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (cf ξ) Y) (hstart := hstart ξ)

include M hlo hdual hEf in
/-- **A reference slot of the oracle of a walk of the route whose label carries no start is at a fixed position**
(Lemmas 14.36 and 14.37; `rwRailSlots` at every context, at the domain of the entry). -/
theorem routeFam_hrailY
    (hext : ∀ ξ, ExtendsW (Wsf ξ) (Wof ξ))
    (hdec : ∀ ξ, ∀ g ∈ (Pf ξ).decos, g < (Wsf ξ).length)
    (hbase : ∀ ξ, (Wof ξ)[0]? = some .one)
    (hsd : ∀ y, (𝐂.datum 𝐟 𝐜).letterSort (loT (dualLetter y)) = (𝐂.datum 𝐟 𝐜).letterSort (loT y))
    (htyped : ∀ ξ, TypedRefsL (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗.letterOf
      (routeStart (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ)) (cf ξ) (mkf ξ) (labelDefault 𝐗 (Pf
        ξ)))
      (routeWordTw (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ)) (cf ξ) (Wof ξ)) (Pf ξ) (Tmf ξ)
      (slotLiftsC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ)) (wpf ξ)
        (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) 1 (cf ξ)) (cf ξ))
    (hfit : ∀ ξ, KindsFitC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ)) (wpf ξ) tl loT hreaders₀
      (Tmf ξ) (Pf ξ) 1 (cf ξ) 0)
    (hunm : ∀ ξ, ∀ (m : ℕ) (dl : ℕ × DecoLetter),
      (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf ξ) (Pf
        ξ) (wpf ξ))[m]? =
      some (.inl dl) → (refOff ξ) dl = false → (mkf ξ).1.find? (fun s => s.1 == dl.2.2.1) =
        none)
    (hzero : ∀ ξ, ∀ Y lab a, (mkf ξ).1.find? (fun s => s.1 == lab) = none → ((((D₀f ξ)
      Y).start lab a : Fin _) : ℕ) = 0) :
    ∀ ξ, ∀ m (_hm : m < (wordCoords (eraseDecorated (Pf ξ)) 𝐗 (wpf ξ) (cf ξ)).length),
    turnLit (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (Pf ξ)) hreaders₀ (cf ξ) (Tmf
      ξ) (Pf ξ)
      (wpf ξ)) m = none →
    ¬ TurnRefOK (refOff ξ) (routeTurnData (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) tl 𝐗 (eraseDecorated (Pf ξ))
      hreaders₀ (cf ξ)
      (Tmf ξ) (Pf ξ) (wpf ξ)) m →
    ∃ (w : FreeGroup ℕ) (s₀ : Σ t, Fin ((𝐂.datum 𝐟 𝐜).slots t)), ∀ Y, (RouteDom (routeReaders X) (textLabelCode
      (routeTDatum X))
      (fun k ρ => (𝐂.datum 𝐟 𝐜).LiftNatural (routeTD_laws X (routeTyping X)) (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X)
        𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ
        ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜)
          (routeTwist X (routeTyping X)) ρ k)
      (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (cf ξ) Y) →
      ∀ (t : Fin (textLabelCount (routeTDatum X))) (x : Fin (𝐂.datum 𝐟 𝐜).letters) (i : Fin ((𝐂.datum 𝐟
        𝐜).readerCount x)),
        (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗.letterOf tl (Pf ξ))
            (rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
              (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 loT
              un hcount (routeSlotTwistR X) (Pf ξ) (cf ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y))
          (rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted
            X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) 𝐗 hreaders₀ (routeSlotTwistR X) (Pf
            ξ) (cf ξ) (Tmf ξ) (Wof ξ) (wpf ξ) Y) (cf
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
                  (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (cf ξ) Y j).2) w
                    s₀ :=
  fun ξ => rwRailSlots (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X)
    (C₀ := 𝐂₀) (A := routeTwist X (routeTyping X)) (act := 𝔞) (readers := routeReaders X)
    (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
    (code := textLabelCode (routeTDatum X)) (hrd := hrd) (X := 𝐗) (tl := tl) (loT := loT) (un := un)
    (hcount := hcount) (hreaders₀ := hreaders₀) (hτ := routeSlotTwistR X) (P := Pf ξ) (c := cf ξ) (mk := mkf ξ)
    (Tm := Tmf ξ) (Ws := Wsf ξ) (Wo := Wof ξ) (wp := wpf ξ) (D₀ := D₀f ξ) (hext := hext ξ) (hdec := hdec ξ) (hbase :=
      hbase ξ) (hpos := routeReaders_pos X M) (hlo := hlo) (hdual := hdual) (hsd := hsd) (htyped := htyped ξ) (hE :=
      hEf ξ) (hfit := hfit ξ) (refOff := refOff ξ) (Dom := fun Y => RouteDom (routeReaders X) (textLabelCode
      (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟 𝐜).LiftNatural (routeTD_laws X (routeTyping X))
            (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜
              (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X)))
            (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X)
              𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (cf ξ) Y) (hunm := hunm ξ) (hzero := hzero ξ)

end Route

end SymPlGH.Record.Direct
