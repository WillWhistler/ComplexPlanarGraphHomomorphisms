module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessFam
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkFamFacts

/-!
# The parts of the support witness at the route with the facts of the walks from the family of contexts

See Lemmas 13.27, 14.34, 14.36 and 14.37, read in the labelled frame of Lemmas 13.19, 13.25, 13.27 and 14.36.

The default slots, the closure of the layouts and the preservation of the domains under the operation, the codes of
the points of the domains, the word coordinates and the covers of the expansions, and the positions of the coupons
output by kind of the walks of the route at the inputs are those of the family of contexts (`routeFamDflt`,
`routeFam_hclosed`, `routeFam_hD`, `routeFam_hRD`, `routeFam_hwb`, `routeFam_hwn`, `routeFam_hcover₀`,
`routeFam_hcover`, `routeFam_hcoup`): the parts of the support witness at the route are given by the other parts, at
a Mal'tsev operation, with the word coordinates of the route, the outputs of the coupons by kind and the transports of
the occurring coupons (`RouteWitnessParts.ofFam`).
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
/-- The default slots of the reader variables of the texts: the first slots of their letters. -/
local notation "𝔡𝔣" => routeFamDflt X
    (Pf := Pf) (cf := cf) (hEf := hEf) (hpos := hcount)

set_option hygiene false in
/-- The layouts of the texts are closed under the operation. -/
local notation "𝔥𝔠𝔩" => routeFam_hclosed X (hrd := hrd) (M := M) (hop := hop)
    (Pf := Pf) (cf := cf) (hEf := hEf) (laws₀ := laws₀) (hML := hML) (hcol := hcol)
    (hmal := hmal) (hfam := hfam)

set_option hygiene false in
/-- The domains of the texts are preserved by the operation. -/
local notation "𝔥𝔡" => routeFam_hD X (hrd := hrd) (M := M)
    (Pf := Pf) (cf := cf) (hEf := hEf) (laws₀ := laws₀) (hML := hML) (hcol := hcol)
    (hmal := hmal) (hfam := hfam)

set_option hygiene false in
/-- The codes of the points of the domains of the texts lie in the domains of the entries. -/
local notation "𝔥𝔯𝔡" => routeFam_hRD X (hrd := hrd) (M := M)
    (Pf := Pf) (cf := cf) (hEf := hEf)

set_option hygiene false in
/-- The word coordinates of the route are labels of the expansions of the word nodes. -/
local notation "𝔥𝔴𝔟" => routeFam_hwb X (Pf := Pf) (wpf := wpf) (hwp := hwp)

set_option hygiene false in
/-- The word coordinates of the route at a node are distinct. -/
local notation "𝔥𝔴𝔫" => routeFam_hwn X (Pf := Pf) (wpf := wpf) (hwp := hwp)

set_option hygiene false in
/-- Every coordinate of the closed expansion of a text is covered. -/
local notation "𝔥𝔠₀" => routeFam_hcover₀ X (M := M)
    (Pf := Pf) (cf := cf) (hEf := hEf) (wpf := wpf) (hwp := hwp) (hML := hML)

set_option hygiene false in
/-- Every coordinate of an expansion of a node of a text is covered at every lift. -/
local notation "𝔥𝔠𝔳" => routeFam_hcover X (M := M) (Pf := Pf) (wpf := wpf) (hwp := hwp) (hML := hML)

set_option hygiene false in
/-- The coupons of the lifts of the texts output by kind carry positions. -/
local notation "𝔥𝔠𝔭" => routeFam_hcoup X (M := M) (un := un) (hun := hun) (hunlo := hunlo)
    (Pf := Pf) (cf := cf) (hEf := hEf)
    (dflt := 𝔡𝔣) (hpos := hcount) (hco := hcoK) (hocc := hocc)

set_option hygiene false in
/-- The walks of the route at the inputs. -/
local notation "𝕎" => routeWalkFam 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (routeTDatum X)) hrd hrL M 𝐗 op hop couponOutL carries island tl loT un hun hunlo (routeActsOnSortsR X) hcountU
      hreaders₀ (routeSlotTwistR X) Pf cf mkf Tmf Wsf Wof wpf D₀f hEf hlo hdual hmate Hout Qw B 𝔡𝔣 refOff 𝔥𝔠𝔩 𝔥𝔡
        𝔥𝔯𝔡 𝔥𝔴𝔟 𝔥𝔴𝔫 (routeReaders_pos X M) htvY hrailY hfitY 𝔥𝔠₀ 𝔥𝔠𝔳 𝔥𝔠𝔭

/-- **The parts of the support witness at the route from the other parts and the family of contexts**
(Lemma 14.36): the default slots, the closure and the preservation of the domains, the codes of the
points of the domains, the word coordinates, the covers and the positions of the coupons of the walks at the inputs
from the family of contexts (`routeFamDflt`, `routeFam_hclosed`, `routeFam_hD`, `routeFam_hRD`, `routeFam_hwb`,
`routeFam_hwn`, `routeFam_hcover₀`, `routeFam_hcover`, `routeFam_hcoup`). -/
def RouteWitnessParts.ofFam (st : Input D → MacroState)
    (hq₀ : 0 < (routeTDatum X).slotWidth)
    (hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
    (hrL : ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X))
    (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X (routeTyping X))))
    (hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c)
    (hrow : ∀ x, M.isLine x → ∀ i b, ∃ c, 0 < M.mult x i b c)
    (op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
      Fin (routeTDatum X).slotWidth)
    (hop : TwistOperation ((routeTDatum X).sortFrame (le_refl _) Finset.univ) op)
    (couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons →
      (routeTDatum X).Perms → TSel (routeReaders X) → TSel (routeReaders X))
    (carries : Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons → Bool)
    (island : CExpr ((𝐂₀).datum 𝐟 𝐜).signature → Bool)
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
    (Wsf : (Input D) → List GroupWordNode)
    (Wof : (Input D) → List GroupWordNode)
    (wpf : (Input D) → CExpr (𝐂₀.datum 𝐟 𝐜).signature → List ℕ)
    (D₀f : (Input D) → List (Fin (textLabelCount (routeTDatum X))) → DecoReading (𝐂₀.datum 𝐟 𝐜))
    (e₀f : (Input D) → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] [])
    (psf : (Input D) → List ℕ)
    (hEf : ∀ ξ, CExpr.expandVars 𝐗 (eraseDecorated (Pf ξ)) (cf ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ))
    (hlo : ∀ x l, loT (tl x l) = (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).lo l (𝐗.letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ (𝐗.letterOf x) * l) = dualLetter (tl x
      l))
    (hmate : ∀ x, (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ (𝐗.letterOf (dualLetter x)) =
    ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ (𝐗.letterOf x))⁻¹)
    (laws₀ : ((𝐂₀).datum 𝐟 𝐜).Laws)
    (hcount : ∀ x, 0 < (routeTDatum X).readerCount x)
    (hfam : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (hmal : IsMalTsev op)
    (hwp : ∀ ξ, wpf ξ = (𝐂₀).routeWp 𝐟 𝐜 (routeRail X) (routeTableSide X).table (eraseDecorated (Pf ξ)))
    (hcoK : couponOutL = couponOutLOf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) un hun
      (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) 𝔪 𝔣₀ 𝔣₁ (RingHom.id _) (fun _ => rfl))
      (kindCouponOut (routeTDatum X) hcount))
    (hocc : ∀ ξ k, CExpr.CouponOccurs 𝐗 (eraseDecorated (Pf ξ)) (cf ξ) k → RouteTransCurrent X (routeTyping X) 𝐟 𝐜 k)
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
    (refOff : (Input D) → ℕ × DecoLetter → Bool)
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
    (harity : ∀ x, textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X)) (routeCodeLegs X) 𝐗
        (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 (st x) =
      ∑ j, LiftedLetters.textWidth (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X)) (le_refl _)
        (𝕎 x).e₀ (CExpr.selectOf 𝐗 (𝕎 x).ws (𝕎 x).hE) j)
    (WL : WordLines M)
    (hsize : ∀ b, 0 < M.size b)
    (r₀ : ℕ)
    (nzr : NeZero r₀)
    (hqr : (routeTDatum X).slotWidth ≤ r₀)
    (dfl : Fin r₀)
    (E : Type)
    (A' : Type)
    (eE : BitEncoding E)
    (eA : BitEncoding A')
    (FI : RouteFoldInputs 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) hrd hrL M 𝔱𝔰 𝐗
        (SelAlg.explicit (routeTDatum X))
      Finset.univ [] op hop couponOutL carries island (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 st 𝕎 harity WL
        hsize 𝔥𝔄
      𝔥𝔗 𝔪 𝔥𝔄₁ 𝔣₀ 𝔣₁ (routeWordTotalLines X M hML hcol hrow) (InputBits D) hqr dfl eE eA)
    (couponLetters : ∀ ρ k g (tu : TSel (routeReaders X)), tu.letters = ((𝐂₀).datum 𝐟 𝐜).signature.input k →
      (couponOutL ρ k g tu).letters = ((𝐂₀).datum 𝐟 𝐜).signature.output k)
    (couponOutLM : Equiv.Perm (ClassVariant D DL DR C) → Fin (routeSignatureM 𝐂₀ 𝐟 𝐜).coupons →
      (routeTDatum X).Perms → TSel (routeReaders X) → TSel (routeReaders X))
    (hco : ∀ ρ k g tu, couponOutLM ρ (((𝐂₀).datum 𝐟 𝐜).embedIdx k) g tu = couponOutL ρ k g tu)
    (φK : (routeLetters X).K.K →+* (routeLetters X).K.K)
    (hφ : ∀ x, (routeLetters X).K.complexEmbedding (φK x) = (routeLetters X).K.complexEmbedding x)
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
    RouteWitnessParts X st where
  hq₀ := hq₀
  hrd := hrd
  hrL := hrL
  M := M
  hML := hML
  hcol := hcol
  hrow := hrow
  op := op
  hop := hop
  couponOutL := couponOutL
  carries := carries
  island := island
  tl := tl
  loT := loT
  un := un
  hun := hun
  hunlo := hunlo
  hcountU := hcountU
  hreaders₀ := hreaders₀
  Pf := Pf
  cf := cf
  mkf := mkf
  Tmf := Tmf
  Wsf := Wsf
  Wof := Wof
  wpf := wpf
  D₀f := D₀f
  e₀f := e₀f
  psf := psf
  hEf := hEf
  hlo := hlo
  hdual := hdual
  hmate := hmate
  Hout := Hout
  Qw := Qw
  B := B
  dflt := 𝔡𝔣
  refOff := refOff
  hclosed := 𝔥𝔠𝔩
  hD := 𝔥𝔡
  hRD := 𝔥𝔯𝔡
  hwb := 𝔥𝔴𝔟
  hwn := 𝔥𝔴𝔫
  htvY := htvY
  hrailY := hrailY
  hfitY := hfitY
  hcover₀ := 𝔥𝔠₀
  hcover := 𝔥𝔠𝔳
  hcoup := 𝔥𝔠𝔭
  harity := harity
  WL := WL
  hsize := hsize
  r₀ := r₀
  nzr := nzr
  hqr := hqr
  dfl := dfl
  E := E
  A' := A'
  eE := eE
  eA := eA
  FI := FI
  laws₀ := laws₀
  hcount := hcount
  couponLetters := couponLetters
  couponOutLM := couponOutLM
  hco := hco
  φK := φK
  hφ := hφ
  hfam := hfam
  hexp := hexp
  hliveA := hliveA

end Route

end SymPlGH.Record.Direct
