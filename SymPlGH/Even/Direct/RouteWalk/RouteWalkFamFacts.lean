module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkFamily
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkFacts
public import SymPlGH.Even.Direct.Route.RouteLiftCover
public import SymPlGH.Even.Direct.Route.RouteVisitPositions
public import SymPlGH.Even.Direct.Route.RouteTypedImage
public import SymPlGH.Even.Direct.Route.RouteLines
public import SymPlGH.Even.Direct.Route.RouteSortsRead
public import SymPlGH.Even.Direct.Route.RouteWordTabs
public import SymPlGH.Even.Direct.Route.RouteFullRowBank
public import SymPlGH.Even.Direct.Route.RouteOpenInputs
public import SymPlGH.Even.Direct.Route.RouteIslandAdapter
public import SymPlGH.Even.Direct.Route.RouteCouponKinds
public import SymPlGH.Evaluation.Odd.Record.Row.RowPositions

/-!
# The inputs of the walks of the route at its contexts

See Lemmas 13.19, 13.25, 13.27, 14.34, 14.36 and 14.37, at the typed datum of the route and the expansion of the route,
along any family of contexts with closed expansions (`routeWalkFam`):

* `routeFamDflt`: a default slot of every reader variable (the first slot of its letter);
* `routeFam_hclosed`, `routeFam_hD`: the layout of every text is closed under a slot operation of the frame of all
  sorts preserving the family of the labelled frame, which preserves the domain of the text (`rwHclosed`, `rwHD`);
* `routeFam_hRD`: the codes of every point of the domain of a text lie in the domain of its entry (`rw_hrd`);
* `routeFam_hwb`, `routeFam_hwn`: the word coordinates of the route (`EvenDatumCore.routeWp`) are distinct labels of the
  expansions of the word nodes (`turnCoords_lt`, `turnCoords_nodup`);
* `routeFam_hcover₀`, `routeFam_hcover`: every coordinate of an expansion is a variable, a word coordinate or fixed by
  consistency (`routeExpansion_cover`);
* `routeFam_hcoup`: the coupons of the lifts output by kind carry positions (`posNodes_coupon_kindOut`).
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
  (hrL : ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X))
  (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
  {op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
    Fin (routeTDatum X).slotWidth}
  {hop : TwistOperation ((routeTDatum X).sortFrame (le_refl _) Finset.univ) op}
  {couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons →
    (routeTDatum X).Perms → TSel (routeReaders X) → TSel (routeReaders X)}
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
  (dflt : ∀ ξ, (r : Fin (Fintype.card ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).RdVar (e₀f ξ) (CExpr.selectOf 𝐗
    (eraseDecorated
    (Pf ξ)) (hEf ξ))))) →
    Fin ((𝐂.datum 𝐟 𝐜).slots ((𝐂.datum 𝐟 𝐜).sortFrameSort Finset.univ
      ((𝐂.datum 𝐟 𝐜).sortFrameCode Finset.univ ((𝐂.datum 𝐟 𝐜).letterSort
        ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).rdLetter (e₀f ξ) (CExpr.selectOf 𝐗 (eraseDecorated (Pf ξ)) (hEf ξ)) r))
        (Finset.mem_univ _)))))

/-- **A default slot of every reader variable of a text of the route**: the first slot of its letter. -/
def routeFamDflt (hpos : ∀ x, 0 < (routeTDatum X).readerCount x) : ∀ ξ, (r : Fin (Fintype.card ((routeLiftedU 𝐂 𝐟 𝐜
  (routePerm X) 𝐂₀).RdVar (e₀f ξ) (CExpr.selectOf 𝐗 (eraseDecorated
    (Pf ξ)) (hEf ξ))))) →
    Fin ((𝐂.datum 𝐟 𝐜).slots ((𝐂.datum 𝐟 𝐜).sortFrameSort Finset.univ
      ((𝐂.datum 𝐟 𝐜).sortFrameCode Finset.univ ((𝐂.datum 𝐟 𝐜).letterSort
        ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).rdLetter (e₀f ξ) (CExpr.selectOf 𝐗 (eraseDecorated (Pf ξ)) (hEf ξ)) r))
        (Finset.mem_univ _)))) :=
  fun _ r => ⟨0, by rw [RecordDatum.sortFrameSort_code]; exact hpos _⟩

include hrd in
/-- **The layout of every text of the route is closed under the slot operation** (Lemmas 13.27 and 14.36;
`rwHclosed`): at a Mal'tsev operation preserving the supports of the family of the labelled frame. -/
theorem routeFam_hclosed (laws₀ : ((𝐂₀).datum 𝐟 𝐜).Laws)
    (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X (routeTyping X))))
    (hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c) (hmal : IsMalTsev op)
    (hfam : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m →
        PreservesRelation op (fun a => F a ≠ 0)) :
    ∀ ξ, hop.Closed ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).textLayout (routeTD_laws X (routeTyping X)) (le_refl _)
      (e₀f ξ) (CExpr.selectOf 𝐗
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
    (fun _ => Finset.mem_univ _) []) :=
  fun ξ => rwHclosed 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
    (routeReaders X)
    (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode (routeTDatum X)) hrd
      M 𝐗 (routeSlotTwistR X) (Pf ξ) (cf ξ) (hEf ξ)
    laws₀ 𝔥𝔄 𝔥𝔗 𝔪 𝔥𝔄₁ 𝔣₀ 𝔣₁ (RingHom.id _) (fun _ => rfl)
    (routeTypedCouponsOf X (routeTyping X)) (routeLifted_dim_pos X) hmal hfam
    (fun a => (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters)
    (fun l a ha _ c => routeTD_total_old M hML hcol (routePerm X) l a ha _ c)
    (routeTD_sorts_read X (routeTyping X) 𝐟 𝐜 (routePerm X))

include hrd in
/-- **The domain of every text of the route is preserved by the slot operation** (Lemmas 13.27 and 14.36;
`rwHD`). -/
theorem routeFam_hD (laws₀ : ((𝐂₀).datum 𝐟 𝐜).Laws)
    (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X (routeTyping X))))
    (hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c) (hmal : IsMalTsev op)
    (hfam : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m →
        PreservesRelation op (fun a => F a ≠ 0)) :
    ∀ ξ, PreservesRelation op (rwD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
      X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) M 𝐗
      (routeSlotTwistR X) (Pf ξ) (cf ξ) (hEf ξ)) :=
  fun ξ => rwHD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
    (routeReaders X)
    (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode (routeTDatum X)) hrd
      M 𝐗 (routeSlotTwistR X) (Pf ξ) (cf ξ) (hEf ξ)
    laws₀ 𝔥𝔄 𝔥𝔗 𝔪 𝔥𝔄₁ 𝔣₀ 𝔣₁ (RingHom.id _) (fun _ => rfl)
    (routeTypedCouponsOf X (routeTyping X)) (routeLifted_dim_pos X) hmal hfam
    (fun a => (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters)
    (fun l a ha _ c => routeTD_total_old M hML hcol (routePerm X) l a ha _ c)
    (routeTD_sorts_read X (routeTyping X) 𝐟 𝐜 (routePerm X))

include hrd in
/-- **The codes of every point of the domain of a text of the route lie in the domain of its entry** (`rw_hrd`). -/
theorem routeFam_hRD : ∀ ξ, ∀ z, rwD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X
  (routeTyping X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) M
  𝐗 (routeSlotTwistR X) (Pf ξ) (cf ξ) (hEf ξ) z →
    RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟 𝐜).LiftNatural (routeTD_laws X
      (routeTyping X))
      (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜
        (routePerm X) 𝐂₀).passage (routeTD_laws X (routeTyping X)))
      (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗
        (eraseDecorated (Pf ξ))) (cf ξ)
      (rwY 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (le_refl _) (textLabelCode (routeTDatum X)) 𝐗 (Pf
        ξ) (cf ξ) (hEf ξ) z) :=
  fun ξ z hz => rw_hrd 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
    (routeReaders X)
    (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode (routeTDatum X)) hrd
      M 𝐗 (routeSlotTwistR X)
    (Pf ξ) (cf ξ) (hEf ξ) 𝔥𝔄 𝔥𝔗 z hz

/-- **The word coordinates of the route are labels of the expansions of the word nodes** (`turnCoords_lt`). -/
theorem routeFam_hwb (hwp : ∀ ξ, wpf ξ = (𝐂₀).routeWp 𝐟 𝐜 (routeRail X) (routeTableSide X).table (eraseDecorated (Pf
  ξ))) :
    ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, IsWordNode g →
    ∀ {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {ps' : List ℕ},
    CExpr.expandVars 𝐗 (eraseDecorated (Pf ξ)) g = some (E, ps') →
      ∀ p ∈ (wpf ξ) g, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2 := by
  intro ξ g hg E ps' hE
  rw [hwp ξ]
  exact turnCoords_lt (fun _ => rfl) g hg hE

/-- **The word coordinates of the route at a node are distinct** (`turnCoords_nodup`). -/
theorem routeFam_hwn (hwp : ∀ ξ, wpf ξ = (𝐂₀).routeWp 𝐟 𝐜 (routeRail X) (routeTableSide X).table (eraseDecorated (Pf
  ξ))) :
    ∀ ξ, ∀ g : CExpr (𝐂₀.datum 𝐟 𝐜).signature, IsWordNode g → ((wpf ξ) g).Nodup := by
  intro ξ g _
  rw [hwp ξ]
  exact turnCoords_nodup _ _ _ g

include hEf in
/-- **Every coordinate of the closed expansion of a text of the route is covered** (Lemmas 13.27 and 14.34;
`routeExpansion_cover` at the root lift): a variable, a word coordinate of the route or fixed by consistency. -/
theorem routeFam_hcover₀ (hwp : ∀ ξ, wpf ξ = (𝐂₀).routeWp 𝐟 𝐜 (routeRail X) (routeTableSide X).table (eraseDecorated
  (Pf ξ)))
    (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X (routeTyping X)))) :
    ∀ ξ, ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity (e₀f ξ) →
    (j ∈ (psf ξ) ∨ j ∈ wordCoords (eraseDecorated (Pf ξ)) 𝐗 (wpf ξ) (cf ξ)) ∨
      (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).FreeCoord (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist
        X (routeTyping X)) 1 (e₀f ξ) j := by
  intro ξ j hj
  rw [hwp ξ]
  exact routeExpansion_cover 𝐂₀ 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X))
    (routeRail X) (routeTableSide X).table 𝔣₀ 𝔣₁ 𝔪 𝔥𝔄₁ (routeIslandC X 𝔥𝔄₁ M (fun l a ha => routeTD_lineTest_old M
      hML (routePerm X) l a ha) ∅ []
      (fun _ hp => hp.elim)).forced (eraseDecorated (Pf ξ)) (cf ξ) 1 (hEf ξ) j hj

/-- **Every coordinate of an expansion of a node of a text of the route is covered at every lift**
(Lemmas 13.27 and 14.34;
`routeExpansion_cover`). -/
theorem routeFam_hcover (hwp : ∀ ξ, wpf ξ = (𝐂₀).routeWp 𝐟 𝐜 (routeRail X) (routeTableSide X).table (eraseDecorated
  (Pf ξ)))
    (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X (routeTyping X)))) :
    ∀ ξ, ∀ (g : CExpr (𝐂₀.datum 𝐟 𝐜).signature) (ρ : Equiv.Perm (ClassVariant D DL DR C))
      {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {qs : List ℕ},
      CExpr.expandVars 𝐗 (eraseDecorated (Pf ξ)) g = some (E, qs) →
    ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2 →
      (j ∈ qs ∨ j ∈ wordCoords (eraseDecorated (Pf ξ)) 𝐗 (wpf ξ) g) ∨
        (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).FreeCoord (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜)
          (routeTwist X (routeTyping X)) ρ E.2.2 j := by
  intro ξ g ρ E qs hE j hj
  rw [hwp ξ]
  exact routeExpansion_cover 𝐂₀ 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) (routeTwist X (routeTyping X))
    (routeRail X) (routeTableSide X).table 𝔣₀ 𝔣₁ 𝔪 𝔥𝔄₁ (routeIslandC X 𝔥𝔄₁ M (fun l a ha => routeTD_lineTest_old M
      hML (routePerm X) l a ha) ∅ []
      (fun _ hp => hp.elim)).forced (eraseDecorated (Pf ξ)) g ρ hE j hj

include hunlo in
/-- **The coupons of the lifts of the texts of the route output by kind carry positions** (Lemmas 14.24 and 14.37;
`posNodes_coupon_kindOut`): at the outputs of the coupons at the lifts read from the typed coupons output by kind
(`couponOutLOf`, `kindCouponOut`), at every coupon whose transports move bank currents, whose typed coupons keep the
sorts of the letters they move (`routeTD_kindSorts`). -/
theorem routeFam_hcoup (hpos : ∀ x, 0 < (routeTDatum X).readerCount x)
    (hco : couponOutL = couponOutLOf (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) un hun
      (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) 𝔪 𝔣₀ 𝔣₁ (RingHom.id _) (fun _ => rfl))
      (kindCouponOut (routeTDatum X) hpos))
    (hocc : ∀ ξ k, CExpr.CouponOccurs 𝐗 (eraseDecorated (Pf ξ)) (cf ξ) k → RouteTransCurrent X (routeTyping X) 𝐟 𝐜 k) :
    ∀ ξ, ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (k : Fin (𝐂₀.datum 𝐟 𝐜).signature.coupons)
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
        (rwY 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (le_refl _) (textLabelCode (routeTDatum X)) 𝐗
          (Pf ξ) (cf ξ) (hEf ξ) z))
      (LiftedLetters.textStart (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X)) (le_refl _)
        (e₀f ξ) (CExpr.selectOf 𝐗 (eraseDecorated (Pf ξ))
        (hEf ξ))
        Finset.univ 𝔱𝔰 (occTwist (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))
          (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (hEf ξ) M)
        (rwPi 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders
          X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M 𝐗 (routeSlotTwistR X) (Pf ξ) (cf ξ)
          (hEf ξ))
        (rwPi_spec 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
          (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M 𝐗 (routeSlotTwistR X)
          (Pf ξ) (cf ξ) (hEf ξ))
        (fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
        (occPermitted (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))
          (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) 𝐗 (eraseDecorated (Pf ξ))) (hEf ξ) M (routeMat 𝐂₀ 𝐟
            𝐜) (routeTwist X (routeTyping X))
            (routeReaders X)
          (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)))
        (fun _ => Finset.mem_univ _) [] (dflt ξ))
      (rwD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
        (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) M 𝐗 (routeSlotTwistR X) (Pf ξ)
        (cf ξ) (hEf ξ)) ρ
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) ℓ := by
  subst hco
  intro ξ ρ k ℓ hk
  exact posNodes_coupon_kindOut (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
    (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) un hun hunlo _ hpos 𝔱𝔰 _ _ _ ρ k
    (routeTD_kindSorts X (routeTyping X) 𝐟 𝐜 _ k (hocc ξ k hk) ρ) ℓ

end Route

end SymPlGH.Record.Direct
