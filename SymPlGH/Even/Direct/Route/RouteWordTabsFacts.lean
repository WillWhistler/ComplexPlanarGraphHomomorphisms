module

public import SymPlGH.Even.Direct.Route.RouteWordTabs
public import SymPlGH.Evaluation.Odd.Record.Row.RowPreDefs

/-!
# The facts of the fold at the definitions of the word tables at the route

Lemma 14.36, with the quotient lemma of Section 12.

The definitions of the word tables at the route, placed after the fibres of the readings of the three segments, have
the facts of the fold (`routeWordTabs_preFacts`): they denote the relations of the fold (`routeWordTabs_denotesAt_pre`),
their relations are preserved (`routeWordTabs_rel_preserved`), and none of them is a fibre (`tabDefs_fibre`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open SymPlGH.Record.Direct.CompileProg (NB BB nameLetterProgram)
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

set_option hygiene false in
/-- The lifted letters of the route on the letters of its untyped datum. -/
local notation "𝔗" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))

set_option hygiene false in
/-- The lifted letters of the route on the letters of its names. -/
local notation "𝔏" => routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)

set_option hygiene false in
/-- The untyped datum of the route. -/
local notation "𝔘" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

set_option hygiene false in
/-- The expansion of the texts of the route. -/
local notation "𝔛" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table

set_option hygiene false in
/-- The action of the twists on the slot permutations of the route. -/
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))

set_option hygiene false in
/-- The twisted product of the slot permutations of the route by its lifts. -/
local notation "𝔊" => (routeTDatum X).Perms ⋊[actHom (routeSlotTwistR X).act (routeSlotTwistR X).mul]
  Equiv.Perm (ClassVariant D DL DR C)

variable (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))

variable (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
    (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X (routeTyping X))))
  (hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c)
  (hrow : ∀ x, M.isLine x → ∀ i b, ∃ c, 0 < M.mult x i b c)

set_option hygiene false in
/-- The kit of the loop transport at the route. -/
local notation "𝔎" => routeLoopCaps (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
  (routeTwist X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X (routeTyping X)).one
  (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X))

set_option hygiene false in
/-- The typed letters of the route are twisted by the copy reorders. -/
local notation "𝔱" => routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl)
  (tablePerm_dual D DL DR C X.fixed X.finite) (routeTD_laws X (routeTyping X))

set_option hygiene false in
/-- The visible classes of the route. -/
local notation "𝔙" => (routeLoopCaps (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X))
  (routeTwist X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X (routeTyping X)).one
  (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X))).visibleClasses
  (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M
    (routeTwist_laws X (routeTyping X))
  (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite)
    (routeTD_laws X (routeTyping X))) (routeWordTotalLines X M hML hcol hrow)

variable {Ctx : Type} {bits : BitEncoding Ctx} (arity : Ctx → ℕ) (stP : Program Ctx MacroState bits macroStateBits)
  (cutsP : Program Ctx (List (ℕ × ℕ)) bits (listBitEncoding (prodBitEncoding NB NB)))
  {b : ℕ} (NTP : CompileProg.NodeTablePrograms (routeTableSide X).NT b)
  (KDP : Program Ctx (List (Fin ((routeTDatum X).letters + 1))) bits (kindListBits (routeTDatum X).letters))
  (S : Ctx → SharedPositions 𝔘)

variable (st : Ctx → MacroState) (mk : Ctx → StartMarks)
  (letterCup : ∀ a : Letter, OExpr (𝔘).signature [] [(𝔛).letterOf a, (𝔛).letterOf (dualLetter a)])

set_option hygiene false in
/-- The word program of the state of a context. -/
local notation "𝔴" => fun x => EvenDatumCore.routeWordsC (routeCutsOf X) (st x)

set_option hygiene false in
/-- The compressed expression of the state of a context. -/
local notation "𝔠" => fun x => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X) (st x)

variable (PP : Program Ctx DecoProgram bits decoProgramBits)

variable (MKP : Program Ctx (List ((ℕ × ℕ) × ℕ)) bits (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (WP : Program Ctx (List GroupWordNode) bits (listBitEncoding EvenProg.gwBits))

variable (hpos₀ : ∀ a, 0 < (𝔘).readerCount a) (hMK : ∀ x, MKP.run x = (mk x).1)
  (hWP : ∀ x, WP.run x = (S x).words)

variable {r : ℕ} (hrS : Fintype.card (Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a)) ≤ r)
  [Fintype 𝔊] (hrG : Fintype.card 𝔊 ≤ r) (dflt : Fin r)

set_option hygiene false in
/-- The segment of the word tables at the route. -/
local notation "𝔚" => routeWordTabSegment X arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS
  hrG dflt

set_option hygiene false in
/-- The values of the group words at a tuple at the route. -/
local notation "𝔭" => routeWordPV X arity stP cutsP NTP KDP S

set_option hygiene false in
/-- The reading of the starts at a tuple at the route. -/
local notation "𝔡" => routeWordStarts X arity stP cutsP NTP KDP S st mk letterCup hpos₀

variable (e₀ : Ctx → OExpr (𝔘).signature [] []) (ps : Ctx → List ℕ)
  (hE : ∀ x, CExpr.expandVars 𝔛 (𝔴 x) (𝔠 x) = some (⟨[], [], e₀ x⟩, ps x))

variable (K F : LabelSegment bits (routeTDatum X).slotWidth r arity)
  (Dom : (x : Ctx) → (Fin (arity x) → Fin (routeTDatum X).slotWidth) → Prop)

set_option hygiene false in
/-- The definitions of the word tables at the route. -/
local notation "𝔇" => routeWordTabsDefs X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀
  hMK hWP hrS hrG dflt e₀ ps hE K F

set_option maxHeartbeats 3000000 in
/-- **The definitions of the word tables at the route have the facts of the fold** (Section 12) at their
place after the fibres of the readings of the three segments: `PreFacts.of_denotesAt` at their denotation, their
preserved relations, and no fibres. -/
theorem routeWordTabs_preFacts
    (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b) (x : Ctx)
    (hpvΓ : ∀ z h, Dom x z → 𝔭 x z h ∈ routeWordGroup X M st e₀ ps hE x)
    (H : TypedCouponsOf (routeTD X (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X)))
    {op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
      Fin (routeTDatum X).slotWidth} (hop : TwistOperation ((routeTDatum X).sortFrame (le_refl _) Finset.univ) op)
    (hmal : SymPlGH.IsMalTsev op)
    (hop' : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (hDp : PreservesRelation op (Dom x))
    (hΓc : ∀ g ∈ routeWordGroup X M st e₀ ps hE x, hop.Commutes (pairList (routeSlotTwistR X) (le_refl _) g,
      pairList (routeSlotTwistR X) (le_refl _) g, pairList (routeSlotTwistR X) (le_refl _) g,
      pairList (routeSlotTwistR X) (le_refl _) g))
    (hword : ∀ h (z₁ z₂ z₃ : Fin (arity x) → Fin (routeTDatum X).slotWidth), Dom x z₁ → Dom x z₂ → Dom x z₃ →
      hop.Commutes (pairList (routeSlotTwistR X) (le_refl _) (𝔭 x z₁ h),
        pairList (routeSlotTwistR X) (le_refl _) (𝔭 x z₂ h), pairList (routeSlotTwistR X) (le_refl _) (𝔭 x z₃ h),
        pairList (routeSlotTwistR X) (le_refl _) (𝔭 x (fun i => op (z₁ i) (z₂ i) (z₃ i)) h)))
    (hstart : StartsCombine (le_refl _) op (Dom x) (𝔡 x) fun lab =>
      (routeTDatum X).letterSort ((𝔗).lo (routeWordLabelStarts X st mk PP x lab).1
        (routeWordLabelStarts X st mk PP x lab).2))
    (rest : FoldDefs r) :
    PreFacts op (Dom x) (labelsLab 𝔚 K F x) (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ rest)
      ((labelsFibreLenProgram 𝔚 K F).run x) (𝔇 x) :=
  PreFacts.of_denotesAt
    (routeWordTabs_denotesAt_pre X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup
      PP MKP WP hpos₀ hMK hWP hrS hrG dflt e₀ ps hE K F Dom x rest)
    (fun j h _ => routeWordTabs_rel_preserved X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup
      PP MKP WP hpos₀ hMK hWP hrS hrG dflt e₀ ps hE K F Dom
      hst hcutsP hb x hpvΓ H hop hmal hop' hDp hΓc hword hstart rest j h)
    (fun j h ref href => by
      have h0 : (𝔇 x)[j].2 = none := by apply tabDefs_fibre
      rw [h0] at href
      simp at href)

end Route

end SymPlGH.Record.Direct
