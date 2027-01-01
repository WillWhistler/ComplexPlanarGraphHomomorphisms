module

public import SymPlGH.Even.Direct.Route.RouteTermSegFacts
public import SymPlGH.Even.Direct.TermSegmentProgs
public import SymPlGH.Even.Direct.RecordFrameRef
public import SymPlGH.Even.Direct.Route.RouteWordTabs
public import SymPlGH.Even.Direct.Route.RouteFITokenProgs
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessFIParts
public import SymPlGH.Even.Direct.TermMemberP
public import SymPlGH.Even.Direct.Route.RouteOccClosure
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessWalk
public import SymPlGH.Even.Direct.LiftSelTypedP
public import SymPlGH.Even.Direct.TermPar4
public import SymPlGH.Even.Direct.Route.RouteKeyFibres
public import SymPlGH.Even.Direct.Route.RouteTableUntwisted
public import SymPlGH.Even.Direct.Route.RouteTDKappaP
public import SymPlGH.Even.Direct.Route.RouteTermSegRoot
public import SymPlGH.Even.Direct.Route.RouteCouponOutKinds
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryFields
public import SymPlGH.Util.WithoutInfoTrees

/-!
# The segment of the terms of the word nodes at the route

Lemmas 14.36 and 14.37 and Section 12, at the lifts of the letters (Lemma 14.24).

The segment of the terms of the word nodes of the walk of the text (`termSegment`) at the programs of the route
(`routeTermSeg`): the positions of the tokens of the environment of the walk (`termRangeProgram` of `routeFIEnvToksP`), the
word tokens at the codes of the reference tuple read off the Mal'tsev frame of the domain (`termWordProgram`, `frameRefProgram`),
the data of the word nodes at the walk at the typed datum on the leg ledger (`termVisP` at the codes `termYP` of the
tuple), the table of the permutations of the words (`routeWordWPT`), the lengths of the nodes of the typed program
(`termLensProgram` of `routeWordPTP`) and the labels of the members (`memLabProgram` at the stored pairs of the occurrences
`routeWordSP`, the typing table `routeWordTTP` and the table of the permutations of the words). The program of the
labels of the members computes them (`routeTermMemLabProgram_run`, by `memLabProgram_run`, the stored pairs generating the
subgroup of the text by `routeOccData_closure`), and the labels of the segment are label congruences on the domain of
the walk (`routeTermSeg_congruent`, by `RouteTermSegFacts.congruent` at the facts of the word nodes and the root).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (permsBits LedgerOps WEnvL wenvLBits Tok WFrame wgFrBits LiftSt
  liftStBits colBits WRes wgRsBits)
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open scoped NumberField BigOperators

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Route

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

without_info_trees
set_option hygiene false in
/-- The typed core of the route. -/
local notation "𝐂" => routeTD X (routeTyping X)
without_info_trees
set_option hygiene false in
/-- The untyped core of the route. -/
local notation "𝐂₀" => routeDatumAt X (routeTyping X)
without_info_trees
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
without_info_trees
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
without_info_trees
set_option hygiene false in
/-- The expansion of the route. -/
local notation "𝐗" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
without_info_trees
set_option hygiene false in
/-- The compressed expressions of the route with the readers at the cuts. -/
local notation "𝐞" => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X)
without_info_trees
set_option hygiene false in
/-- The action of the twists on the slot permutations of the route. -/
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
without_info_trees
set_option hygiene false in
/-- The reorders of the slots of the copies of the route. -/
local notation "𝔱𝔰" => copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
without_info_trees
set_option hygiene false in
/-- The lifted letters of the route on the letters of its untyped datum. -/
local notation "𝔗" => routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀
without_info_trees
set_option hygiene false in
/-- The twisted product of the slot permutations of the route by its lifts. -/
local notation "𝔊" => (routeTDatum X).Perms ⋊[actHom (routeSlotTwistR X).act (routeSlotTwistR X).mul]
  Equiv.Perm (ClassVariant D DL DR C)
without_info_trees
set_option hygiene false in
/-- The lift group of the route. -/
local notation "𝐇𝐕" => Equiv.Perm (ClassVariant D DL DR C)
without_info_trees
set_option hygiene false in
/-- The typed letters of the route. -/
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)
without_info_trees
set_option hygiene false in
/-- The datum letters of the typed letters of the route. -/
local notation "𝐥𝐨𝐓" => (routeTD X (routeTyping X)).lo
without_info_trees
set_option hygiene false in
/-- The untyped letters of the typed datum of the route. -/
local notation "𝐮𝐧" => routeUntyped X (routeTyping X)
without_info_trees
set_option hygiene false in
/-- The readers of the untyped letters. -/
local notation "𝐡𝐮𝐧" => fun b => (routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜 b).symm
without_info_trees
set_option hygiene false in
/-- The untyped letters of the lifts of the letters. -/
local notation "𝐡𝐮𝐧𝐥𝐨" => routeUntyped_lo X (routeTyping X) 𝐟 𝐜 (routePerm X)
without_info_trees
set_option hygiene false in
/-- The readers of the typed letters. -/
local notation "𝐡𝐜𝐔" => routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜
without_info_trees
set_option hygiene false in
/-- The readers of the lifted letters. -/
local notation "𝐡𝐫₀" => routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)

variable (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
  (hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
  (hrL : ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X))
  (op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
    Fin (routeTDatum X).slotWidth)
  (hop : TwistOperation ((routeTDatum X).sortFrame (le_refl _) Finset.univ) op)
  (couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons →
    (routeTDatum X).Perms → TSel (routeReaders X) → TSel (routeReaders X))
  (carries : Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons → Bool) (closeL : ℕ → Bool)
  (st : Input D → MacroState)
  (RW : Input D → RouteWalkAt 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
    (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _)
    (textLabelCode (𝐂.datum 𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL
    carries (isIslandC closeL))

without_info_trees
set_option hygiene false in
/-- The arity of the record of the text at a context. -/
local notation "𝔞𝔯" => fun x => textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X))
  (RecordCodeLegs.ofSlots (𝐂.datum 𝐟 𝐜) (le_refl _) (routeTD_laws X (routeTyping X))) 𝐗 (EvenDatumCore.routeWordsC
    (routeCutsOf X)) 𝐞 (st x)

variable (harity : ∀ x, textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X)) (routeCodeLegs X) 𝐗
      (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 (st x) =
    ∑ j, LiftedLetters.textWidth (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X)) (le_refl _)
      (RW x).e₀ (CExpr.selectOf 𝐗 (RW x).ws (RW x).hE) j)

without_info_trees
set_option hygiene false in
/-- The cast of a context. -/
local notation "𝕔" x => routeCast 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries
  (isIslandC closeL) 𝔞𝔯 RW harity x
without_info_trees
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝒟" x => RouteD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
  (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode (𝐂.datum
    𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL)
  𝔞𝔯 RW harity x

/-! ### The programs of the segment of the terms -/

variable {lawsE : (𝐂.datum 𝐟 𝐜).Laws} {ME : MoritaLines (𝐂.datum 𝐟 𝐜) lawsE} {hsizeE : ∀ b, 0 < ME.size b}
  {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.Kˣ} (Tb : EvenTables ME hsizeE Λ val) (LB : LedgerOps Λ)
  (Gl : List ℕ) (act_e : Equiv.Perm (ClassVariant D DL DR C) → (𝐂.datum 𝐟 𝐜).Perms → (𝐂.datum 𝐟 𝐜).Perms)
  (envInP : Program ((Input D) × List (Fin (textLabelCount (routeTDatum X))))
    (((CExpr (𝐂₀.datum 𝐟 𝐜).signature × DecoProgram) × List (Fin (textLabelCount (routeTDatum X)))) ×
      EvenProg.TDBase Tb Gl)
    (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (routeTDatum X)))))
    (EvenProg.envLInBits Tb LB Gl (R₀ := 𝐂₀.datum 𝐟 𝐜) (d := textLabelCount (routeTDatum X))))
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (𝐗.letterOf x).val) {d₀ : ℕ}
  (code₀ : (𝐂₀.datum 𝐟 𝐜).Perms ↪ Fin d₀)

variable {lawsTL : (𝐂.datum 𝐟 𝐜).Laws} {MTL : MoritaLines (𝐂.datum 𝐟 𝐜) lawsTL} {hsizeTL : ∀ b, 0 < MTL.size b}
  {ΛL : Type} [CommGroup ΛL] {valL : ΛL →* (routeLetters X).K.Kˣ} (TbL : EvenTables MTL hsizeTL ΛL valL)
  (LBL : LedgerOps ΛL) (GlL : List ℕ)
  (leafRP leafOP : Program (WEnvL TbL GlL (𝐂₀.datum 𝐟 𝐜) 𝐇𝐕 (textLabelCount (routeTDatum X)) ×
      WFrame (LiftSt 𝐇𝐕 (𝐂.datum 𝐟 𝐜).Perms) (List (Tok (𝐂.datum 𝐟 𝐜) × (𝐇𝐕 × 𝐇𝐕))))
    (WRes (Fin MTL.blocks → TbL.Entry) (List (Tok (𝐂.datum 𝐟 𝐜) × (𝐇𝐕 × 𝐇𝐕))))
    (prodBitEncoding (wenvLBits TbL LBL GlL (𝐂₀.datum 𝐟 𝐜) 𝐇𝐕 (textLabelCount (routeTDatum X)))
      (wgFrBits (liftStBits (𝐂.datum 𝐟 𝐜) 𝐇𝐕) (aToksBits (𝐂.datum 𝐟 𝐜) 𝐇𝐕)))
    (wgRsBits (aToksBits (𝐂.datum 𝐟 𝐜) 𝐇𝐕) TbL LBL))
  (islandColP : Program (WEnvL TbL GlL (𝐂₀.datum 𝐟 𝐜) 𝐇𝐕 (textLabelCount (routeTDatum X)) ×
      (WFrame (LiftSt 𝐇𝐕 (𝐂.datum 𝐟 𝐜).Perms) (List (Tok (𝐂.datum 𝐟 𝐜) × (𝐇𝐕 × 𝐇𝐕))) ×
      List (Tok (𝐂.datum 𝐟 𝐜) × (𝐇𝐕 × 𝐇𝐕)))) (Fin MTL.blocks → TbL.Entry)
    (prodBitEncoding (wenvLBits TbL LBL GlL (𝐂₀.datum 𝐟 𝐜) 𝐇𝐕 (textLabelCount (routeTDatum X)))
      (prodBitEncoding (wgFrBits (liftStBits (𝐂.datum 𝐟 𝐜) 𝐇𝐕) (aToksBits (𝐂.datum 𝐟 𝐜) 𝐇𝐕))
        (aToksBits (𝐂.datum 𝐟 𝐜) 𝐇𝐕))) (colBits TbL LBL))
  (islandTokPL : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (envInPL : Program (Input D × List (Fin (textLabelCount (routeTDatum X))))
    (((CExpr (𝐂₀.datum 𝐟 𝐜).signature × DecoProgram) × List (Fin (textLabelCount (routeTDatum X)))) ×
      EvenProg.TDBase TbL GlL)
    (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (routeTDatum X)))))
    (EvenProg.envLInBits TbL LBL GlL (R₀ := 𝐂₀.datum 𝐟 𝐜) (d := textLabelCount (routeTDatum X))))
  (letterPL : Program (ℕ × Bool) ℕ PB NB) (letter_runL : ∀ x, letterPL.run x = (𝐗.letterOf x).val) {d₀L : ℕ}
  (code₀L : (𝐂₀.datum 𝐟 𝐜).Perms ↪ Fin d₀L) (CwL ewL : ℕ)

variable (KDP : Program (Input D) (List (Fin ((routeTDatum X).letters + 1))) (InputBits D)
    (kindListBits (routeTDatum X).letters))
  (frameP : Program (Input D) (RecordFrameCode (routeTDatum X).slotWidth) (InputBits D)
    (recordFrameCodeBits (routeTDatum X).slotWidth)) (hq₀ : 0 < (routeTDatum X).slotWidth)
  (stP : Program (Input D) MacroState (InputBits D) macroStateBits)
  (cutsP : Program (Input D) (List (ℕ × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding NB NB)))
  {b : ℕ} (NTP : CompileProg.NodeTablePrograms (routeTableSide X).NT b)
  (S : Input D → SharedPositions (𝐂₀.datum 𝐟 𝐜)) (mk : Input D → StartMarks)
  (PP : Program (Input D) DecoProgram (InputBits D) decoProgramBits)
  (MKP : Program (Input D) (List ((ℕ × ℕ) × ℕ)) (InputBits D)
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (WP : Program (Input D) (List GroupWordNode) (InputBits D) (listBitEncoding EvenProg.gwBits))
  (letterF : Program Letter (Fin (𝐂₀.datum 𝐟 𝐜).letters) PB (finBitEncoding (𝐂₀.datum 𝐟 𝐜).letters))
  {r₀ : ℕ} (hrS : Fintype.card (Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a)) ≤ r₀)
  [Fintype 𝔊] (hrG : Fintype.card 𝔊 ≤ r₀) (dfT : Fin r₀)

/-- **The context with the codes of a tuple at the route** (`termYP` at the program of the codes of the tuples). -/
abbrev routeTermYP := termYP (routeWordCodesProgram X KDP)

/-- **The reference tuple at the route**, read off the Mal'tsev frame of the domain (`frameRefProgram`). -/
abbrev routeTermZ0Program := frameRefProgram frameP (⟨0, hq₀⟩ : Fin (routeTDatum X).slotWidth)

/-- **The data of a word node at the route** (`termVisP`): the walk at the typed datum on the leg ledger at the codes
of the tuple. -/
abbrev routeTermVisProgram := termVisP TbL LBL GlL (𝐂₀.datum 𝐟 𝐜) 𝐇𝐕 (textLabelCount (𝐂.datum 𝐟 𝐜)) 𝔗 (routeReaders X) 𝐡𝐫₀ 𝐮𝐧
  𝐡𝐮𝐧 𝔞 leafRP leafOP islandColP islandTokPL carries (InputBits D) envInPL 𝐗 letterPL letter_runL
  (textLabelCode (𝐂.datum 𝐟 𝐜)) code₀L (moveRtProgram 𝔗 (routeReaders X) 𝐡𝐫₀ 𝐮𝐧 𝐡𝐮𝐧 𝔞) (routeTermYP X KDP) CwL ewL

/-- **The positions of the tokens at the route**: those of the tokens of the environment of the walk
(`routeFIEnvToksP`). -/
abbrev routeTermRangeProgram := termRangeProgram (routeFIEnvToksP (s := routePerm X) Tb LB Gl (textLabelCount (routeTDatum X)) act_e
  (InputBits D) envInP letterP letter_run (textLabelCode (routeTDatum X)) code₀)

/-- **The inputs with a row in the frame**: the frame of the domain lists a tuple. -/
abbrev routeTermRowsProgram : Program (Input D) Bool (InputBits D) BB :=
  CompileProg.notP (CompileProg.eqP (CoreProg.lengthProgram ((projectSecond _ _).comp frameP)) (constant _ NB 0))

/-- **The word tokens at the route** at the codes of the reference tuple (`termWordProgram` of `tdWordTokP` on the leg
ledger), at the inputs whose frame lists a tuple. -/
abbrev routeTermWordProgram := CompileProg.andP ((routeTermRowsProgram X frameP).comp (projectFirst _ _))
  (termWordProgram (tdWordTokP TbL LBL GlL (𝐂₀.datum 𝐟 𝐜) 𝐇𝐕 (textLabelCount (𝐂.datum 𝐟 𝐜)) 𝔗
    (routeReaders X) 𝐡𝐫₀ 𝐮𝐧 𝐡𝐮𝐧 𝔞 leafRP leafOP islandColP islandTokPL carries (InputBits D) envInPL 𝐗 letterPL
    letter_runL (textLabelCode (𝐂.datum 𝐟 𝐜)) code₀L (moveRtProgram 𝔗 (routeReaders X) 𝐡𝐫₀ 𝐮𝐧 𝐡𝐮𝐧 𝔞) CwL ewL)
  (routeWordCodesProgram X KDP) (routeTermZ0Program X frameP hq₀))

/-- Running the program `routeTermRowsProgram X frameP` on `x` returns `!decide ((frameP.run x).2.length =
0)`. -/
theorem routeTermRowsProgram_run (x : Input D) :
    (routeTermRowsProgram X frameP).run x = !decide ((frameP.run x).2.length = 0) := by
  simp only [routeTermRowsProgram, CompileProg.notP_run, CompileProg.eqP_run, CoreProg.lengthProgram_run, Program.comp_run,
    projectSecond_run, constant_run]

/-- Running the term word program returns the term words of the route. -/
theorem routeTermWordProgram_run (x : Input D) (p : ℕ) :
    (routeTermWordProgram X carries TbL LBL GlL leafRP leafOP islandColP islandTokPL envInPL letterPL letter_runL code₀L CwL
      ewL KDP frameP hq₀).run (x, p) = ((routeTermRowsProgram X frameP).run x &&
      (termWordProgram (tdWordTokP TbL LBL GlL (𝐂₀.datum 𝐟 𝐜) 𝐇𝐕 (textLabelCount (𝐂.datum 𝐟 𝐜)) 𝔗
        (routeReaders X) 𝐡𝐫₀ 𝐮𝐧 𝐡𝐮𝐧 𝔞 leafRP leafOP islandColP islandTokPL carries (InputBits D) envInPL 𝐗 letterPL
        letter_runL (textLabelCode (𝐂.datum 𝐟 𝐜)) code₀L (moveRtProgram 𝔗 (routeReaders X) 𝐡𝐫₀ 𝐮𝐧 𝐡𝐮𝐧 𝔞) CwL ewL)
      (routeWordCodesProgram X KDP) (routeTermZ0Program X frameP hq₀)).run (x, p)) := by
  simp only [routeTermWordProgram, CompileProg.andP_run, Program.comp_run, projectFirst_run]

/-- **The lengths of the nodes of the typed program at the route** (`termLensProgram` of `routeWordPTP`). -/
abbrev routeTermLensProgram := termLensProgram (routeWordPTP X PP)

/-- **The labels of the members at the route** (`memLabProgram`): at the stored pairs of the occurrences, the typing table
and the table of the permutations of the words of the route, the code `pairCodeOf` of the first member of the
twisted product passing the condition. -/
abbrev routeTermMemLabProgram := memLabProgram (routeSlotTwistR X) SemidirectProduct.equivProd.symm
  (prodBitEncoding (permsBits (R := routeTDatum X)) (liftBits 𝐇𝐕)) (routeWordSP X M stP cutsP NTP)
  (routeWordTTP X stP cutsP NTP PP MKP WP) (routeWordWPT X PP) PP letterF (pairCodeOf hrG)
  (Finset.univ : Finset 𝔊).toList

/-- **The segment of the terms of the word nodes at the route** (Section 12): `termSegment` at the
programs of the route, the slots and the members coded by `slotCodeOf` and `pairCodeOf`. -/
abbrev routeTermSeg : LabelSegment (InputBits D) (routeTDatum X).slotWidth r₀ 𝔞𝔯 :=
  termSegment 𝔗 (routeReaders X) 𝐡𝐫₀ 𝐮𝐧 𝐡𝐮𝐧 (slotCodeOf hrS) 𝔞𝔯
    (routeTermRangeProgram X Tb LB Gl act_e envInP letterP letter_run code₀) (routeTermWordProgram X carries TbL LBL GlL leafRP
      leafOP islandColP islandTokPL envInPL letterPL letter_runL code₀L CwL ewL KDP frameP hq₀)
    (routeTermVisProgram X carries TbL LBL GlL leafRP leafOP islandColP islandTokPL envInPL letterPL letter_runL code₀L CwL
      ewL KDP) (routeTermZ0Program X frameP hq₀) (routeWordWPT X PP) (routeTermLensProgram X PP)
    (routeTermMemLabProgram X M stP cutsP NTP PP MKP WP letterF hrG) ((Finset.univ : Finset 𝔊).toList.map (pairCodeOf hrG))
    dfT

/-! ### The labels of the members -/

variable (e₀w : Input D → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []) (psw : Input D → List ℕ)
  (hEw : ∀ x, CExpr.expandVars 𝐗 (EvenDatumCore.routeWordsC (routeCutsOf X) (st x)) (𝐞 (st x)) =
    some (⟨[], [], e₀w x⟩, psw x))

include e₀w psw hEw in
/-- **The program of the labels of the members computes them** (`hmemP` of the segment of the terms; `memLabProgram_run`):
the stored pairs of the occurrences of the text generate the subgroup of the text (`routeOccData_closure`), the typing
table is that of the typed program (`routeWordTTP_run`, `typesTab_spec`) and the table of the permutations of the
words reads the permutations of the words of the nodes (`routeWordWPT_getD`). -/
theorem routeTermMemLabProgram_run (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b) (hMK : ∀ x, MKP.run x = (mk x).1) (hWP : ∀ x, WP.run x = (S x).words)
    (hletter : ∀ y, letterF.run y = (𝐗).letterOf y) (x : Input D)
    (d : ((ℕ × Bool) × 𝐇𝐕) × ((routeTDatum X).Perms × 𝐇𝐕)) :
    (routeTermMemLabProgram X M stP cutsP NTP PP MKP WP letterF hrG).run (x, d) =
      memLabOf (𝐗).letterOf 𝐭𝐥 𝐥𝐨𝐓 (routeSlotTwistR X) (routeWordLabelStarts X st mk PP x) (routeWordTwists X S st x)
        (PP.run x) (routeWordGroup X M st e₀w psw hEw x) (Finset.univ : Finset 𝔊).toList (pairCodeOf hrG) d := by
  have hΓ : ∀ x, routeWordGroup X M st e₀w psw hEw x = Subgroup.closure {y | y ∈ ((routeWordSP X M stP cutsP NTP).run
      x).map (SemidirectProduct.equivProd.symm : (routeTDatum X).Perms × 𝐇𝐕 ≃ 𝔊)} := fun x =>
    (routeOccData_closure (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
      (routeDatumAt X (routeTyping X)) (routeTable X (routeTyping X)) (routeRail X)
      (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X) stP st hst cutsP hcutsP NTP hb 𝔗 M
      (EvenProg.outPC 𝔗 𝐗 (EvenDatumCore.routeWordsC (routeCutsOf X) (st x)))
      (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
      (routeTwist X (routeTyping X)) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
      (copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
      (routeSlotTwistR X).act (routeSlotTwistR X).mul x (hEw x)).symm
  have a := memLabProgram_run (lo := (𝐗).letterOf) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (hτ := routeSlotTwistR X)
    (st := routeWordLabelStarts X st mk PP) (tw := routeWordTwists X S st) (P := fun x => PP.run x)
    (Γ := routeWordGroup X M st e₀w psw hEw) (ι := SemidirectProduct.equivProd.symm)
    (eA := prodBitEncoding (permsBits (R := routeTDatum X)) (liftBits 𝐇𝐕)) (SP := routeWordSP X M stP cutsP NTP)
    (TTP := routeWordTTP X stP cutsP NTP PP MKP WP) (WPT := routeWordWPT X PP) (PP := PP) (letterP := letterF)
    (pairVal := pairCodeOf hrG) (gs := (Finset.univ : Finset 𝔊).toList) (hlo := routeWord_hlo X)
    (hsd := fun y => by convert routeWord_hsd X y using 1) (hletter := hletter) (hΓ := hΓ)
    (hTT := fun x i hi u => by
      rw [routeWordTTP_run X stP cutsP NTP S st mk PP MKP WP hMK hWP hst hcutsP hb x]
      exact typesTab_spec 𝔗 𝐗 _ _ (PP.run x) i hi u)
    (hWP := fun x i _ => routeWordWPT_getD X PP x i) (hPP := fun _ => rfl) (x := x) (d := d)
  exact a

/-! ### The congruence of the labels of the segment of the terms -/

variable (pv : (x : Input D) → RouteTuples 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (le_refl _) 𝐗
    (RW x).ws (RW x).hE → ℕ → 𝔊)
  (TD : ∀ x, RouteLegTD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
    (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _)
    (textLabelCode (𝐂.datum 𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL
    carries (isIslandC closeL) RW TbL LBL GlL (routeUntyped X (routeTyping X))
    (fun b => (routeUntyped_readerCount X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) b).symm) leafRP leafOP islandColP islandTokPL (InputBits D) envInPL letterPL
    letter_runL code₀L CwL ewL (routeUntyped_lo X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X)) (routeActsOnSortsR X) (routeSlotTwistR X) x)
  (htl : ∀ x, (TD x).tl = 𝐭𝐥) (hloT : ∀ x, (TD x).loT = 𝐥𝐨𝐓)
  (hvals : ∀ x z, (TD x).vals z = fun h => (pv x z h).left)

include e₀w psw hEw in
/-- **The labels of the segment of the terms of the word nodes at the route are label congruences on the domain of the
walk** (proof of Lemma 14.36, Section 12): `RouteTermSegFacts.congruent` at the programs of the route, from the facts
`Fc` of the word nodes and of the root; the codes of the tuples are those of the walk (`hcodes`), the reference tuple
read off the Mal'tsev frame lies in every nonempty domain (`frameRef_mem`), the table of the permutations of the words
and the lengths of the nodes are those of the typed program `PP` of the walk at the typed datum (`hPP`), the labels of
the members are computed (`routeTermMemLabProgram_run`) and the domain is preserved (`routeD_preserves`). -/
theorem routeTermSeg_congruent (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b) (hMK : ∀ x, MKP.run x = (mk x).1) (hWP : ∀ x, WP.run x = (S x).words)
    (hletter : ∀ y, letterF.run y = (𝐗).letterOf y)
    (hcodes : ∀ x a, (𝒟 x) a → (routeWordCodesProgram X KDP).run (x, List.ofFn a) = List.ofFn ((RW x).cz ((𝕔 x) a)))
    (domFor : ∀ x, RecordFrameFor (𝒟 x) (frameP.run x)) (hPP : ∀ x, PP.run x = (TD x).P₀)
    (hrc : ∀ a, 0 < (routeTDatum X).readerCount a)
    (Fc : RouteTermSegFacts (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X)
    (laws := routeTD_laws X (routeTyping X)) (C₀ := 𝐂₀) (A := routeTwist X (routeTyping X)) (act := 𝔞)
    (readers := routeReaders X) (hreaders := 𝐡𝐫₀) (hq := le_refl _) (code := textLabelCode (𝐂.datum 𝐟 𝐜)) (hrd := hrd)
    (hrL := hrL) (M := M) (τ := 𝔱𝔰) (X := 𝐗) (Asel := SelAlg.explicit (routeTDatum X)) (Φ := Finset.univ) (words := [])
    (op := op) (hop := hop) (couponOutL := couponOutL) (carries := carries) (island := isIslandC closeL) (arity := 𝔞𝔯)
    (RW := RW) (harity := harity) (Tb := TbL) (LB := LBL) (Gl := GlL) (un := 𝐮𝐧) (hun := 𝐡𝐮𝐧) (leafRP := leafRP)
    (leafOP := leafOP) (islandColP := islandColP) (islandTokProgram := islandTokPL) (bits := InputBits D) (envInP := envInPL)
    (letterP := letterPL) (letter_run := letter_runL) (code₀ := code₀L) (Cw := CwL) (ew := ewL) (hunlo := 𝐡𝐮𝐧𝐥𝐨)
    (hS := routeActsOnSortsR X) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (hcount := 𝐡𝐜𝐔) (hτ := routeSlotTwistR X)
    (st := routeWordLabelStarts X st mk PP) (tw := routeWordTwists X S st) (Γ := routeWordGroup X M st e₀w psw hEw)
    (hop' := hop) (pv := pv) (hlo := routeWord_hlo X) (hdual := routeWord_hdual X) (hmate := routeWord_hmate X)
    (TD := TD) (htl := htl) (hloT := hloT) (hvals := hvals) (tabP := routeWordWPT X PP)) :
    (routeTermSeg X M carries st Tb LB Gl act_e envInP letterP letter_run code₀ TbL LBL GlL leafRP leafOP islandColP
      islandTokPL envInPL letterPL letter_runL code₀L CwL ewL KDP frameP hq₀ stP cutsP NTP PP MKP WP letterF hrS hrG
      dfT).Congruent op fun x => 𝒟 x := by
  have hz0 : ∀ x, (routeTermZ0Program X frameP hq₀).run x =
      List.ofFn (frameRef frameP (⟨0, hq₀⟩ : Fin (routeTDatum X).slotWidth) (𝔞𝔯 x) x) := fun x =>
    frameRefProgram_run frameP _ x (domFor x).markers
  have hD0 : ∀ x z, (𝒟 x) z → (𝒟 x) (frameRef frameP (⟨0, hq₀⟩ : Fin (routeTDatum X).slotWidth) (𝔞𝔯 x) x) :=
    fun x _ hz => frameRef_mem frameP _ x (domFor x) hz
  have hyP : ∀ x a, (𝒟 x) a → (routeTermYP X KDP).run (x, List.ofFn a) = (x, List.ofFn ((RW x).cz ((𝕔 x) a))) :=
    fun x a ha => by rw [termYP_run, hcodes x a ha]
  have hwordP : ∀ x, (∃ z, (𝒟 x) z) → ∀ p, (routeTermWordProgram X carries TbL LBL GlL leafRP leafOP islandColP islandTokPL
      envInPL letterPL letter_runL code₀L CwL ewL KDP frameP hq₀).run (x, p) =
      (tdWordTokP TbL LBL GlL (𝐂₀.datum 𝐟 𝐜) 𝐇𝐕 (textLabelCount (𝐂.datum 𝐟 𝐜)) 𝔗 (routeReaders X) 𝐡𝐫₀ 𝐮𝐧 𝐡𝐮𝐧 𝔞 leafRP
        leafOP islandColP islandTokPL carries (InputBits D) envInPL 𝐗 letterPL letter_runL (textLabelCode (𝐂.datum 𝐟 𝐜))
        code₀L (moveRtProgram 𝔗 (routeReaders X) 𝐡𝐫₀ 𝐮𝐧 𝐡𝐮𝐧 𝔞) CwL ewL).run ((x, List.ofFn ((RW x).cz ((𝕔 x)
          (frameRef frameP (⟨0, hq₀⟩ : Fin (routeTDatum X).slotWidth) (𝔞𝔯 x) x)))), p) :=
    fun x hne p => by
      have hrow : (routeTermRowsProgram X frameP).run x = true := by
        rw [routeTermRowsProgram_run]
        obtain ⟨z, hz⟩ := hne
        obtain ⟨w, hw⟩ := (domFor x).frame.nonempty_of_nonempty z hz
        cases h : (frameP.run x).2 with
        | nil => rw [h] at hw; simp at hw
        | cons row rows => simp
      rw [routeTermWordProgram_run, hrow, Bool.true_and, termWordProgram_run, hz0 x, hcodes x _ (hD0 x _ hne.choose_spec)]
  have htabP : ∀ x, (routeWordWPT X PP).run x = wordPermTable 𝔗 𝐗 (RW x).ws := fun x => by
    simp only [routeWordWPT, Program.comp_run, CompileProg.eraseProgram_run]
    erw [wordPermTableProgram_run]
    rw [hPP x, ← (TD x).hws]
  have hlens : ∀ x a, ((routeTermLensProgram X PP).run x).getD a 0 =
      (typedDecoProgram 𝔗 (𝐗).letterOf 𝐭𝐥 (TD x).P₀).len a := fun x a => by
    rw [termLensProgram_getD, routeWordPTP_run, hPP x]
  have hmemP : ∀ x d, (routeTermMemLabProgram X M stP cutsP NTP PP MKP WP letterF hrG).run (x, d) =
      memLabOf (𝐗).letterOf 𝐭𝐥 𝐥𝐨𝐓 (routeSlotTwistR X) (routeWordLabelStarts X st mk PP x) (routeWordTwists X S st x)
        (TD x).P₀ (routeWordGroup X M st e₀w psw hEw x) (Finset.univ : Finset 𝔊).toList (pairCodeOf hrG) d :=
    fun x d => by
      rw [routeTermMemLabProgram_run X M st stP cutsP NTP S mk PP MKP WP letterF hrG e₀w psw hEw hst hcutsP hb hMK hWP
        hletter x d, hPP x]
  have hc := RouteTermSegFacts.congruent (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X)
    (laws := routeTD_laws X (routeTyping X)) (C₀ := 𝐂₀) (A := routeTwist X (routeTyping X)) (act := 𝔞)
    (readers := routeReaders X) (hreaders := 𝐡𝐫₀) (hq := le_refl _) (code := textLabelCode (𝐂.datum 𝐟 𝐜)) (hrd := hrd)
    (hrL := hrL) (M := M) (τ := 𝔱𝔰) (X := 𝐗) (Asel := SelAlg.explicit (routeTDatum X)) (Φ := Finset.univ)
    (words := []) (op := op) (hop := hop) (couponOutL := couponOutL) (carries := carries) (island := isIslandC closeL)
    (arity := 𝔞𝔯) (RW := RW) (harity := harity) (Tb := TbL) (LB := LBL) (Gl := GlL) (un := 𝐮𝐧) (hun := 𝐡𝐮𝐧)
    (leafRP := leafRP) (leafOP := leafOP) (islandColP := islandColP) (islandTokProgram := islandTokPL) (bits := InputBits D)
    (envInP := envInPL) (letterP := letterPL) (letter_run := letter_runL) (code₀ := code₀L) (Cw := CwL) (ew := ewL)
    (hunlo := 𝐡𝐮𝐧𝐥𝐨) (hS := routeActsOnSortsR X) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (hcount := 𝐡𝐜𝐔) (hτ := routeSlotTwistR X)
    (st := routeWordLabelStarts X st mk PP) (tw := routeWordTwists X S st) (Γ := routeWordGroup X M st e₀w psw hEw)
    (hop' := hop) (pv := pv) (hlo := routeWord_hlo X) (hdual := routeWord_hdual X) (hmate := routeWord_hmate X)
    (TD := TD) (htl := htl) (hloT := hloT) (hvals := hvals) (yP := routeTermYP X KDP) (hyP := hyP)
    (tabP := routeWordWPT X PP) (htabP := htabP) (dflt := dfT) (lensP := routeTermLensProgram X PP) (hlens := hlens)
    (rangeTP := routeTermRangeProgram X Tb LB Gl act_e envInP letterP letter_run code₀)
    (hr := fun x => termRangeProgram_range _ x)
    (wordP := routeTermWordProgram X carries TbL LBL GlL leafRP leafOP islandColP islandTokPL envInPL letterPL letter_runL
      code₀L CwL ewL KDP frameP hq₀) (hwordP := hwordP)
    (z0P := routeTermZ0Program X frameP hq₀) (z₀ := fun x => frameRef frameP (⟨0, hq₀⟩ : Fin (routeTDatum X).slotWidth)
      (𝔞𝔯 x) x) (hz0 := hz0) (hD0 := hD0) (slotVal := slotCodeOf hrS) (hslot := slotCodeOf_injective hrS)
    (memLabProgram := routeTermMemLabProgram X M stP cutsP NTP PP MKP WP letterF hrG) (hmemP := hmemP)
    (pairVal := pairCodeOf hrG) (hpair := pairCodeOf_injective hrG) (gs := (Finset.univ : Finset 𝔊).toList)
    (hgs := fun g => Finset.mem_toList.mpr (Finset.mem_univ g)) (hrc := hrc) (hpos := routeReaders_pos X M) Fc
    (fun x => routeD_preserves (op := op) 𝔞𝔯 RW harity x)
  exact hc

/-- **A word token is read only at an input whose domain has a point** (`hguard` of `routeFI_tdRouteNe`): the frame
lists a tuple there, and the listed tuples lie in the domain. -/
theorem routeTermWordProgram_guard (domFor : ∀ x, RecordFrameFor (𝒟 x) (frameP.run x)) (x : Input D) (p : ℕ)
    (h : (routeTermWordProgram X carries TbL LBL GlL leafRP leafOP islandColP islandTokPL envInPL letterPL letter_runL code₀L
      CwL ewL KDP frameP hq₀).run (x, p) = true) : ∃ z, (𝒟 x) z := by
  rw [routeTermWordProgram_run, Bool.and_eq_true, routeTermRowsProgram_run] at h
  have h1 := h.1
  cases hr : (frameP.run x).2 with
  | nil => rw [hr] at h1; simp at h1
  | cons row rows =>
      have hrow : row ∈ (frameP.run x).2 := by rw [hr]; exact List.mem_cons_self
      have hlen := (domFor x).rowLength row hrow
      have he : List.ofFn (frameRef frameP (⟨0, hq₀⟩ : Fin (routeTDatum X).slotWidth) (𝔞𝔯 x) x) = row := by
        apply List.ext_getElem (by simp [hlen])
        intro i h₁ h₂
        simp [frameRef, hr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
      exact ⟨_, (domFor x).frame.subset _ (by rw [he]; exact hrow)⟩

/-! ### Facts of the word nodes at the values of the group words of the route -/

/-- **The table of the permutations of the words reads every reference of the typed program** (`htab` of
`RouteTermSegFacts`; `tabReads_typed`), at the typed reading of every cast tuple, when `PP` is the program of the walk
at the typed datum. -/
theorem routeTermSeg_htab (hPP : ∀ x, PP.run x = (TD x).P₀) (x : Input D)
    (z : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) :
    TabReads 𝔗 𝐮𝐧 (typedDecoProgram 𝔗 (𝐗).letterOf 𝐭𝐥 (TD x).P₀)
      (tdReading ((TD x).D₀ ((𝕔 x) z)) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (fun h => (pv x ((𝕔 x) z) h).left) (TD x).P₀ 𝔞 (TD x).κ)
      ((routeWordWPT X PP).run x) := by
  have hw : (routeWordWPT X PP).run x = wordPermTable 𝔗 𝐗 (eraseDecorated (TD x).P₀) := by
    simp only [routeWordWPT, Program.comp_run, CompileProg.eraseProgram_run]
    erw [wordPermTableProgram_run]
    rw [hPP x]
  rw [hw]
  exact tabReads_typed 𝔗 𝐮𝐧 𝐗 𝐭𝐥 (TD x).P₀ _ (routeWord_hmate X) (routeWord_hdual X) (fun y l => routeWord_hlo X y l)
    𝐡𝐮𝐧𝐥𝐨

/-- **The twists of the values of the group words are the twists of the words** (`hpvr` of `RouteTermSegFacts`;
`routeWordPV_right`). -/
theorem routeTermSeg_hpvr (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b) (hpvW : ∀ x a h, (𝒟 x) a → pv x ((𝕔 x) a) h = routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x a h)
    (x : Input D) (zs : Fin 4 → Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) (hzs : ∀ w, (𝒟 x) (zs w))
    (w : Fin 4) (h : ℕ) : (pv x ((𝕔 x) (zs w)) h).right = routeWordTwists X S st x h := by
  rw [hpvW x (zs w) h (hzs w)]
  exact routeWordPV_right X 𝔞𝔯 stP cutsP NTP KDP S st hst hcutsP hb x (zs w) h

/-- **The lists of the values of the group words at four tuples, the fourth the operation of the first three, commute
with the operation** (`hpv4` of `RouteTermSegFacts`), from the commutation of the values of the route (`hword`). -/
theorem routeTermSeg_hpv4
    (hpvW : ∀ x a h, (𝒟 x) a → pv x ((𝕔 x) a) h = routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x a h)
    (hword : ∀ x h (z₁ z₂ z₃ : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth), (𝒟 x) z₁ → (𝒟 x) z₂ → (𝒟 x) z₃ →
      hop.Commutes (pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₁ h),
        pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₂ h),
        pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₃ h),
        pairList (routeSlotTwistR X) (le_refl _)
          (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x (fun i => op (z₁ i) (z₂ i) (z₃ i)) h)))
    (x : Input D) (zs : Fin 4 → Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) (hzs : ∀ w, (𝒟 x) (zs w))
    (h3 : ∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) (h : ℕ) :
    Comm4 (routeSlotTwistR X) (le_refl _) hop fun w => pv x ((𝕔 x) (zs w)) h := by
  have e3 : zs 3 = fun i => op (zs 0 i) (zs 1 i) (zs 2 i) := funext h3
  show hop.Commutes (pairList (routeSlotTwistR X) (le_refl _) (pv x ((𝕔 x) (zs 0)) h),
    pairList (routeSlotTwistR X) (le_refl _) (pv x ((𝕔 x) (zs 1)) h),
    pairList (routeSlotTwistR X) (le_refl _) (pv x ((𝕔 x) (zs 2)) h),
    pairList (routeSlotTwistR X) (le_refl _) (pv x ((𝕔 x) (zs 3)) h))
  rw [hpvW x (zs 0) h (hzs 0), hpvW x (zs 1) h (hzs 1), hpvW x (zs 2) h (hzs 2), hpvW x (zs 3) h (hzs 3), e3]
  exact hword x h (zs 0) (zs 1) (zs 2) (hzs 0) (hzs 1) (hzs 2)


/-- **The twists of the decorations of the walk at the typed datum type the nodes** (`hκ` of `RouteTermSegFacts`;
`routeKappaL_types`): when they are read off the typing table of the route at the typed program of the walk. -/
theorem routeTermSeg_hκ (hPP : ∀ x, PP.run x = (TD x).P₀)
    (hκT : ∀ x, (TD x).κ = routeKappaL 𝔗 𝐗 (EvenDatumCore.routeWordsC (routeCutsOf X) (st x)) (𝐞 (st x)) (mk x)
      (S x).words (TD x).P₀)
    (x : Input D) (i : ℕ) (u : 𝐇𝐕)
    (h : TypesNode 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (routeWordTwists X S st x) (TD x).P₀ i u) :
    TypesNode 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (routeWordTwists X S st x) (TD x).P₀ i
      ((TD x).κ i) := by
  simp only [routeWordLabelStarts, routeWordTwists, hPP x] at h ⊢
  rw [hκT x]
  exact routeKappaL_types 𝔗 𝐗 _ _ (mk x) (S x).words (TD x).P₀ i u h


/-- **The leaves of the walk other than the occurrences have equal input and output permutations** (`hleafU` of
`RouteTermSegFacts`; `wordPerm_leaf_eq`): the entries of the table of the route are untwisted at the typed letters
(`routeTableSide_untwisted`) and the dual of every letter has the inverse permutation. -/
theorem routeTermSeg_hleafU (x : Input D) (c : CExpr (𝐂₀.datum 𝐟 𝐜).signature) (hc : IsLeafC c)
    (hk : ∀ k, c ≠ .occ k) {E : Σ u v, OExpr (𝐂₀.datum 𝐟 𝐜).signature u v} {qs : List ℕ}
    (hE : CExpr.expandVars 𝐗 (RW x).ws c = some (E, qs)) : wordPerm (𝔗).σ E.1 = wordPerm (𝔗).σ E.2.1 :=
  wordPerm_leaf_eq 𝔗 𝐗 (RW x).ws (fun l u v e' he => routeTableSide_untwisted X l u v e' he) (routeWord_hmate X) c
    hc hk hE


/-! ### The facts of the word nodes and of the root at the route -/

end Route

end SymPlGH.Record.Direct
