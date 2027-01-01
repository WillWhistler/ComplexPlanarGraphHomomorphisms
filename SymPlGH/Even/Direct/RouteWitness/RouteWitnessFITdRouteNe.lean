module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessFITd
public import SymPlGH.Even.Direct.TermRouteLaws
public import SymPlGH.Even.Direct.TermRouteSegments
public import SymPlGH.Even.Direct.Route.RouteWordTabs
public import SymPlGH.Evaluation.Odd.Record.Row.RowLabelAssocRight
public import SymPlGH.Even.Direct.Even.EvenDatumPrincipal
public import SymPlGH.Util.WithoutInfoTrees

/-!
# The tables of the input terms at the route on every domain

See Lemmas 14.36 and 14.37, with Lemma 12.4, read in the labelled frame of Lemmas 13.25 and 14.37.

The tables of the input terms have the facts of the fold after the word tables of the route at every input, the
reference tuple lying in the domain only where the domain has a point (`routeFI_tdRouteNe`). A word node is read only
at an input whose domain has a point (`hguard`). Where the domain has a point the facts of the terms are read on the
domain completed to every tuple at the inputs with an empty domain (`domOrTop`), which contains the reference tuple at
every input and is the domain at the input; where it has none there are no word nodes, so no entries of the terms and
no definitions.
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
open SymPlGH.Evaluation.Odd.Record.EvenProg (SubAt permsBits LedgerOps WEnvL wenvLBits Tok)
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open scoped NumberField BigOperators

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section DomOrTop

attribute [local instance] Classical.propDecidable

variable {n q : ℕ}

/-- **A domain completed at emptiness**: the domain when it has a point, every tuple otherwise. -/
def domOrTop (D : (Fin n → Fin q) → Prop) : (Fin n → Fin q) → Prop :=
  if ∃ z, D z then D else fun _ => True

/-- **A domain with a point is its completion.** -/
theorem domOrTop_of_ne {D : (Fin n → Fin q) → Prop} (h : ∃ z, D z) : domOrTop D = D := by
  unfold domOrTop
  simp only [h, ↓reduceIte]

/-- **The completion of an empty domain contains every tuple.** -/
theorem domOrTop_of_not {D : (Fin n → Fin q) → Prop} (h : ¬ ∃ z, D z) (z : Fin n → Fin q) : domOrTop D z := by
  unfold domOrTop
  simp [h]

end DomOrTop

section Route

attribute [local instance] Classical.propDecidable

without_info_trees
set_option hygiene false in
/-- The typed core of the route. -/
local macro "𝐂" : term => `(routeTD X (routeTyping X))
without_info_trees
set_option hygiene false in
/-- The untyped core of the route. -/
local macro "𝐂₀" : term => `(routeDatumAt X (routeTyping X))
without_info_trees
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local macro "𝐟" : term => `(rangeSection (routeLetters X).K)
without_info_trees
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local macro "𝐜" : term => `(starRingEnd (routeLetters X).K.K)
without_info_trees
set_option hygiene false in
/-- The expansion of the route. -/
local macro "𝐗" : term => `((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
without_info_trees
set_option hygiene false in
/-- The compressed expressions of the route with the readers at the cuts. -/
local macro "𝐞" : term => `((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X))
without_info_trees
set_option hygiene false in
/-- The action of the twists on the slot permutations of the route. -/
local macro "𝔞" : term => `(copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
without_info_trees
set_option hygiene false in
/-- The reorders of the slots of the copies of the route. -/
local macro "𝔱𝔰" : term => `(copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
without_info_trees
set_option hygiene false in
/-- The lifted letters of the route on the letters of its untyped datum. -/
local macro "𝔗" : term => `(routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
without_info_trees
set_option hygiene false in
/-- The twisted product of the slot permutations of the route by its lifts. -/
local macro "𝔊" : term => `((routeTDatum X).Perms ⋊[actHom (routeSlotTwistR X).act (routeSlotTwistR X).mul]
  Equiv.Perm (ClassVariant D DL DR C))
without_info_trees
set_option hygiene false in
/-- The arity of the record of the text at a context. -/
local macro "𝔞𝔯" : term => `(fun x => textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X))
  (RecordCodeLegs.ofSlots (𝐂.datum 𝐟 𝐜) (le_refl _) (routeTD_laws X (routeTyping X))) 𝐗 (EvenDatumCore.routeWordsC
    (routeCutsOf X)) 𝐞 (st x))
without_info_trees
set_option hygiene false in
/-- The cast of a context. -/
local macro "𝕔" x:term : term =>
  `(routeCast 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries
  (isIslandC closeL) 𝔞𝔯 RW harity $x)
without_info_trees
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local macro "𝒟" x:term : term =>
  `(RouteD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
  (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X)) (le_refl _) (textLabelCode (𝐂.datum
    𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL)
  𝔞𝔯 RW harity $x)
without_info_trees
set_option hygiene false in
/-- The top label of the root at a tuple of the record. -/
local macro "𝕥" : term => `(fun x a => topCL (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞 (RW x).inProgram (RW x).outP (RW x).c
  (List.ofFn ((RW x).cz ((𝕔 x) a))) 1)
without_info_trees
set_option hygiene false in
/-- The domain of the fold at a context. -/
local macro "𝔻ₘ" x:term:max : term => `(Dm $x)
without_info_trees
set_option hygiene false in
/-- The segment of the word tables at the route. -/
local macro "𝔚" : term =>
  `(routeWordTabSegment X 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS hrG dfl)
without_info_trees
set_option hygiene false in
/-- The third segment of the labels with the root. -/
local macro "𝔽𝟑" : term =>
  `(routeFIF₃ X M hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl Lg Ls TS nb tokP
  isTrP dirP c₀ topP htop)
without_info_trees
set_option hygiene false in
/-- The labels of the three segments with the root. -/
local macro "𝕃𝔸𝔹" x:term:max : term => `(labelsLab 𝔚 Kd.segment 𝔽𝟑 $x)
without_info_trees
set_option hygiene false in
/-- The fibres of the readings of the labels of the three segments with the root. -/
local macro "𝔽𝕀𝔹" x:term:max : term => `(fibreDefs id (labelsRds 𝔚 Kd.segment 𝔽𝟑 $x))
without_info_trees
set_option hygiene false in
/-- The environment of the fold at a context, as a program. -/
local macro "𝔼" : term => `(routeWalkEnvP Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X)) 𝔗 act_e (InputBits D) envInP 𝐗 letterP letter_run (textLabelCode (routeTDatum X))
  code₀)
without_info_trees
set_option hygiene false in
/-- The encoding of the environments of the fold. -/
local macro "𝔈𝔅" : term => `(wenvLBits Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X)))
without_info_trees
set_option hygiene false in
/-- The paired environments of the fold. -/
local macro "𝔈𝔓" : term => `((Input D) × WEnvL Tb Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X)))
without_info_trees
set_option hygiene false in
/-- The encoding of the paired environments of the fold. -/
local macro "𝔈𝔓𝔅" : term => `(prodBitEncoding (InputBits D) 𝔈𝔅)
without_info_trees
set_option hygiene false in
/-- The environment of the fold at a context paired with the context. -/
local macro "𝔼𝔓" : term => `(pairEnvProgram (InputBits D) 𝔈𝔅 𝔼)
without_info_trees
set_option hygiene false in
/-- The definitions of the word tables at the route. -/
local macro "𝔇" : term => `(routeWordTabsDefs X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀
  hMK hWP hrS hrG dfl e₀w psw hEw Kd.segment 𝔽𝟑)
without_info_trees
set_option hygiene false in
/-- The program of the word tables of the route on the paired environment. -/
local macro "𝐩₀" : term =>
  `(routeFIp₀ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop)
without_info_trees
set_option hygiene false in
/-- The program of the tables of the input terms on the paired environment. -/
local macro "𝐩₁" : term => `(tdP.comp (projectFirst (InputBits D) 𝔈𝔅))
without_info_trees
set_option hygiene false in
/-- The program of the supports of the bent strips. -/
local macro "𝐩₂" : term => `(routeFIp₂ X M r₀ Tb LB Gl toksP tagP dS frP trProgram)
without_info_trees
set_option hygiene false in
/-- The number of the fibres of the readings on the paired environment. -/
local macro "𝐋₀" : term => `((labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑).comp (projectFirst (InputBits D) 𝔈𝔅))
without_info_trees
set_option hygiene false in
/-- The start of the supports of the bent strips. -/
local macro "𝐛₁" : term =>
  `(routeFIb₁ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP)
without_info_trees
set_option hygiene false in
/-- The program of the ok fibres of the transports. -/
local macro "𝐩₃" : term =>
  `(routeFIp₃ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP toksP tagP dS frP
    enc
    ℓP
  okvProgram)
without_info_trees
set_option hygiene false in
/-- The start of the word tables of the island cores. -/
local macro "𝐛₄" : term =>
  `(routeFIb₄ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP toksP tagP dS frP
    trProgram
  enc ℓP okvProgram)
without_info_trees
set_option hygiene false in
/-- The program of the word tables of the island cores. -/
local macro "𝐩₄" : term =>
  `(routeFIp₄ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP toksP tagP dS frP
    trProgram
  enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt tabUP ℓUP)
without_info_trees
set_option hygiene false in
/-- The start of the segments of the island cores. -/
local macro "𝐛₅" : term =>
  `(routeFIb₅ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP
    htop tdP toksP tagP dS frP trProgram enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt tabUP ℓUP)
without_info_trees
set_option hygiene false in
/-- The segments of the island cores. -/
local macro "𝐩₅" : term =>
  `(routeFIp₅ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP
    htop tdP toksP tagP dS frP trProgram enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt tabUP ℓUP
    startK
      offK islK coreK islCK inPtK outPtK ρ₀K σ₀K nbK nPK nCK CpK
  repBK dcodeK outLeftBK repOK)
without_info_trees
set_option hygiene false in
/-- The six parts. -/
local macro "𝐏𝐒" : term => `(([𝐩₀, 𝐩₁, 𝐩₂, 𝐩₃, 𝐩₄, 𝐩₅] : List (Program 𝔈𝔓 (FoldDefs r₀) 𝔈𝔓𝔅 (foldDefsBits r₀))))
without_info_trees
set_option hygiene false in
/-- The paired environment of a context. -/
local macro "𝐄" x:term:max : term => `((𝔼𝔓).run $x)
without_info_trees
set_option hygiene false in
/-- The word tables of the route at a context. -/
local macro "𝐰𝐭" : term =>
  `(routeWordTabDefsP X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP
  hpos₀ hMK hWP hrS hrG dfl Kd.segment 𝔽𝟑)
without_info_trees
set_option hygiene false in
/-- The entries of the terms as a program. -/
local macro "𝐞𝐬𝐏" : term => `(termEntriesProgram rangeTP wordP termPbProgram
  (kTermProgram 𝔞𝔯 𝔚 Kd.segment (Lg.append (Ls.append (dirSeg (arity := 𝔞𝔯) nb tokP isTrP dirP c₀)))))
without_info_trees
set_option hygiene false in
/-- The tables of the input terms as a program. -/
local macro "𝐭𝐝𝐏" : term => `(termDefsP (routeWordClasses X M hML hcol hrow)
  (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C))) (Fintype.equivFin 𝔊) okT gsL (slotCodeOf hrS)
  (pairCodeOf hrG) 𝐞𝐬𝐏 (labelsRdsProgram 𝔚 Kd.segment 𝔽𝟑) (restBaseProgram (labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑) [𝐰𝐭] 1)
  (labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑))
without_info_trees
set_option hygiene false in
/-- The entries of the terms at a context. -/
local macro "𝐄𝐒" x:term:max : term => `(termEntries (fun $x => (rangeTP.run $x).length) (fun $x p => wordP.run ($x, p))
  (fun $x p => termPbProgram.run ($x, p)) (fun $x => (kTermProgram 𝔞𝔯 𝔚 Kd.segment
    (Lg.append (Ls.append (dirSeg (arity := 𝔞𝔯) nb tokP isTrP dirP c₀)))).run $x) $x)
without_info_trees
set_option hygiene false in
/-- The lift group of the route. -/
local macro "𝐇𝐕" : term => `(Equiv.Perm (ClassVariant D DL DR C))
without_info_trees
set_option hygiene false in
/-- The untyped letters of the typed datum of the route. -/
local macro "𝐮𝐧" : term => `(routeUntyped X (routeTyping X))
without_info_trees
set_option hygiene false in
/-- The datum letters of the typed letters of the route. -/
local macro "𝐥𝐨𝐓" : term => `((routeTD X (routeTyping X)).lo)
without_info_trees
set_option hygiene false in
/-- The typed letters of the route. -/
local macro "𝐭𝐥" : term => `(routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
without_info_trees
set_option hygiene false in
/-- The start readers of the labels at the route. -/
local macro "𝐒𝐭" : term => `(routeWordLabelStarts X st mk PP)
without_info_trees
set_option hygiene false in
/-- The twists of the word nodes at the route. -/
local macro "𝐓𝐰" : term => `(routeWordTwists X S st)
without_info_trees
set_option hygiene false in
/-- The subgroup of the text at the route. -/
local macro "𝚪" : term => `(routeWordGroup X M st e₀w psw hEw)
without_info_trees
set_option hygiene false in
/-- The twists of the decorations at the route. -/
local macro "𝐤" : term => `(routeWordKappa X S st mk PP)
without_info_trees
set_option hygiene false in
/-- The reading of the starts at a tuple at the route. -/
local macro "𝐝" : term => `(routeWordStarts X 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup hpos₀)
without_info_trees
set_option hygiene false in
/-- The values of the group words at a tuple at the route. -/
local macro "𝐯" : term => `(routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S)
without_info_trees
set_option hygiene false in
/-- The typed program of a context. -/
local macro "𝐏𝐓" x:term:max : term => `(typedDecoProgram 𝔗 (𝐗).letterOf 𝐭𝐥 (PP.run $x))
without_info_trees
set_option hygiene false in
/-- The facts of a word node at the data of the word tables. -/
local macro "𝐓𝐍𝐅" x:term:max p:term:max nd:term:max : term =>
  `(TermNodeFacts (𝐗).letterOf 𝐭𝐥 𝐥𝐨𝐓 (routeSlotTwistR X) 𝐮𝐧 hcount hun 𝔞𝔯 𝐒𝐭
  𝐓𝐰 (fun $x => PP.run $x) 𝚪 (le_refl _) hop 𝐯 𝐝 𝐤 (fun $x => 𝔻ₘ $x) visP tabP $x $p $nd)
without_info_trees
set_option hygiene false in
/-- The typed reading of the word tables at a context. -/
local macro "𝐫𝐝" x:term:max : term =>
  `(fun z => tdReading (𝐝 $x z) 𝐥𝐨𝐓 𝐮𝐧 hcount (fun h => (𝐯 $x z h).left) (PP.run $x) 𝔞 (𝐤 $x))
without_info_trees
set_option hygiene false in
/-- The entries of the terms at a context, the atoms of the tokens read at the reference tuple. -/
local macro "𝐄𝐒𝐮" x:term:max : term => `(termEntries (fun $x => (rangeTP.run $x).length) (fun $x p => wordP.run ($x, p))
  (fun $x p => termPbAt 𝔗 𝐮𝐧 visP tabP lensP $x (z0P.run $x) p) (fun $x => (kTermProgram 𝔞𝔯 𝔚 Kd.segment
    (Lg.append (Ls.append (dirSeg (arity := 𝔞𝔯) nb tokP isTrP dirP c₀)))).run $x) $x)
without_info_trees
set_option hygiene false in
/-- The segment of the root. -/
local macro "𝐑𝐒" : term => `(rootSegment (le_refl _) hqr topP 𝕥 htop dfl)
without_info_trees
set_option hygiene false in
/-- The legs, the last letters and the directions. -/
local macro "𝐅𝐋" : term => `(Lg.append (Ls.append (dirSeg (arity := 𝔞𝔯) nb tokP isTrP dirP c₀)))
without_info_trees
set_option hygiene false in
/-- The third segment in the grouping of the term segment. -/
local macro "𝐅𝐒" : term => `(𝐅𝐋.append (TS.append 𝐑𝐒))
without_info_trees
set_option hygiene false in
/-- The members of the readings at a context, decoded from their labels. -/
local macro "𝐦𝐞𝐦" x:term:max : term => `(memOfLab (routeSlotTwistR X) (pairCodeOf hrG) (labelsLab 𝔚 Kd.segment 𝐅𝐒 $x)
  (labelsRds 𝔚 Kd.segment 𝐅𝐒 $x))
without_info_trees
set_option hygiene false in
/-- The words of the entries of the terms at a context. -/
local macro "𝐖𝐭" x:term:max : term => `(termWordOf (𝐄𝐒𝐮 $x) (𝐏𝐓 $x) (𝐫𝐝 $x) (fun g => g.left)
  (slotOfLab (slotCodeOf hrS) hrc (labelsLab 𝔚 Kd.segment 𝐅𝐒 $x) (labelsRds 𝔚 Kd.segment 𝐅𝐒 $x)) (𝐦𝐞𝐦 $x))
without_info_trees
set_option hygiene false in
set_option quotPrecheck false in
/-- The facts of a word node at the data of the word tables, on the completed domains. -/
local macro "𝐓𝐍𝐅'" x:term:max p:term:max nd:term:max : term =>
  `(TermNodeFacts (𝐗).letterOf 𝐭𝐥 𝐥𝐨𝐓 (routeSlotTwistR X) 𝐮𝐧 hcount hun 𝔞𝔯 𝐒𝐭
  𝐓𝐰 (fun $x => PP.run $x) 𝚪 (le_refl _) hop 𝐯 𝐝 𝐤 (fun $x => domOrTop (𝔻ₘ $x)) visP tabP $x $p $nd)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

variable (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
  (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
    (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X (routeTyping X))))
  (hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c)
  (hrow : ∀ x, M.isLine x → ∀ i b, ∃ c, 0 < M.mult x i b c)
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
    (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X)) (le_refl _)
    (textLabelCode (𝐂.datum 𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL
    carries (isIslandC closeL))

variable (harity : ∀ x, textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X)) (routeCodeLegs X) 𝐗
      (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 (st x) =
    ∑ j, LiftedLetters.textWidth (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X)) (le_refl _)
      (RW x).e₀ (CExpr.selectOf 𝐗 (RW x).ws (RW x).hE) j)

variable {Dm : (x : Input D) → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → Prop}

variable (r₀ : ℕ) (hqr : (routeTDatum X).slotWidth ≤ r₀) (dfl : Fin r₀)
  (KDP : Program (Input D) (List (Fin ((routeTDatum X).letters + 1))) (InputBits D)
    (kindListBits (routeTDatum X).letters))

/-! ### The segment of the island cores -/

variable {Δ Θ : Type} {eΔ : BitEncoding Δ} {eΘ : BitEncoding Θ}
  (Kd : DescLabels (InputBits D) (routeTDatum X).slotWidth r₀ 𝔞𝔯 eΔ eΘ)

/-! ### The third segment -/

variable (Lg Ls TS : LabelSegment (InputBits D) (routeTDatum X).slotWidth r₀ 𝔞𝔯) (nb : ℕ)
  (tokP : Program (Input D) ℕ (InputBits D) NB)
  (isTrP : Program (Input D × ℕ) Bool (prodBitEncoding (InputBits D) NB) BB)
  (dirP : Fin nb → Program ((Input D × ℕ) × List (Fin (routeTDatum X).slotWidth)) (Fin r₀)
    (labelQueryBits (InputBits D) (routeTDatum X).slotWidth) (finBitEncoding r₀)) (c₀ : Fin r₀)

/-! ### The top label of the root -/

variable {lawsE : (𝐂.datum 𝐟 𝐜).Laws} {ME : MoritaLines (𝐂.datum 𝐟 𝐜) lawsE} {hsizeE : ∀ b, 0 < ME.size b}
  {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.Kˣ} (Tb : EvenTables ME hsizeE Λ val) (LB : LedgerOps Λ)
  (Gl : List ℕ)
  (envInP : Program ((Input D) × List (Fin (textLabelCount (routeTDatum X))))
    (((CExpr (𝐂₀.datum 𝐟 𝐜).signature × DecoProgram) × List (Fin (textLabelCount (routeTDatum X)))) ×
      EvenProg.TDBase Tb Gl)
    (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (routeTDatum X)))))
    (EvenProg.envLInBits Tb LB Gl (R₀ := 𝐂₀.datum 𝐟 𝐜) (d := textLabelCount (routeTDatum X))))
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (𝐗.letterOf x).val) {d₀ : ℕ}
  (code₀ : (𝐂₀.datum 𝐟 𝐜).Perms ↪ Fin d₀)

/-! ### The segment of the word tables -/

variable (stP : Program (Input D) MacroState (InputBits D) macroStateBits)
  (cutsP : Program (Input D) (List (ℕ × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding NB NB)))
  {b : ℕ} (NTP : CompileProg.NodeTablePrograms (routeTableSide X).NT b)
  (S : Input D → SharedPositions (𝐂₀.datum 𝐟 𝐜)) (mk : Input D → StartMarks)
  (letterCup : ∀ a : Letter, OExpr (𝐂₀.datum 𝐟 𝐜).signature [] [(𝐗).letterOf a, (𝐗).letterOf (dualLetter a)])
  (PP : Program (Input D) DecoProgram (InputBits D) decoProgramBits)
  (MKP : Program (Input D) (List ((ℕ × ℕ) × ℕ)) (InputBits D)
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (WP : Program (Input D) (List GroupWordNode) (InputBits D) (listBitEncoding EvenProg.gwBits))
  (LNP SFP : Program (Input D) (List Bool) (InputBits D) (listBitEncoding BB))
  (hpos₀ : ∀ a, 0 < (𝐂₀.datum 𝐟 𝐜).readerCount a) (hMK : ∀ x, MKP.run x = (mk x).1)
  (hWP : ∀ x, WP.run x = (S x).words)
  (hrS : Fintype.card (Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a)) ≤ r₀)
  [Fintype 𝔊] (hrG : Fintype.card 𝔊 ≤ r₀)

/-! ### The labels of the fold -/

variable (topP : Program ((Input D) × List (Fin (routeTDatum X).slotWidth)) (𝐂.datum 𝐟 𝐜).Perms
    (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (routeTDatum X).slotWidth))) permsBits)
  (htop : ∀ x (a : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth), topP.run (x, List.ofFn a) = 𝕥 x a)

/-! ### The environment of the fold -/

variable (act_e : Equiv.Perm (ClassVariant D DL DR C) → (𝐂.datum 𝐟 𝐜).Perms → (𝐂.datum 𝐟 𝐜).Perms)

/-! ### The five parts of the further definitions -/

variable (e₀w : Input D → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []) (psw : Input D → List ℕ)
  (hEw : ∀ x, CExpr.expandVars 𝐗 (EvenDatumCore.routeWordsC (routeCutsOf X) (st x)) (𝐞 (st x)) =
    some (⟨[], [], e₀w x⟩, psw x))
  (tdP : Program (Input D) (FoldDefs r₀) (InputBits D) (foldDefsBits r₀))
  {A' : Type} {eA' : BitEncoding A'}
  (toksP : Program 𝔈𝔓 (List A') 𝔈𝔓𝔅 (listBitEncoding eA')) (tagP : Program (𝔈𝔓 × ℕ) ℕ (prodBitEncoding 𝔈𝔓𝔅 NB) NB)
  (dS : ℕ) (frP : Program (𝔈𝔓 × ℕ) (ℕ × ℕ × Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C))
    (prodBitEncoding 𝔈𝔓𝔅 NB) (tokFrameBits (liftBits (Equiv.Perm (ClassVariant D DL DR C)))))
  (trProgram : Program (𝔈𝔓 × ℕ) Bool (prodBitEncoding 𝔈𝔓𝔅 NB) BB) {nP : ℕ} (enc : Fin (nP + 1) → Fin r₀)
  (ℓP : Program (𝔈𝔓 × (ℕ × (ℕ × ℕ))) ℕ (keyInBits 𝔈𝔓𝔅) NB)
  (okvProgram : Program (𝔈𝔓 × ((ℕ × ℕ × Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C)) ×
    (ℕ × ℕ × ℕ))) Bool (okvInBits (liftBits (Equiv.Perm (ClassVariant D DL DR C))) 𝔈𝔓𝔅) BB)
  {Xc : Type} {eX : BitEncoding Xc} (coresP : Program 𝔈𝔓 (List Xc) 𝔈𝔓𝔅 (listBitEncoding eX))
  (sitesP : Program (Xc × 𝔈𝔓) (List (ℕ × Equiv.Perm (ClassVariant D DL DR C) × (ℕ × Bool) × ℕ))
    (prodBitEncoding eX 𝔈𝔓𝔅) (listBitEncoding (stripSiteBits (prodBitEncoding NB BB))))
  {δ : Type} {eδ : BitEncoding δ} (descsP : Program 𝔈𝔓 (List δ) 𝔈𝔓𝔅 (listBitEncoding eδ))
  {Ξ : Type} [DecidableEq Ξ] (eΞ : BitEncoding Ξ) (ξS : Ξ)
  (readLP : Program (Input D) (List (ℕ × ℕ × (Ξ × Option ℕ))) (InputBits D) (listBitEncoding (stripDescBits eΞ)))
  (offAtP yoffP : Program (𝔈𝔓 × ℕ) ℕ (prodBitEncoding 𝔈𝔓𝔅 NB) NB)
  (farP dualP : Program (𝔈𝔓 × (ℕ × ℕ)) ℕ (prodBitEncoding 𝔈𝔓𝔅 (prodBitEncoding NB NB)) NB) (cnt : ℕ)
  (tabUP : Program (((ℕ × Equiv.Perm (ClassVariant D DL DR C) × (ℕ × Bool) × ℕ) × 𝔈𝔓) × (ℕ × Fin (Fintype.card 𝔊))) ℕ
    (prodBitEncoding (prodBitEncoding (stripSiteBits (prodBitEncoding NB BB)) 𝔈𝔓𝔅)
      (prodBitEncoding NB (finBitEncoding (Fintype.card 𝔊)))) NB)
  (ℓUP : Program ((ℕ × Equiv.Perm (ClassVariant D DL DR C) × (ℕ × Bool) × ℕ) × 𝔈𝔓) ℕ
    (prodBitEncoding (stripSiteBits (prodBitEncoding NB BB)) 𝔈𝔓𝔅) NB)
  (startK offK : Program (𝔈𝔓 × ℕ) ℕ (prodBitEncoding 𝔈𝔓𝔅 NB) NB)
  (islK coreK islCK : Program (𝔈𝔓 × ℕ) Bool (prodBitEncoding 𝔈𝔓𝔅 NB) BB)
  (inPtK outPtK : Program (𝔈𝔓 × ℕ) (Equiv.Perm (ClassVariant D DL DR C)) (prodBitEncoding 𝔈𝔓𝔅 NB) (liftBits (Equiv.Perm
    (ClassVariant D DL DR C))))
  (ρ₀K σ₀K : (Equiv.Perm (ClassVariant D DL DR C))) (nbK nPK nCK : ℕ) (CpK : CoreBlockProgs 𝔈𝔓 𝔈𝔓𝔅 (Equiv.Perm
    (ClassVariant D DL DR C)) nbK nPK nCK)
  (repBK : Fin nCK → Fin nbK) (dcodeK : Fin nPK → Fin r₀) (outLeftBK : Fin nPK → Fin nbK) (repOK : Fin nCK → Fin nbK)

/-! ### The tables of the input terms -/

variable (rangeTP : Program (Input D) (List ℕ) (InputBits D) (listBitEncoding NB))
  (wordP : Program (Input D × ℕ) Bool (prodBitEncoding (InputBits D) NB) BB)
  (termPbProgram : Program (Input D × ℕ) (Equiv.Perm (ClassVariant D DL DR C) ×
      List (PreAtom (routeTDatum X) (Equiv.Perm (ClassVariant D DL DR C))) ×
      List (PreAtom (routeTDatum X) (Equiv.Perm (ClassVariant D DL DR C))))
    (prodBitEncoding (InputBits D) NB)
    (prodBitEncoding (liftBits (Equiv.Perm (ClassVariant D DL DR C)))
      (prodBitEncoding (listBitEncoding (preAtomBits (routeTDatum X) (Equiv.Perm (ClassVariant D DL DR C))))
        (listBitEncoding (preAtomBits (routeTDatum X) (Equiv.Perm (ClassVariant D DL DR C)))))))
  (okT : Equiv.Perm (ClassVariant D DL DR C) → Fin M.blocks → Bool) (gsL : List 𝔊)

/-! ### The data of the word tables of the route -/

variable
  (visP : Program ((Input D × List (Fin (routeTDatum X).slotWidth)) × ℕ)
    (𝐇𝐕 × List (Tok (routeTDatum X) × (𝐇𝐕 × 𝐇𝐕)) × List (Tok (routeTDatum X) × (𝐇𝐕 × 𝐇𝐕)))
    (prodBitEncoding (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (routeTDatum X).slotWidth))) NB)
    (prodBitEncoding (liftBits 𝐇𝐕) (prodBitEncoding (aToksBits (routeTDatum X) 𝐇𝐕) (aToksBits (routeTDatum X) 𝐇𝐕))))
  (tabP : Program (Input D) (List (𝐇𝐕 × 𝐇𝐕)) (InputBits D) (liftTableBits 𝐇𝐕))
  (lensP : Program (Input D) (List ℕ) (InputBits D) (listBitEncoding NB))
  (z0P : Program (Input D) (List (Fin (routeTDatum X).slotWidth)) (InputBits D)
    (listBitEncoding (finBitEncoding (routeTDatum X).slotWidth)))
  (memLabProgram : Program (Input D × (((ℕ × Bool) × 𝐇𝐕) × ((routeTDatum X).Perms × 𝐇𝐕))) (Fin r₀)
    (prodBitEncoding (InputBits D) (memDataBits (routeTDatum X) 𝐇𝐕)) (finBitEncoding r₀))
  (dfT : Fin r₀)
  (hcount : ∀ a, (𝐂₀.datum 𝐟 𝐜).readerCount (𝐮𝐧 a) = (routeTDatum X).readerCount a)
  (hun : ∀ b, (routeTDatum X).readerCount b = routeReaders X (𝐮𝐧 b))

set_option maxHeartbeats 3000000
include e₀w psw hEw in
/-- **The tables of the input terms have the facts of the fold after the word tables of the route**
(Lemmas 12.4, 12.5 and 14.36), the reference tuple lying in the domain where the domain has a point
(`hD0`) and the word nodes read only at
inputs whose domain has a point (`hguard`). Where the domain has a point, by `routeFI_tdOf` with the shape
(`termShape_route`), the laws (`termLaws_route`) and the preserved classes (`termTabs_preserved_route`) of the terms
read on the completed domains (`domOrTop`), which contain the reference tuple at every input and are the domain at
this input; where it has none there are no entries of the terms (`termEntriesProgram_run`), so no definitions. -/
theorem routeFI_tdRouteNe (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x)) (hb : 1 ≤ b)
    (hr : ∀ x, rangeTP.run x = List.range (rangeTP.run x).length) (x : Input D)
    (hLN : ∀ i < (PP.run x).length,
      (LNP.run x).getD i false = true ↔ TabNodeLines 𝔗 (𝐗).letterOf (PP.run x) (M := M) i)
    (hSF : ∀ i < (PP.run x).length,
      (SFP.run x).getD i false = true ↔ TabNodeSorts 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) i)
    (hPb : termPbProgram = SymPlGH.Record.Direct.termPbProgram 𝔗 𝐮𝐧 visP z0P tabP lensP)
    (TT : LabelSegment (InputBits D) (routeTDatum X).slotWidth r₀ 𝔞𝔯)
    (hTS : TS = (termSegment 𝔗 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X)) 𝐮𝐧
      hun (slotCodeOf hrS) 𝔞𝔯 rangeTP wordP visP z0P tabP lensP memLabProgram (gsL.map (pairCodeOf hrG)) dfT).append TT)
    (htab : ∀ x z, TabReads 𝔗 𝐮𝐧 (𝐏𝐓 x) ((𝐫𝐝 x) z) (tabP.run x))
    (hlens : ∀ x a, (lensP.run x).getD a 0 = (𝐏𝐓 x).len a)
    (z₀ : (x : Input D) → Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) (hz0 : ∀ x, z0P.run x = List.ofFn (z₀ x))
    (hD0 : ∀ x z, (𝔻ₘ x) z → (𝔻ₘ x) (z₀ x))
    (hguard : ∀ x p, wordP.run (x, p) = true → ∃ z, (𝔻ₘ x) z)
    (hall : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∃ nd : TermNodeData 𝔞𝔯 x, 𝐓𝐍𝐅 x p nd)
    (hmemP : ∀ x d, memLabProgram.run (x, d) =
      memLabOf (𝐗).letterOf 𝐭𝐥 𝐥𝐨𝐓 (routeSlotTwistR X) (𝐒𝐭 x) (𝐓𝐰 x) (PP.run x) (𝚪 x) gsL (pairCodeOf hrG) d)
    (hlineE : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∀ nd : TermNodeData 𝔞𝔯 x,
      𝐓𝐍𝐅 x p nd → ∀ a ∈ nd.E.1 ++ nd.E.2.1, ∀ l, M.isLine ((𝔗).lo l a))
    (hsortE : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∀ nd : TermNodeData 𝔞𝔯 x,
      𝐓𝐍𝐅 x p nd →
        (∀ r ∈ (nd.σin (z₀ x)).refs, TabNodeSorts 𝔗 (𝐗).letterOf (𝐒𝐭 x) (PP.run x) (addrNode 𝐇𝐕 r.1)) ∧
          ∀ r ∈ (nd.σout (z₀ x)).refs, TabNodeSorts 𝔗 (𝐗).letterOf (𝐒𝐭 x) (PP.run x) (addrNode 𝐇𝐕 r.1))
    (hlo : ∀ y l, 𝐥𝐨𝐓 (𝐭𝐥 y l) = (𝔗).lo l ((𝐗).letterOf y))
    (hdual : ∀ y l, 𝐭𝐥 (dualLetter y) ((𝔗).σ ((𝐗).letterOf y) * l) = dualLetter (𝐭𝐥 y l))
    (hmate : ∀ y, (𝔗).σ ((𝐗).letterOf (dualLetter y)) = ((𝔗).σ ((𝐗).letterOf y))⁻¹)
    (hunlo : ∀ l a, 𝐮𝐧 ((𝔗).lo l a) = a)
    (hsd : ∀ y, (routeTDatum X).letterSort (𝐥𝐨𝐓 (dualLetter y)) = (routeTDatum X).letterSort (𝐥𝐨𝐓 y))
    (hrc : ∀ a, 0 < (routeTDatum X).readerCount a) (hgs : ∀ g, g ∈ gsL)
    (hok : ∀ l c, okT l c = true → (𝔗).Reached M l c)
    (hvis : ∀ l c, (𝔗).Reached M l c → ((routeWordClasses X M hML hcol hrow).classOf l c).isSome)
    (hrep : ∀ K', okT ((routeWordClasses X M hML hcol hrow).rep K').1 ((routeWordClasses X M hML hcol hrow).rep K').2 =
      true)
    (hpvΓ : ∀ z h, (𝔻ₘ x) z → 𝐯 x z h ∈ 𝚪 x) (rest : FoldDefs r₀)
    (hDom : PreservesRelation op (𝔻ₘ x))
    (htestR : ∀ (W' : List (Fin (𝐂₀.datum 𝐟 𝐜).letters)) (ρ' : 𝐇𝐕) (c : Fin M.blocks)
      (Kc : Fin (routeWordClasses X M hML hcol hrow).classes), okT ρ' c = true →
      (∀ y ∈ (𝔗).word W' (leftLift (𝔗).σ W' ρ'), M.isLine y) →
      PreservesRelation op fun t : Fin ((𝔗).word W' (leftLift (𝔗).σ W' ρ')).length → Fin (routeTDatum X).slotWidth =>
        ∃ pos, t = posCode (le_refl _) ((𝔗).word W' (leftLift (𝔗).σ W' ρ')) pos ∧
          (M.leftOf (selectedAt ((𝔗).word W' (leftLift (𝔗).σ W' ρ')) pos) c).bind
            ((routeWordClasses X M hML hcol hrow).classOf (leftLift (𝔗).σ W' ρ')) = some Kc)
    (Sc : CouponSignature (𝐂₀.datum 𝐟 𝐜).letters) (hpos : ∀ a, 0 < routeReaders X a)
    (hposN : ∀ p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∃ nd : TermNodeData 𝔞𝔯 x, 𝐓𝐍𝐅 x p nd ∧
      ReadsCombine 𝔗 Sc (routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X)) hpos (le_refl _) op (𝔻ₘ x)
        (fun z => untypeSel (RT := routeTDatum X) (routeReaders X) 𝐮𝐧 hun (DecoSel.den (𝐏𝐓 x) ((𝐫𝐝 x) z) (nd.σin z)))
          nd.E.1
        (leftLift (𝔗).σ nd.E.1 nd.ρ) ∧
      ReadsCombine 𝔗 Sc (routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X)) hpos (le_refl _) op (𝔻ₘ x)
        (fun z => untypeSel (RT := routeTDatum X) (routeReaders X) 𝐮𝐧 hun (DecoSel.den (𝐏𝐓 x) ((𝐫𝐝 x) z) (nd.σout z)))
          nd.E.2.1
        (leftLift (𝔗).σ nd.E.2.1 nd.ρ)) :
    PreFacts op (𝔻ₘ x) (labelsLab 𝔚 Kd.segment 𝔽𝟑 x) (fibreDefs id (labelsRds 𝔚 Kd.segment 𝔽𝟑 x) ++ (𝐰𝐭.run x ++
        (𝐭𝐝𝐏.run x ++ rest)))
      ((fibreDefs id (labelsRds 𝔚 Kd.segment 𝔽𝟑 x)).length + (𝐰𝐭.run x).length) (𝐭𝐝𝐏.run x) := by
  by_cases hne : ∃ z, (𝔻ₘ x) z
  swap
  · have hw0 : ∀ p, wordP.run (x, p) = false := fun p => by
      cases h : wordP.run (x, p) with
      | false => rfl
      | true => exact absurd (hguard x p h) hne
    have hes : 𝐞𝐬𝐏.run x = [] := by
      rw [termEntriesProgram_run (hr := hr)]
      unfold termEntries blocksEntries
      rw [List.flatMap_eq_nil_iff]
      intro p _
      unfold tokenEntries
      split
      · rfl
      · rename_i k hk
        simp [wordTermBlocks, hw0, List.getD_eq_getElem?_getD] at hk
    have hlen : (𝐭𝐝𝐏.run x).length = 0 := by
      rw [termDefsProgram_run, length_termDefs, hes, List.length_nil, Nat.zero_mul]
    exact ⟨fun j h => absurd h (by omega), fun j h => absurd h (by omega), fun j h => absurd h (by omega),
      fun j h => absurd h (by omega)⟩
  have e : domOrTop (𝔻ₘ x) = 𝔻ₘ x := domOrTop_of_ne hne
  have ef : ∀ x p, wordP.run (x, p) = true → domOrTop (𝔻ₘ x) = 𝔻ₘ x := fun x p hw => domOrTop_of_ne (hguard x p hw)
  have fwd : ∀ x p (nd : TermNodeData 𝔞𝔯 x), domOrTop (𝔻ₘ x) = 𝔻ₘ x → 𝐓𝐍𝐅 x p nd → 𝐓𝐍𝐅' x p nd :=
    fun x p nd e' hf => ⟨fun z hz => hf.vis z ((congrFun e' z).mp hz),
      fun z hz => hf.noDupIn z ((congrFun e' z).mp hz), fun z hz => hf.noDupOut z ((congrFun e' z).mp hz),
      fun z hz => hf.letIn z ((congrFun e' z).mp hz), fun z hz => hf.letOut z ((congrFun e' z).mp hz),
      fun zs hzs ho => hf.parIn zs (fun w => (congrFun e' (zs w)).mp (hzs w)) ho,
      fun zs hzs ho => hf.parOut zs (fun w => (congrFun e' (zs w)).mp (hzs w)) ho⟩
  have bwd : ∀ x p (nd : TermNodeData 𝔞𝔯 x), domOrTop (𝔻ₘ x) = 𝔻ₘ x → 𝐓𝐍𝐅' x p nd → 𝐓𝐍𝐅 x p nd :=
    fun x p nd e' hf => ⟨fun z hz => hf.vis z ((congrFun e' z).mpr hz),
      fun z hz => hf.noDupIn z ((congrFun e' z).mpr hz), fun z hz => hf.noDupOut z ((congrFun e' z).mpr hz),
      fun z hz => hf.letIn z ((congrFun e' z).mpr hz), fun z hz => hf.letOut z ((congrFun e' z).mpr hz),
      fun zs hzs ho => hf.parIn zs (fun w => (congrFun e' (zs w)).mpr (hzs w)) ho,
      fun zs hzs ho => hf.parOut zs (fun w => (congrFun e' (zs w)).mpr (hzs w)) ho⟩
  have hD0' : ∀ x, domOrTop (𝔻ₘ x) (z₀ x) := fun x => by
    by_cases h : ∃ z, (𝔻ₘ x) z
    · rw [domOrTop_of_ne h]
      exact hD0 x _ h.choose_spec
    · exact domOrTop_of_not h _
  have hall' : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∃ nd : TermNodeData 𝔞𝔯 x,
      𝐓𝐍𝐅' x p nd := fun x p hp hw => by
    obtain ⟨nd, hf⟩ := hall x p hp hw
    exact ⟨nd, fwd x p nd (ef x p hw) hf⟩
  have hlineE' : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∀ nd : TermNodeData 𝔞𝔯 x,
      𝐓𝐍𝐅' x p nd → ∀ a ∈ nd.E.1 ++ nd.E.2.1, ∀ l, M.isLine ((𝔗).lo l a) :=
    fun x p hp hw nd hf => hlineE x p hp hw nd (bwd x p nd (ef x p hw) hf)
  have hsortE' : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∀ nd : TermNodeData 𝔞𝔯 x,
      𝐓𝐍𝐅' x p nd →
        (∀ r ∈ (nd.σin (z₀ x)).refs, TabNodeSorts 𝔗 (𝐗).letterOf (𝐒𝐭 x) (PP.run x) (addrNode 𝐇𝐕 r.1)) ∧
          ∀ r ∈ (nd.σout (z₀ x)).refs, TabNodeSorts 𝔗 (𝐗).letterOf (𝐒𝐭 x) (PP.run x) (addrNode 𝐇𝐕 r.1) :=
    fun x p hp hw nd hf => hsortE x p hp hw nd (bwd x p nd (ef x p hw) hf)
  have hDom' : PreservesRelation op (domOrTop (𝔻ₘ x)) := by
    rw [e]
    exact hDom
  have hposN' : ∀ p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∃ nd : TermNodeData 𝔞𝔯 x,
      𝐓𝐍𝐅' x p nd ∧
      ReadsCombine 𝔗 Sc (routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X)) hpos (le_refl _) op
        (domOrTop (𝔻ₘ x)) (fun z => untypeSel (RT := routeTDatum X) (routeReaders X) 𝐮𝐧 hun (DecoSel.den (𝐏𝐓 x) ((𝐫𝐝
          x) z) (nd.σin z)))
        nd.E.1 (leftLift (𝔗).σ nd.E.1 nd.ρ) ∧
      ReadsCombine 𝔗 Sc (routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X)) hpos (le_refl _) op
        (domOrTop (𝔻ₘ x)) (fun z => untypeSel (RT := routeTDatum X) (routeReaders X) 𝐮𝐧 hun (DecoSel.den (𝐏𝐓 x) ((𝐫𝐝
          x) z) (nd.σout z)))
        nd.E.2.1 (leftLift (𝔗).σ nd.E.2.1 nd.ρ) := fun p hp hw => by
    obtain ⟨nd, hf, h₁, h₂⟩ := hposN p hp hw
    refine ⟨nd, fwd x p nd e hf, ?_, ?_⟩
    · rw [e]
      exact h₁
    · rw [e]
      exact h₂
  have hshape₀ := termShape_route (RT := routeTDatum X) (T := 𝔗)
      (lo := (𝐗).letterOf) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (hτ := routeSlotTwistR X) (untyped := 𝐮𝐧)
    (hcount := hcount) (hun := hun) (arity := 𝔞𝔯) (st := 𝐒𝐭) (tw := 𝐓𝐰) (P := fun x => PP.run x) (Γ := 𝚪)
    (hq := le_refl _) (hop := hop) (pv := 𝐯) (D₀ := 𝐝) (κ := 𝐤) (𝔻 := fun x => domOrTop (𝔻ₘ x)) (visP := visP)
    (tabP := tabP) (lensP := lensP) (rangeTP := rangeTP) (wordP := wordP) (z0P := z0P) (slotVal := slotCodeOf hrS)
    (memLabProgram := memLabProgram) (dflt := dfT) (htab := htab) (hlens := hlens) (hr := hr) (z₀ := z₀) (hz0 := hz0)
    (hD0 := hD0') (hall := hall') (pairVal := pairCodeOf hrG) (gs := gsL) (W := 𝔚) (K := Kd.segment) (FL := 𝐅𝐋)
    (RS := TT.append 𝐑𝐒) (hmemP := fun x d => by convert hmemP x d using 3) (hlineE := hlineE')
    (hsortE := hsortE') (hlo := hlo) (hdual := hdual)
    (hmate := hmate) (hunlo := hunlo) (x := x)
  have hshape : TermShape (labelsRds 𝔚 Kd.segment 𝐅𝐒 x) (𝐄𝐒𝐮 x) (𝐏𝐓 x).length := by
    rw [hTS]
    simp only [labelsLab_append_assoc_right, labelsRds_append_assoc_right]
    exact hshape₀
  have hlaws : TermLaws (routeWordClasses X M hML hcol hrow) okT (labelsRds 𝔚 Kd.segment 𝐅𝐒 x) (slotCodeOf hrS)
      (pairCodeOf hrG) (𝐄𝐒𝐮 x) (𝐏𝐓 x) (𝐫𝐝 x) (𝔻ₘ x) (tabNodeLift (𝔗).σ (fun y => 𝐮𝐧 (𝐥𝐨𝐓 y)) (𝐏𝐓 x))
      (typedTabOk 𝔗 (𝐗).letterOf (𝐒𝐭 x) (𝐓𝐰 x) (PP.run x) (𝚪 x) ((𝔗).Reached M)) (fun g => g.left) (𝐖𝐭 x) (𝐦𝐞𝐦 x)
      (labelsLab 𝔚 Kd.segment 𝐅𝐒 x)
      (TypedKeyN (T := 𝔗) (lo := (𝐗).letterOf) (st := 𝐒𝐭 x) (P := PP.run x) (M := M)) := by
    rw [hTS]
    simp only [labelsLab_append_assoc_right, labelsRds_append_assoc_right]
    have h := termLaws_route (RT := routeTDatum X) (T := 𝔗)
      (lo := (𝐗).letterOf) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (hτ := routeSlotTwistR X) (untyped := 𝐮𝐧)
      (hcount := hcount) (hun := hun) (arity := 𝔞𝔯) (st := 𝐒𝐭) (tw := 𝐓𝐰) (P := fun x => PP.run x) (Γ := 𝚪)
      (hq := le_refl _) (hop := hop) (pv := 𝐯) (D₀ := 𝐝) (κ := 𝐤) (𝔻 := fun x => domOrTop (𝔻ₘ x)) (visP := visP)
      (tabP := tabP) (lensP := lensP) (rangeTP := rangeTP) (wordP := wordP) (z0P := z0P) (slotVal := slotCodeOf hrS)
      (memLabProgram := memLabProgram) (dflt := dfT) (htab := htab) (hlens := hlens) (hr := hr) (z₀ := z₀) (hz0 := hz0)
      (hD0 := hD0') (hall := hall') (pairVal := pairCodeOf hrG) (gs := gsL) (W := 𝔚) (K := Kd.segment) (FL := 𝐅𝐋)
      (RS := TT.append 𝐑𝐒) (hmemP := fun x d => by convert hmemP x d using 3) (hlineE := hlineE')
      (hsortE := hsortE') (hlo := hlo) (hdual := hdual)
      (hmate := hmate) (hunlo := hunlo) (hsd := hsd) (hgs := fun g => by convert hgs g using 2)
      (hslot := slotCodeOf_injective hrS)
      (hpair := pairCodeOf_injective hrG) (hrc := hrc) (x := x) (VC := routeWordClasses X M hML hcol hrow)
      (reached := (𝔗).Reached M) (ok := okT) (hok := hok) (hvis := hvis) (hrep := hrep)
    simp only [e] at h
    exact h
  have hwt : 𝐰𝐭.run x = 𝔇 x :=
    routeWordTabDefsP_run X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS
      hrG dfl e₀w psw hEw Kd.segment 𝔽𝟑 hst hcutsP hb x hLN hSF
  have hrelT : ∀ i < (𝐏𝐓 x).length, ∀ o l m c K',
      FoldRel (𝔻ₘ x) (fun _ _ => False) (labelsLab 𝔚 Kd.segment 𝔽𝟑 x)
          (fibreDefs id (labelsRds 𝔚 Kd.segment 𝔽𝟑 x) ++ (𝐰𝐭.run x ++ (𝐭𝐝𝐏.run x ++ rest)))
        (tabIdx (routeWordClasses X M hML hcol hrow) (Fintype.equivFin 𝐇𝐕) (Fintype.equivFin 𝔊)
          ((labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑).run x) i o l m c K') = fun z =>
        typedTabOk 𝔗 (𝐗).letterOf (𝐒𝐭 x) (𝐓𝐰 x) (PP.run x) (𝚪 x) ((𝔗).Reached M) i o l m c = true ∧
          wordTab (routeWordClasses X M hML hcol hrow) (𝐏𝐓 x) (𝐫𝐝 x) (𝔻ₘ x)
            (tabNodeLift (𝔗).σ (fun y => 𝐮𝐧 (𝐥𝐨𝐓 y)) (𝐏𝐓 x)) i o l m.left c K' z := by
    intro i hi o l m c K'
    have h := routeWordTabs_rel_tab (X := X) (M := M) (hML := hML) (hcol := hcol) (hrow := hrow) (arity := 𝔞𝔯)
      (stP := stP) (cutsP := cutsP) (NTP := NTP) (KDP := KDP) (S := S) (st := st) (mk := mk) (letterCup := letterCup)
      (PP := PP) (MKP := MKP) (WP := WP) (hpos₀ := hpos₀) (hMK := hMK) (hWP := hWP) (hrS := hrS) (hrG := hrG)
      (dflt := dfl) (e₀ := e₀w) (ps := psw) (hE := hEw) (K := Kd.segment) (F := 𝔽𝟑) (Dom := fun x => 𝔻ₘ x)
      (hst := hst) (hcutsP := hcutsP) (hb := hb) (x := x) (hpvΓ := hpvΓ) (rest := 𝐭𝐝𝐏.run x ++ rest) (hi := hi)
      (o := o) (l := l) (m := m) (c := c) (K' := K')
    rw [hwt, ← List.append_assoc]
    exact h
  have hpres : ∀ u < (𝐄𝐒𝐮 x).length, ∀ c K, okT (termEntry (𝐄𝐒𝐮 x) u).2.1 c = true →
      PreservesRelation op fun z => (𝔻ₘ x) z ∧
        (M.leftOf ((𝐖𝐭 x) u z) c).bind ((routeWordClasses X M hML hcol hrow).classOf (termEntry (𝐄𝐒𝐮 x) u).2.2) =
          some K := by
    rw [hTS]
    simp only [labelsLab_append_assoc_right, labelsRds_append_assoc_right]
    have h := termTabs_preserved_route (RT := routeTDatum X) (T := 𝔗)
      (lo := (𝐗).letterOf) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (hτ := routeSlotTwistR X)
      (untyped := 𝐮𝐧) (hcount := hcount) (hun := hun) (arity := 𝔞𝔯) (st := 𝐒𝐭) (tw := 𝐓𝐰) (P := fun x => PP.run x)
      (Γ := 𝚪) (hq := le_refl _) (hop := hop) (pv := 𝐯) (D₀ := 𝐝) (κ := 𝐤) (𝔻 := fun x => domOrTop (𝔻ₘ x))
      (visP := visP)
      (tabP := tabP) (lensP := lensP) (rangeTP := rangeTP) (wordP := wordP) (z0P := z0P) (slotVal := slotCodeOf hrS)
      (memLabProgram := memLabProgram) (dflt := dfT) (htab := htab) (hlens := hlens) (hr := hr) (z₀ := z₀) (hz0 := hz0)
      (hD0 := hD0') (hall := hall') (pairVal := pairCodeOf hrG) (gs := gsL) (W := 𝔚) (K := Kd.segment) (FL := 𝐅𝐋)
      (RS := TT.append 𝐑𝐒) (hmemP := fun x d => by convert hmemP x d using 3) (hlineE := hlineE')
      (hlo := hlo) (hdual := hdual) (hmate := hmate) (hunlo
        := hunlo)
      (hsd := hsd) (hgs := fun g => by convert hgs g using 2)
      (hslot := slotCodeOf_injective hrS) (hpair := pairCodeOf_injective hrG) (hrc := hrc)
      (x := x) (VC := routeWordClasses X M hML hcol hrow) (ok := okT) (hDom := hDom') (htestR := htestR) (S := Sc)
      (hpos := hpos) (hposN := hposN')
    simp only [e] at h
    exact h
  exact routeFI_tdOf (hst := hst) (hcutsP := hcutsP) (hb := hb) (hr := hr) (x := x) (hLN := hLN) (hSF := hSF)
    (untyped := 𝐮𝐧) (visP := visP) (tabP := tabP) (lensP := lensP) (z0P := z0P) (hPb := hPb) (Wt := 𝐖𝐭 x)
    (lineN := TypedKeyN (T := 𝔗) (lo := (𝐗).letterOf) (st := 𝐒𝐭 x) (P := PP.run x) (M := M)) (rd := 𝐫𝐝 x)
    (llift := tabNodeLift (𝔗).σ (fun y => 𝐮𝐧 (𝐥𝐨𝐓 y)) (𝐏𝐓 x))
    (OkN := typedTabOk 𝔗 (𝐗).letterOf (𝐒𝐭 x) (𝐓𝐰 x) (PP.run x) (𝚪 x) ((𝔗).Reached M)) (mem := 𝐦𝐞𝐦 x)
    (hshape := hshape) (hlaws := hlaws) (hgs := fun g => by convert hgs g using 2)
      (rest := rest) (hrelT := hrelT) (hpres := hpres) (hEw := hEw)

set_option maxHeartbeats 200000

end Route

end SymPlGH.Record.Direct
