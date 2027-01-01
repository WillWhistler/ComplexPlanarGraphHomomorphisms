module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessFIPartsRoute
public import SymPlGH.Even.Direct.WordTabRel
public import SymPlGH.Evaluation.Odd.Record.Row.RowRestDefs
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegsPlace
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegPreFacts
public import SymPlGH.Even.Direct.RouteCore.RouteCoreSegTokens

/-!
# The segments of the island cores in the definitions of the fold at the route

See Lemma 14.36, with Lemmas 12.4 and 12.5, read in the labelled frame of Lemmas 13.25 and 14.37.

The sixth part of the further definitions is the program of the segments of the island cores at its start
(`routeFI_p₅_run`), and it is the segments of the cores visited by the walk of the text when its programs read the
text and the data of the blocks (`routeFI_p₅_coreSegs`, by `coreSegsP_run`). When it gives the segments of the visited
cores placed from its start (`coreSegs`), the segment of the core `i` lies in the definitions of the fold at its index
`placeBase` (`routeFI_corePlace`) and ends inside them (`routeFI_corePlace_le`): the definitions are those before the
sixth part, as many as its start, followed by the sixth part (`routeFI_coreSplit`). When the six parts have the
facts of the fold at their starts, every piece of the definitions names earlier definitions and every fibre an
earlier definition (`routeFI_preRefs`), and they do when the first five parts name earlier definitions only and the
segment of every visited core does at its index (`routeFI_preRefsCores`). The sixth part has the facts of the fold at
its start when the segment of every visited core has them at its index (`routeFI_hcs`).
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
open SymPlGH.Evaluation.Odd.Record.EvenProg (SubAt permsBits LedgerOps WEnvL wenvLBits)
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open scoped NumberField BigOperators

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

/-! ## The domain of a walk is preserved -/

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
/-- The lifted letters of the route on the letters of its untyped datum. -/
local notation "𝔗" => routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀

set_option hygiene false in
/-- The twisted product of the slot permutations of the route by its lifts. -/
local notation "𝔊" => (routeTDatum X).Perms ⋊[actHom (routeSlotTwistR X).act (routeSlotTwistR X).mul]
  Equiv.Perm (ClassVariant D DL DR C)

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
    (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _)
    (textLabelCode (𝐂.datum 𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL
    carries (isIslandC closeL))

set_option hygiene false in
/-- The arity of the record of the text at a context. -/
local notation "𝔞𝔯" => fun x => textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X))
  (RecordCodeLegs.ofSlots (𝐂.datum 𝐟 𝐜) (le_refl _) (routeTD_laws X (routeTyping X))) 𝐗 (EvenDatumCore.routeWordsC
    (routeCutsOf X)) 𝐞 (st x)

variable (harity : ∀ x, textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X)) (routeCodeLegs X) 𝐗
      (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 (st x) =
    ∑ j, LiftedLetters.textWidth (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X)) (le_refl _)
      (RW x).e₀ (CExpr.selectOf 𝐗 (RW x).ws (RW x).hE) j)

set_option hygiene false in
/-- The cast of a context. -/
local notation "𝕔" x => routeCast 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries
  (isIslandC closeL) 𝔞𝔯 RW harity x

set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝔻" x => RouteD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
  (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode (𝐂.datum
    𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL)
  𝔞𝔯 RW harity x

variable {Dm : (x : Input D) → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → Prop}

set_option hygiene false in
/-- The domain of the fold at a context. -/
local notation "𝔻ₘ" x => Dm x

set_option hygiene false in
/-- The top label of the root at a tuple of the record. -/
local notation "𝕥" => fun x a => topCL (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞 (RW x).inProgram (RW x).outP (RW x).c
  (List.ofFn ((RW x).cz ((𝕔 x) a))) 1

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

set_option hygiene false in
/-- The segment of the word tables at the route. -/
local notation "𝔚" => routeWordTabSegment X 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS hrG dfl

/-! ### The labels of the fold -/

variable (topP : Program ((Input D) × List (Fin (routeTDatum X).slotWidth)) (𝐂.datum 𝐟 𝐜).Perms
    (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (routeTDatum X).slotWidth))) permsBits)
  (htop : ∀ x (a : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth), topP.run (x, List.ofFn a) = 𝕥 x a)

set_option hygiene false in
/-- The third segment of the labels with the root. -/
local notation "𝔽𝟑" => routeFIF₃ X M hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl Lg Ls TS nb tokP
  isTrP dirP c₀ topP htop

set_option hygiene false in
/-- The labels of the three segments with the root. -/
local notation "𝕃𝔸𝔹" x:max => labelsLab 𝔚 Kd.segment 𝔽𝟑 x

set_option hygiene false in
/-- The fibres of the readings of the labels of the three segments with the root. -/
local notation "𝔽𝕀𝔹" x:max => fibreDefs id (labelsRds 𝔚 Kd.segment 𝔽𝟑 x)

/-! ### The environment of the fold -/

variable (act_e : Equiv.Perm (ClassVariant D DL DR C) → (𝐂.datum 𝐟 𝐜).Perms → (𝐂.datum 𝐟 𝐜).Perms)

set_option hygiene false in
/-- The environment of the fold at a context, as a program. -/
local notation "𝔼" => routeWalkEnvP Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X)) 𝔗 act_e (InputBits D) envInP 𝐗 letterP letter_run (textLabelCode (routeTDatum X))
  code₀

set_option hygiene false in
/-- The encoding of the environments of the fold. -/
local notation "𝔈𝔅" => wenvLBits Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X))

set_option hygiene false in
/-- The paired environments of the fold. -/
local notation "𝔈𝔓" => (Input D) × WEnvL Tb Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X))

set_option hygiene false in
/-- The encoding of the paired environments of the fold. -/
local notation "𝔈𝔓𝔅" => prodBitEncoding (InputBits D) 𝔈𝔅

set_option hygiene false in
/-- The environment of the fold at a context paired with the context. -/
local notation "𝔼𝔓" => pairEnvProgram (InputBits D) 𝔈𝔅 𝔼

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

set_option hygiene false in
/-- The definitions of the word tables at the route. -/
local notation "𝔇" => routeWordTabsDefs X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀
  hMK hWP hrS hrG dfl e₀w psw hEw Kd.segment 𝔽𝟑

set_option hygiene false in
/-- The program of the word tables of the route on the paired environment. -/
local notation "𝐩₀" => routeFIp₀ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop

set_option hygiene false in
/-- The program of the tables of the input terms on the paired environment. -/
local notation "𝐩₁" => tdP.comp (projectFirst (InputBits D) 𝔈𝔅)

set_option hygiene false in
/-- The program of the supports of the bent strips. -/
local notation "𝐩₂" => routeFIp₂ X M r₀ Tb LB Gl toksP tagP dS frP trProgram

set_option hygiene false in
/-- The number of the fibres of the readings on the paired environment. -/
local notation "𝐋₀" => (labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑).comp (projectFirst (InputBits D) 𝔈𝔅)

set_option hygiene false in
/-- The start of the supports of the bent strips. -/
local notation "𝐛₁" => routeFIb₁ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP

set_option hygiene false in
/-- The program of the ok fibres of the transports. -/
local notation "𝐩₃" => routeFIp₃ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP toksP tagP dS frP
    enc
    ℓP
  okvProgram

set_option hygiene false in
/-- The start of the word tables of the island cores. -/
local notation "𝐛₄" => routeFIb₄ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP toksP tagP dS frP
    trProgram
  enc ℓP okvProgram

set_option hygiene false in
/-- The program of the word tables of the island cores. -/
local notation "𝐩₄" => routeFIp₄ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP toksP tagP dS frP
    trProgram
  enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt tabUP ℓUP

set_option hygiene false in
/-- The start of the segments of the island cores. -/
local notation "𝐛₅" => routeFIb₅ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP
    htop tdP toksP tagP dS frP trProgram enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt tabUP ℓUP

set_option hygiene false in
/-- The segments of the island cores. -/
local notation "𝐩₅" => routeFIp₅ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP
    htop tdP toksP tagP dS frP trProgram enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt tabUP ℓUP
    startK
      offK islK coreK islCK inPtK outPtK ρ₀K σ₀K nbK nPK nCK CpK
  repBK dcodeK outLeftBK repOK

set_option hygiene false in
/-- The six parts. -/
local notation "𝐏𝐒" => ([𝐩₀, 𝐩₁, 𝐩₂, 𝐩₃, 𝐩₄, 𝐩₅] : List (Program 𝔈𝔓 (FoldDefs r₀) 𝔈𝔓𝔅 (foldDefsBits r₀)))

set_option hygiene false in
/-- The paired environment of a context. -/
local notation "𝐄" x:max => (𝔼𝔓).run x

/-- **The sixth part is the program of the segments of the island cores at its start.** -/
theorem routeFI_p₅_run (x : Input D) :
    𝐩₅.run (𝐄 x) = (coreSegsP 𝔈𝔓𝔅 eA' toksP tagP startK offK islK inPtK outPtK coreK ρ₀K σ₀K islCK nbK nPK nCK CpK
      repBK dcodeK outLeftBK repOK).run (𝐄 x, 𝐛₅.run (𝐄 x)) := by
  simp only [routeFIp₅, Program.comp_run, Program.fanout_run, Program.identity_run]

/-- **The sixth part is the segments of the island cores visited by the walk of the text**
(Lemma 14.36; `coreSegsP_run`):
when the token programs read the subterms of the text `c` (`Ht`), the island test reads the island predicate at the
roots of the composites (`hcore`), and at every island core the token programs read its enlarged root and the block
programs the data of its blocks (`hsegC`), the sixth part is the segments of the cores of the walk from `(ρ₀, σ₀)` in
the order of their root tokens, from its start, at the offsets read by the offset program. -/
theorem routeFI_p₅_coreSegs (x : Input D) {nS : ℕ} {Sg : CouponSignature nS}
    (inProgram outP : CExpr Sg → Equiv.Perm (ClassVariant D DL DR C)) (carriesS : Fin Sg.coupons → Bool)
    (island : CExpr Sg → Bool) (localL stripL leafL : ℕ → Bool)
    (lSup : CExpr Sg → ℕ → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D DL DR C) → Fin nbK →
      List (List ℕ))
    (lDir : CExpr Sg → ℕ → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D DL DR C) → Fin nbK →
      Fin nPK → List (List ℕ))
    (lOut : CExpr Sg → ℕ → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D DL DR C) → Fin nbK →
      Fin nCK → List (List ℕ))
    (idIdx : CExpr Sg → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D DL DR C) → Fin nbK →
      Fin nCK → ℕ)
    (locSup : CExpr Sg → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D DL DR C) → ℕ → Fin nbK →
      List (ℕ × Fin nPK))
    (locDir : CExpr Sg → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D DL DR C) → ℕ → Fin nbK →
      Fin nPK → List (ℕ × Fin nPK))
    (wtIdx : CExpr Sg → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D DL DR C) → Fin nbK →
      Fin nCK → ℕ)
    (sLab : CExpr Sg → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D DL DR C) → ℕ → Fin nbK → ℕ)
    (tensPairs : CExpr Sg → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D DL DR C) →
      List (Fin nPK × Fin nPK))
    (tensDir : CExpr Sg → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D DL DR C) → Fin nPK →
      List (Fin nPK × Fin nPK))
    (c : CExpr Sg) (hlen : (toksP.run (𝐄 x)).length = c.tokens.length)
    (Ht : SegTokens tagP startK offK islK inPtK outPtK inProgram outP carriesS island (𝐄 x) c 0 0)
    (hcore : ∀ f g q v, SubAt c 0 0 (.comp f g) q v →
      coreK.run (𝐄 x, EvenProg.rootAt q (.comp f g)) = island (.comp f g))
    (hsegC : ∀ cl U q v, SubAt c 0 0 (.comp cl U) q v → island (.comp cl U) = true →
      SegTokens tagP startK offK islCK inPtK outPtK inProgram outP carriesS (isLeafC leafL) (𝐄 x) U
          (q + cl.tokens.length) (v + nVars cl) ∧
        CpK.Spec offK localL stripL leafL lSup lDir lOut idIdx locSup locDir wtIdx sLab tensPairs tensDir (𝐄 x) U
          (q + cl.tokens.length) (v + nVars cl)) :
    𝐩₅.run (𝐄 x) = coreSegs inProgram outP carriesS (coreWidth nbK nPK nCK) (isLeafC leafL)
      (coreBlkC localL stripL leafL nbK nPK nCK locSup locDir wtIdx repBK sLab dcodeK)
      (coreBlkT localL stripL leafL nbK nPK nCK tensPairs tensDir outLeftBK repOK)
      (coreBlkL localL stripL leafL nbK nPK nCK lSup lDir lOut idIdx) (fun a => offK.run (𝐄 x, a))
      (visitedCores inProgram outP carriesS island c ρ₀K σ₀K) (𝐛₅.run (𝐄 x)) := by
  rw [routeFI_p₅_run]
  exact coreSegsP_run 𝔈𝔓𝔅 eA' toksP tagP startK offK islK inPtK outPtK coreK ρ₀K σ₀K islCK nbK nPK nCK CpK repBK
    dcodeK outLeftBK repOK inProgram outP carriesS island localL stripL leafL lSup lDir lOut idIdx locSup locDir wtIdx sLab
    tensPairs tensDir (𝐄 x) (𝐛₅.run (𝐄 x)) c hlen Ht hcore hsegC

/-- **The sixth part is the segments of the island cores visited by the walk of the text, at the programs of the
environment** (Lemmas 14.36 and 14.37; `routeFI_p₅_coreSegs`): when the token programs of the sixth part
are the programs of the data at the tokens of the environment of the walk at the lifts, read at the pair of the input
and its environment, and the environment is that of the text `c` (`henv`), the token programs read the subterms of
`c` (`routeSegTokens`), the island test reads the island predicate (`walkLayoutL_envL`), and at every island core the
leaf test reads its enlarged root; with the block programs reading the data of the blocks of every island core
(`hspec`), the sixth part is the segments of the cores visited by the walk of `c`. -/
theorem routeFI_p₅_coreSegsEnv (x : Input D) (c : CExpr (𝐂₀.datum 𝐟 𝐜).signature) (P₀ : DecoProgram)
    (b : EvenProg.TDBase Tb Gl) (henv : envInP.run (x, []) = (((c, P₀), []), b))
    (islandTokProgram leafTokP : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
    (isIslandC : CExpr (𝐂₀.datum 𝐟 𝐜).signature → Bool) (hisl : ∀ s, islandTokProgram.run s.tokens = isIslandC s)
    (localL stripL leafL : ℕ → Bool) (hleaf : ∀ s : CExpr (𝐂₀.datum 𝐟 𝐜).signature,
      leafTokP.run s.tokens = isLeafC leafL s)
    (carriesC : Fin (𝐂₀.datum 𝐟 𝐜).signature.coupons → Bool)
    (htoks : ∀ y, (toksP.run y).length = ((EvenProg.elToks Tb LB Gl (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))).run y.2).length)
    (htag : tagP = pairProgProgram (InputBits D) 𝔈𝔅 (EvenProg.tagELP Tb LB Gl (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))))
    (hstart : startK = pairProgProgram (InputBits D) 𝔈𝔅 (EvenProg.startELP Tb LB Gl (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))))
    (hoff : offK = pairProgProgram (InputBits D) 𝔈𝔅 (EvenProg.envOffProgram Tb LB Gl (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X))))
    (hislK : islK = pairProgProgram (InputBits D) 𝔈𝔅 (routeIslOccP (Tb := Tb) (LB := LB) (Gl := Gl) (R₀ := 𝐂₀.datum 𝐟 𝐜)
      (H := Equiv.Perm
      (ClassVariant D DL DR C)) (d := textLabelCount (routeTDatum X)) islandTokProgram carriesC))
    (hcoreK : coreK = pairProgProgram (InputBits D) 𝔈𝔅 (EvenProg.islELP Tb LB Gl (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) islandTokProgram))
    (hislCK : islCK = pairProgProgram (InputBits D) 𝔈𝔅 (routeIslOccP (Tb := Tb) (LB := LB) (Gl := Gl) (R₀ := 𝐂₀.datum 𝐟 𝐜)
      (H := Equiv.Perm
      (ClassVariant D DL DR C)) (d := textLabelCount (routeTDatum X)) leafTokP carriesC))
    (hinPt : inPtK = pairProgProgram (InputBits D) 𝔈𝔅 (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)))))
    (houtPt : outPtK = pairProgProgram (InputBits D) 𝔈𝔅 (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)))))
    (lSup : CExpr (𝐂₀.datum 𝐟 𝐜).signature → ℕ → ℕ → Equiv.Perm (ClassVariant D DL DR C) →
      Equiv.Perm (ClassVariant D DL DR C) → Fin nbK → List (List ℕ))
    (lDir : CExpr (𝐂₀.datum 𝐟 𝐜).signature → ℕ → ℕ → Equiv.Perm (ClassVariant D DL DR C) →
      Equiv.Perm (ClassVariant D DL DR C) → Fin nbK → Fin nPK → List (List ℕ))
    (lOut : CExpr (𝐂₀.datum 𝐟 𝐜).signature → ℕ → ℕ → Equiv.Perm (ClassVariant D DL DR C) →
      Equiv.Perm (ClassVariant D DL DR C) → Fin nbK → Fin nCK → List (List ℕ))
    (idIdx : CExpr (𝐂₀.datum 𝐟 𝐜).signature → ℕ → Equiv.Perm (ClassVariant D DL DR C) →
      Equiv.Perm (ClassVariant D DL DR C) → Fin nbK → Fin nCK → ℕ)
    (locSup : CExpr (𝐂₀.datum 𝐟 𝐜).signature → ℕ → Equiv.Perm (ClassVariant D DL DR C) →
      Equiv.Perm (ClassVariant D DL DR C) → ℕ → Fin nbK → List (ℕ × Fin nPK))
    (locDir : CExpr (𝐂₀.datum 𝐟 𝐜).signature → ℕ → Equiv.Perm (ClassVariant D DL DR C) →
      Equiv.Perm (ClassVariant D DL DR C) → ℕ → Fin nbK → Fin nPK → List (ℕ × Fin nPK))
    (wtIdx : CExpr (𝐂₀.datum 𝐟 𝐜).signature → ℕ → Equiv.Perm (ClassVariant D DL DR C) →
      Equiv.Perm (ClassVariant D DL DR C) → Fin nbK → Fin nCK → ℕ)
    (sLab : CExpr (𝐂₀.datum 𝐟 𝐜).signature → ℕ → Equiv.Perm (ClassVariant D DL DR C) →
      Equiv.Perm (ClassVariant D DL DR C) → ℕ → Fin nbK → ℕ)
    (tensPairs : CExpr (𝐂₀.datum 𝐟 𝐜).signature → ℕ → Equiv.Perm (ClassVariant D DL DR C) →
      Equiv.Perm (ClassVariant D DL DR C) → List (Fin nPK × Fin nPK))
    (tensDir : CExpr (𝐂₀.datum 𝐟 𝐜).signature → ℕ → Equiv.Perm (ClassVariant D DL DR C) →
      Equiv.Perm (ClassVariant D DL DR C) → Fin nPK → List (Fin nPK × Fin nPK))
    (hspec : ∀ cl U q v, SubAt c 0 0 (.comp cl U) q v → isIslandC (.comp cl U) = true →
      CpK.Spec offK localL stripL leafL lSup lDir lOut idIdx locSup locDir wtIdx sLab tensPairs tensDir (𝐄 x) U
        (q + cl.tokens.length) (v + nVars cl)) :
    𝐩₅.run (𝐄 x) = coreSegs (EvenProg.inPC 𝔗 𝐗 (eraseDecorated P₀)) (EvenProg.outPC 𝔗 𝐗 (eraseDecorated P₀))
      carriesC (coreWidth nbK nPK nCK) (isLeafC leafL)
      (coreBlkC localL stripL leafL nbK nPK nCK locSup locDir wtIdx repBK sLab dcodeK)
      (coreBlkT localL stripL leafL nbK nPK nCK tensPairs tensDir outLeftBK repOK)
      (coreBlkL localL stripL leafL nbK nPK nCK lSup lDir lOut idIdx) (fun a => offK.run (𝐄 x, a))
      (visitedCores (EvenProg.inPC 𝔗 𝐗 (eraseDecorated P₀)) (EvenProg.outPC 𝔗 𝐗 (eraseDecorated P₀)) carriesC
        isIslandC c ρ₀K σ₀K) (𝐛₅.run (𝐄 x)) := by
  have he : (EvenProg.envLP Tb LB Gl 𝔗 𝐗 letterP letter_run (textLabelCode (routeTDatum X)) act_e code₀).run
      (((c, P₀), []), b) = (𝔼).run x := (routeWalkEnvProgram_run Tb LB Gl _ _ _ 𝔗 act_e (InputBits D) envInP 𝐗 letterP
        letter_run (textLabelCode (routeTDatum X)) code₀ x c P₀ b henv).symm
  have hE : 𝐄 x = (x, (𝔼).run x) := pairEnvProgram_run (InputBits D) 𝔈𝔅 𝔼 x
  refine routeFI_p₅_coreSegs (x := x) (inProgram := EvenProg.inPC 𝔗 𝐗 (eraseDecorated P₀))
    (outP := EvenProg.outPC 𝔗 𝐗 (eraseDecorated P₀)) (carriesS := carriesC) (island := isIslandC)
    (localL := localL)
    (stripL := stripL) (leafL := leafL) (lSup := lSup) (lDir := lDir) (lOut := lOut) (idIdx := idIdx)
    (locSup := locSup) (locDir := locDir) (wtIdx := wtIdx) (sLab := sLab) (tensPairs := tensPairs)
    (tensDir := tensDir) (c := c) (hlen := ?_) (Ht := ?_) (hcore := ?_)
    (hsegC := fun cl U q v h hI => ⟨?_, hspec cl U q v h hI⟩) ..
  · rw [htoks, hE]
    exact SymPlGH.Record.Direct.routeTok_len he
  · subst htag hstart hoff hislK hinPt houtPt
    rw [hE]
    exact SymPlGH.Record.Direct.routeSegTokens he islandTokProgram isIslandC hisl carriesC SubAt.refl
  · intro f g q v h
    subst hcoreK
    rw [hE, pairProgProgram_run]
    have h₁ := (EvenProg.walkLayoutL_envL (T := Tb) (LB := LB) (Gl := Gl) (TL := 𝔗) (X := 𝐗) (letterP := letterP)
      (letter_run := letter_run) (code := textLabelCode (routeTDatum X)) (act := act_e) (code₀ := code₀) c P₀ [] b
      carriesC isIslandC islandTokProgram hisl).island_comp f g q v h
    rw [he] at h₁
    exact h₁
  · subst htag hstart hoff hislCK hinPt houtPt
    rw [hE]
    exact SymPlGH.Record.Direct.routeSegTokens he leafTokP (isLeafC leafL) hleaf carriesC (SubAt.compR h)

variable {nS : ℕ} {Sg : CouponSignature nS} (inPS outPS : CExpr Sg → Equiv.Perm (ClassVariant D DL DR C))
  (carriesS : Fin Sg.coupons → Bool) (W : ℕ) (islS : CExpr Sg → Bool)
  (blkC blkT : CExpr Sg → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D DL DR C) → ℕ → ℕ →
    FoldDefs r₀)
  (blkL : CExpr Sg → ℕ → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D DL DR C) → FoldDefs r₀)
  (offFn : Input D → ℕ → ℕ)
  (hlenC : ∀ c off ρ s bf bg, (blkC c off ρ s bf bg).length = W)
  (hlenT : ∀ c off ρ s bf bg, (blkT c off ρ s bf bg).length = W)
  (hlenL : ∀ c t off ρ s, (blkL c t off ρ s).length = W)
  (cores : Input D → List (ℕ × CExpr Sg × ℕ × Equiv.Perm (ClassVariant D DL DR C)))
  (hseg : ∀ x, 𝐩₅.run (𝐄 x) = coreSegs inPS outPS carriesS W islS blkC blkT blkL (offFn x) (cores x) (𝐛₅.run (𝐄 x)))

end Route

end SymPlGH.Record.Direct
