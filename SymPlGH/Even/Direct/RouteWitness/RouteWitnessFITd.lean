module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessFIParts
public import SymPlGH.Even.Direct.TermSegment
public import SymPlGH.Even.Direct.WordTabSegment
public import SymPlGH.Evaluation.Odd.Record.ReadingFibres
public import SymPlGH.Util.WithoutInfoTrees

/-!
# The tables of the input terms at the route from the shape and the laws of the terms

See Lemmas 14.36 and 14.37, with Lemma 12.4, read in the labelled frame of Lemmas 13.25 and 14.37.

The tables of the input terms of the fold of the support at a walk of the route (`routeFI_td`) have the facts of the
fold after the fibres of the readings and the word tables of the typed program when the entries of the terms have the
shape of a term (`TermShape`) and the laws of a term (`TermLaws`), read by the labels of the three segments in the
grouping of the term segment (the legs, the last letters and the directions, then the terms with the root), the word
tables of the fold are the tables of their keys, and the classes of the entries are preserved. The program of the atoms
of the tokens is `termPbProgram`, which computes the atoms at the reference tuple (`termPbProgram_run`), so the entries of the
terms are those read at the reference tuple; the two groupings of the third segment have the same readings and labels
(`labelsRds_regroup`, `labelsLab_regroup`); the fibres of the readings are placed first (`foldRel_append_of_lt`), the
tables of the terms after the word tables (`exists_getElem_append_mid`), and the relations of the fold at the keys of
the entries are their tables (`termDefs_rel`): `routeFI_tdOf`.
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
local notation "𝐂" => (routeTD X (routeTyping X))
without_info_trees
set_option hygiene false in
/-- The untyped core of the route. -/
local notation "𝐂₀" => (routeDatumAt X (routeTyping X))
without_info_trees
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => (rangeSection (routeLetters X).K)
without_info_trees
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => (starRingEnd (routeLetters X).K.K)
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
local notation "𝔞" => (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
without_info_trees
set_option hygiene false in
/-- The reorders of the slots of the copies of the route. -/
local notation "𝔱𝔰" => (copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
without_info_trees
set_option hygiene false in
/-- The lifted letters of the route on the letters of its untyped datum. -/
local notation "𝔗" => (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
without_info_trees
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
local notation "𝕔" x => (routeCast 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries
  (isIslandC closeL) 𝔞𝔯 RW harity x)
without_info_trees
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝔻" x => (RouteD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
  (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode (𝐂.datum
    𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL)
  𝔞𝔯 RW harity x)

variable {Dm : (x : Input D) → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → Prop}

without_info_trees
set_option hygiene false in
/-- The domain of the fold at a context. -/
local notation "𝔻ₘ" x => (Dm x)

without_info_trees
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

without_info_trees
set_option hygiene false in
/-- The segment of the word tables at the route. -/
local notation "𝔚" => (routeWordTabSegment X 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS hrG dfl)

/-! ### The labels of the fold -/

variable (topP : Program ((Input D) × List (Fin (routeTDatum X).slotWidth)) (𝐂.datum 𝐟 𝐜).Perms
    (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (routeTDatum X).slotWidth))) permsBits)
  (htop : ∀ x (a : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth), topP.run (x, List.ofFn a) = 𝕥 x a)

without_info_trees
set_option hygiene false in
/-- The third segment of the labels with the root. -/
local notation "𝔽𝟑" => (routeFIF₃ X M hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl Lg Ls TS nb tokP
  isTrP dirP c₀ topP htop)

without_info_trees
set_option hygiene false in
/-- The labels of the three segments with the root. -/
local notation "𝕃𝔸𝔹" x:max => (labelsLab 𝔚 Kd.segment 𝔽𝟑 x)

without_info_trees
set_option hygiene false in
/-- The fibres of the readings of the labels of the three segments with the root. -/
local notation "𝔽𝕀𝔹" x:max => (fibreDefs id (labelsRds 𝔚 Kd.segment 𝔽𝟑 x))

/-! ### The environment of the fold -/

variable (act_e : Equiv.Perm (ClassVariant D DL DR C) → (𝐂.datum 𝐟 𝐜).Perms → (𝐂.datum 𝐟 𝐜).Perms)

without_info_trees
set_option hygiene false in
/-- The environment of the fold at a context, as a program. -/
local notation "𝔼" => (routeWalkEnvP Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X)) 𝔗 act_e (InputBits D) envInP 𝐗 letterP letter_run (textLabelCode (routeTDatum X))
  code₀)

without_info_trees
set_option hygiene false in
/-- The encoding of the environments of the fold. -/
local notation "𝔈𝔅" => (wenvLBits Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X)))

without_info_trees
set_option hygiene false in
/-- The paired environments of the fold. -/
local notation "𝔈𝔓" => (Input D) × WEnvL Tb Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X))

without_info_trees
set_option hygiene false in
/-- The encoding of the paired environments of the fold. -/
local notation "𝔈𝔓𝔅" => (prodBitEncoding (InputBits D) 𝔈𝔅)

without_info_trees
set_option hygiene false in
/-- The environment of the fold at a context paired with the context. -/
local notation "𝔼𝔓" => (pairEnvProgram (InputBits D) 𝔈𝔅 𝔼)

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

without_info_trees
set_option hygiene false in
/-- The definitions of the word tables at the route. -/
local notation "𝔇" => (routeWordTabsDefs X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀
  hMK hWP hrS hrG dfl e₀w psw hEw Kd.segment 𝔽𝟑)

without_info_trees
set_option hygiene false in
/-- The program of the word tables of the route on the paired environment. -/
local notation "𝐩₀" => (routeFIp₀ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop)

without_info_trees
set_option hygiene false in
/-- The program of the tables of the input terms on the paired environment. -/
local notation "𝐩₁" => (tdP.comp (projectFirst (InputBits D) 𝔈𝔅))

without_info_trees
set_option hygiene false in
/-- The program of the supports of the bent strips. -/
local notation "𝐩₂" => (routeFIp₂ X M r₀ Tb LB Gl toksP tagP dS frP trProgram)

without_info_trees
set_option hygiene false in
/-- The number of the fibres of the readings on the paired environment. -/
local notation "𝐋₀" => (labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑).comp (projectFirst (InputBits D) 𝔈𝔅)

without_info_trees
set_option hygiene false in
/-- The start of the supports of the bent strips. -/
local notation "𝐛₁" => (routeFIb₁ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP)

without_info_trees
set_option hygiene false in
/-- The program of the ok fibres of the transports. -/
local notation "𝐩₃" => (routeFIp₃ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP toksP tagP dS frP
    enc
    ℓP
  okvProgram)

without_info_trees
set_option hygiene false in
/-- The start of the word tables of the island cores. -/
local notation "𝐛₄" => (routeFIb₄ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP toksP tagP dS frP
    trProgram
  enc ℓP okvProgram)

without_info_trees
set_option hygiene false in
/-- The program of the word tables of the island cores. -/
local notation "𝐩₄" => (routeFIp₄ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP toksP tagP dS frP
    trProgram
  enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt tabUP ℓUP)

without_info_trees
set_option hygiene false in
/-- The start of the segments of the island cores. -/
local notation "𝐛₅" => (routeFIb₅ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP
    htop tdP toksP tagP dS frP trProgram enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt tabUP ℓUP)

without_info_trees
set_option hygiene false in
/-- The segments of the island cores. -/
local notation "𝐩₅" => (routeFIp₅ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP
    htop tdP toksP tagP dS frP trProgram enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt tabUP ℓUP
    startK
      offK islK coreK islCK inPtK outPtK ρ₀K σ₀K nbK nPK nCK CpK
  repBK dcodeK outLeftBK repOK)

without_info_trees
set_option hygiene false in
/-- The six parts. -/
local notation "𝐏𝐒" => ([𝐩₀, 𝐩₁, 𝐩₂, 𝐩₃, 𝐩₄, 𝐩₅] : List (Program 𝔈𝔓 (FoldDefs r₀) 𝔈𝔓𝔅 (foldDefsBits r₀)))

without_info_trees
set_option hygiene false in
/-- The paired environment of a context. -/
local notation "𝐄" x:max => (𝔼𝔓).run x

/-! ### The tables of the input terms -/

without_info_trees
set_option hygiene false in
/-- The word tables of the route at a context. -/
local notation "𝐰𝐭" => (routeWordTabDefsP X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP
  hpos₀ hMK hWP hrS hrG dfl Kd.segment 𝔽𝟑)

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

without_info_trees
set_option hygiene false in
/-- The entries of the terms as a program. -/
local notation "𝐞𝐬𝐏" => (termEntriesProgram rangeTP wordP termPbProgram
  (kTermProgram 𝔞𝔯 𝔚 Kd.segment (Lg.append (Ls.append (dirSeg (arity := 𝔞𝔯) nb tokP isTrP dirP c₀)))))

without_info_trees
set_option hygiene false in
/-- The tables of the input terms as a program. -/
local notation "𝐭𝐝𝐏" => (termDefsP (routeWordClasses X M hML hcol hrow)
  (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C))) (Fintype.equivFin 𝔊) okT gsL (slotCodeOf hrS)
  (pairCodeOf hrG) 𝐞𝐬𝐏 (labelsRdsProgram 𝔚 Kd.segment 𝔽𝟑) (restBaseProgram (labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑) [𝐰𝐭] 1)
  (labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑))

without_info_trees
set_option hygiene false in
/-- The entries of the terms at a context. -/
local notation "𝐄𝐒" x:max => (termEntries (fun x => (rangeTP.run x).length) (fun x p => wordP.run (x, p))
  (fun x p => termPbProgram.run (x, p)) (fun x => (kTermProgram 𝔞𝔯 𝔚 Kd.segment
    (Lg.append (Ls.append (dirSeg (arity := 𝔞𝔯) nb tokP isTrP dirP c₀)))).run x) x)
/-! ### The entries and the labels in the grouping of the term segment -/

variable (untyped : Fin (routeTDatum X).letters → Fin (𝐂₀.datum 𝐟 𝐜).letters)
  (visP : Program ((Input D × List (Fin (routeTDatum X).slotWidth)) × ℕ)
    (Equiv.Perm (ClassVariant D DL DR C) ×
      List (Tok (routeTDatum X) × (Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C))) ×
      List (Tok (routeTDatum X) × (Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C))))
    (prodBitEncoding (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (routeTDatum X).slotWidth))) NB)
    (prodBitEncoding (liftBits (Equiv.Perm (ClassVariant D DL DR C)))
      (prodBitEncoding (aToksBits (routeTDatum X) (Equiv.Perm (ClassVariant D DL DR C)))
        (aToksBits (routeTDatum X) (Equiv.Perm (ClassVariant D DL DR C))))))
  (tabP : Program (Input D) (List (Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C)))
    (InputBits D) (liftTableBits (Equiv.Perm (ClassVariant D DL DR C))))
  (lensP : Program (Input D) (List ℕ) (InputBits D) (listBitEncoding NB))
  (z0P : Program (Input D) (List (Fin (routeTDatum X).slotWidth)) (InputBits D)
    (listBitEncoding (finBitEncoding (routeTDatum X).slotWidth)))

without_info_trees
set_option hygiene false in
/-- The entries of the terms at a context, the atoms of the tokens read at the reference tuple. -/
local notation "𝐄𝐒𝐭" x:max => (termEntries (fun x => (rangeTP.run x).length) (fun x p => wordP.run (x, p))
  (fun x p => termPbAt 𝔗 untyped visP tabP lensP x (z0P.run x) p) (fun x => (kTermProgram 𝔞𝔯 𝔚 Kd.segment
    (Lg.append (Ls.append (dirSeg (arity := 𝔞𝔯) nb tokP isTrP dirP c₀)))).run x) x)

without_info_trees
set_option hygiene false in
/-- The segment of the root. -/
local notation "𝐑𝐒" => (rootSegment (le_refl _) hqr topP 𝕥 htop dfl)

without_info_trees
set_option hygiene false in
/-- The third segment in the grouping of the term segment: the legs, the last letters and the directions, then the
terms with the root. -/
local notation "𝐅𝐒" => (Lg.append (Ls.append (dirSeg (arity := 𝔞𝔯) nb tokP isTrP dirP c₀))).append (TS.append 𝐑𝐒)

without_info_trees
set_option hygiene false in
/-- The typed program of a context. -/
local notation "𝐏𝐓" x:max => (typedDecoProgram 𝔗 (𝐗).letterOf
  (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)) (PP.run x))

include e₀w psw hEw in
/-- **The tables of the input terms have the facts of the fold after the word tables of the route**
(Lemmas 12.4, 12.5 and 14.36; `routeFI_td`): when the program of the atoms of the tokens is
`termPbProgram`, the entries of the terms read at the
reference tuple have the shape (`hshape`, from `termShape_route`) and the laws (`hlaws`, from `termLaws_route`) of a
term in the grouping of the term segment, the relations of the fold at the word tables are the tables of their keys
(`hrelT`, from `routeWordTabs_rel_tab`) and the classes of the entries are preserved (`hpres`, from
`routeTermTabs_preserved`); the relations at the keys of the entries are their tables (`termDefs_rel`). -/
theorem routeFI_tdOf (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x)) (hb : 1 ≤ b)
    (hr : ∀ x, rangeTP.run x = List.range (rangeTP.run x).length) (x : Input D)
    (hLN : ∀ i < (PP.run x).length,
      (LNP.run x).getD i false = true ↔ TabNodeLines 𝔗 (𝐗).letterOf (PP.run x) (M := M) i)
    (hSF : ∀ i < (PP.run x).length,
      (SFP.run x).getD i false = true ↔ TabNodeSorts 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) i)
    (hPb : termPbProgram = SymPlGH.Record.Direct.termPbProgram 𝔗 untyped visP z0P tabP lensP)
    (Wt : ℕ → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → SelWord (routeTDatum X)) (lineN : ℕ → Prop)
    (rd : (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → DecoReading (routeTDatum X))
    (llift : ℕ → Bool → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D DL DR C))
    (OkN : ℕ → Bool → Equiv.Perm (ClassVariant D DL DR C) → 𝔊 → Fin M.blocks → Bool)
    (mem : ℕ → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → 𝔊)
    (hshape : TermShape (labelsRds 𝔚 Kd.segment 𝐅𝐒 x) (𝐄𝐒𝐭 x) (𝐏𝐓 x).length)
    (hlaws : TermLaws (routeWordClasses X M hML hcol hrow) okT (labelsRds 𝔚 Kd.segment 𝐅𝐒 x) (slotCodeOf hrS)
      (pairCodeOf hrG) (𝐄𝐒𝐭 x) (𝐏𝐓 x) rd (𝔻ₘ x) llift OkN (fun g => g.left) Wt mem (labelsLab 𝔚 Kd.segment 𝐅𝐒 x)
      lineN)
    (hgs : ∀ g, g ∈ gsL) (rest : FoldDefs r₀)
    (hrelT : ∀ i < (𝐏𝐓 x).length, ∀ o l m c K',
      FoldRel (𝔻ₘ x) (fun _ _ => False) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (𝐰𝐭.run x ++ (𝐭𝐝𝐏.run x ++ rest)))
        (tabIdx (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
          (Fintype.equivFin 𝔊) ((labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑).run x) i o l m c K') = fun z =>
        OkN i o l m c = true ∧ wordTab (routeWordClasses X M hML hcol hrow) (𝐏𝐓 x) rd (𝔻ₘ x) llift i o l m.left c K' z)
    (hpres : ∀ u < (𝐄𝐒𝐭 x).length, ∀ c K, okT (termEntry (𝐄𝐒𝐭 x) u).2.1 c = true →
      PreservesRelation op fun z => (𝔻ₘ x) z ∧
        (M.leftOf (Wt u z) c).bind ((routeWordClasses X M hML hcol hrow).classOf (termEntry (𝐄𝐒𝐭 x) u).2.2) =
          some K) :
    PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (𝐰𝐭.run x ++ (𝐭𝐝𝐏.run x ++ rest)))
      ((𝔽𝕀𝔹 x).length + (𝐰𝐭.run x).length) (𝐭𝐝𝐏.run x) := by
  have hES : 𝐄𝐒 x = 𝐄𝐒𝐭 x := by
    rw [hPb]
    simp only [termPbProgram_run]
  have hRds : labelsRds 𝔚 Kd.segment 𝔽𝟑 = labelsRds 𝔚 Kd.segment 𝐅𝐒 :=
    labelsRds_regroup 𝔚 Kd.segment Lg Ls (dirSeg (arity := 𝔞𝔯) nb tokP isTrP dirP c₀) TS 𝐑𝐒
  have hLab : labelsLab 𝔚 Kd.segment 𝔽𝟑 = labelsLab 𝔚 Kd.segment 𝐅𝐒 :=
    labelsLab_regroup 𝔚 Kd.segment Lg Ls (dirSeg (arity := 𝔞𝔯) nb tokP isTrP dirP c₀) TS 𝐑𝐒
  have hshape' : TermShape (labelsRds 𝔚 Kd.segment 𝔽𝟑 x) (𝐄𝐒 x) (𝐏𝐓 x).length := by
    rw [hES, hRds]
    exact hshape
  have hlaws' : TermLaws (routeWordClasses X M hML hcol hrow) okT (labelsRds 𝔚 Kd.segment 𝔽𝟑 x) (slotCodeOf hrS)
      (pairCodeOf hrG) (𝐄𝐒 x) (𝐏𝐓 x) rd (𝔻ₘ x) llift OkN (fun g => g.left) Wt mem (𝕃𝔸𝔹 x) lineN := by
    rw [hES, hRds, hLab]
    exact hlaws
  have hB : (restBaseProgram (labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑) [𝐰𝐭] 1).run x = (𝔽𝕀𝔹 x).length + (𝐰𝐭.run x).length := by
    rw [restBaseProgram_run, ← length_fibreDefs_labels]
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil]
  have hwt : 𝐰𝐭.run x = 𝔇 x :=
    routeWordTabDefsP_run X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS
      hrG dfl e₀w psw hEw Kd.segment 𝔽𝟑 hst hcutsP hb x hLN hSF
  have hes : (𝐞𝐬𝐏).run x = 𝐄𝐒 x :=
    termEntriesProgram_run rangeTP wordP termPbProgram _ hr x
  have e : (𝐭𝐝𝐏).run x = termDefs (routeWordClasses X M hML hcol hrow)
      (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C))) (Fintype.equivFin 𝔊)
      ((labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑).run x) ((𝔽𝕀𝔹 x).length + (𝐰𝐭.run x).length) okT
      (labelsRds 𝔚 Kd.segment 𝔽𝟑 x) gsL (slotCodeOf hrS) (pairCodeOf hrG) (𝐄𝐒 x) := by
    rw [termDefsProgram_run, hes, hB, labelsRdsProgram_run]
  have hL0 : (labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑).run x + (𝐏𝐓 x).length *
      tabWidth (routeWordClasses X M hML hcol hrow) (Fintype.card (Equiv.Perm (ClassVariant D DL DR C)))
        (Fintype.card 𝔊) ≤ (𝔽𝕀𝔹 x).length + (𝐰𝐭.run x).length := by
    rw [hwt, ← length_fibreDefs_labels]
    simp only [routeWordTabsDefs, wordTabsDefs, length_tabDefs]
    exact le_refl _
  have hrel : ∀ u < (𝐄𝐒 x).length, ∀ c K,
      FoldRel (𝔻ₘ x) (fun _ _ => False) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (𝐰𝐭.run x ++ (𝐭𝐝𝐏.run x ++ rest)))
        (termIdx (routeWordClasses X M hML hcol hrow) ((𝔽𝕀𝔹 x).length + (𝐰𝐭.run x).length) u c K) =
      termTab (routeWordClasses X M hML hcol hrow) okT (𝐄𝐒 x) (𝔻ₘ x) Wt lineN u c K := by
    rw [e, ← List.append_assoc]
    refine termDefs_rel (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
      (Fintype.equivFin 𝔊) ((labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑).run x) ((𝔽𝕀𝔹 x).length + (𝐰𝐭.run x).length) okT
      (labelsRds 𝔚 Kd.segment 𝔽𝟑 x) gsL (slotCodeOf hrS) (pairCodeOf hrG) (𝐄𝐒 x) (𝐏𝐓 x).length (𝐏𝐓 x) rd (𝔻ₘ x)
      llift OkN (fun g => g.left) Wt mem (𝕃𝔸𝔹 x) lineN (Nat.le_add_right _ _) hL0 hshape' hlaws' hgs
      (slotCodeOf_injective hrS) (pairCodeOf_injective hrG) ?_ ?_ ?_
    · exact exists_getElem_append_mid (𝔽𝕀𝔹 x ++ 𝐰𝐭.run x) _ rest (List.length_append ..)
    · intro j hj
      rw [List.append_assoc]
      exact foldRel_append_of_lt (𝔻ₘ x) _ _ _ _ hj
    · intro i hi o l m c K'
      have h := hrelT i hi o l m c K'
      rw [e, ← List.append_assoc] at h
      exact h
  have hpres' : ∀ u < (𝐄𝐒 x).length, ∀ c K, okT (termEntry (𝐄𝐒 x) u).2.1 c = true → TermLine (𝐄𝐒 x) lineN u →
      PreservesRelation op fun z => (𝔻ₘ x) z ∧
        (M.leftOf (Wt u z) c).bind ((routeWordClasses X M hML hcol hrow).classOf (termEntry (𝐄𝐒 x) u).2.2) =
          some K := by
    rw [hES]
    exact fun u hu c K hok _ => hpres u hu c K hok
  exact routeFI_td (hst := hst) (hcutsP := hcutsP) (hb := hb) (hr := hr) (x := x) (hLN := hLN) (hSF := hSF)
    (Wt := Wt) (lineN := lineN) (hshape := hshape') (rest := rest) (hrel := hrel) (hpres := hpres') (hEw := hEw)

end Route

end SymPlGH.Record.Direct
