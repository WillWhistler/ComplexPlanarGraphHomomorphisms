module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessFIPartsBelow
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessFIPartsRoute
public import SymPlGH.Evaluation.Odd.Record.Row.RowLeafGate

/-! The direction labels and ok fibres are needed on the carried tuples only.
The earlier-reference conclusion does not depend on which tuple domain justified a segment. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000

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

/-! ## The domain of a walk is preserved -/

section Route

attribute [local instance] Classical.propDecidable

without_info_trees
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

without_info_trees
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

without_info_trees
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

without_info_trees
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

without_info_trees
variable (r₀ : ℕ) (hqr : (routeTDatum X).slotWidth ≤ r₀) (dfl : Fin r₀)
  (KDP : Program (Input D) (List (Fin ((routeTDatum X).letters + 1))) (InputBits D)
    (kindListBits (routeTDatum X).letters))

/-! ### The segment of the island cores -/

without_info_trees
variable {Δ Θ : Type} {eΔ : BitEncoding Δ} {eΘ : BitEncoding Θ}
  (Kd : DescLabels (InputBits D) (routeTDatum X).slotWidth r₀ 𝔞𝔯 eΔ eΘ)

/-! ### The third segment -/

without_info_trees
variable (Lg Ls TS : LabelSegment (InputBits D) (routeTDatum X).slotWidth r₀ 𝔞𝔯) (nb : ℕ)
  (tokP : Program (Input D) ℕ (InputBits D) NB)
  (isTrP : Program (Input D × ℕ) Bool (prodBitEncoding (InputBits D) NB) BB)
  (dirP : Fin nb → Program ((Input D × ℕ) × List (Fin (routeTDatum X).slotWidth)) (Fin r₀)
    (labelQueryBits (InputBits D) (routeTDatum X).slotWidth) (finBitEncoding r₀)) (c₀ : Fin r₀)

/-! ### The top label of the root -/

without_info_trees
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

without_info_trees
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

without_info_trees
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

without_info_trees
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

without_info_trees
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
/-- The program of the word tables of the island cores at their keys. -/
local notation "𝐩₄w" => (routeFIp₄w X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl
  KDP Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP toksP tagP dS frP
    trProgram
  enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt)

without_info_trees
set_option hygiene false in
/-- The unions of the fibres of the top labels at the left outer identities. -/
local notation "𝐩₄ᵤ" => (routeFIp₄ᵤ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl
  KDP Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP toksP tagP dS frP
    trProgram
  enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt tabUP ℓUP)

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

without_info_trees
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

without_info_trees
set_option hygiene false in
/-- The places of the readings of the letters of a key at a context. -/
local notation "𝔰" x:max => fun t k o => posS ξS (fun t => yoffP.run (𝐄 x, t)) (fun t => offAtP.run (𝐄 x, t))
  (fun t k => farP.run (𝐄 x, (t, k))) (fun t k => dualP.run (𝐄 x, (t, k))) (readLP.run x) t k o

without_info_trees
set_option hygiene false in
/-- The keys of the word tables of the island cores at a context. -/
local notation "𝐤𝐬" x:max => (coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)

without_info_trees
set_option hygiene false in
/-- The parts between the word tables of the route and those of the island cores. -/
local notation "𝐒𝐝" x:max => (𝐩₁.run (𝐄 x) ++ (𝐩₂.run (𝐄 x) ++ 𝐩₃.run (𝐄 x)))

without_info_trees
set_option hygiene false in
/-- The lift group of the route. -/
local notation "𝐇𝐕" => (Equiv.Perm (ClassVariant D DL DR C))

without_info_trees
set_option hygiene false in
/-- The untyped letters of the typed datum of the route. -/
local notation "𝐮𝐧" => (routeUntyped X (routeTyping X))

without_info_trees
set_option hygiene false in
/-- The datum letters of the typed letters of the route. -/
local notation "𝐥𝐨𝐓" => (routeTD X (routeTyping X)).lo

without_info_trees
set_option hygiene false in
/-- The typed letters of the route. -/
local notation "𝐭𝐥" => (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))

without_info_trees
set_option hygiene false in
/-- The start readers of the labels at the route. -/
local notation "𝐒𝐭" => (routeWordLabelStarts X st mk PP)

without_info_trees
set_option hygiene false in
/-- The twists of the word nodes at the route. -/
local notation "𝐓𝐰" => (routeWordTwists X S st)

without_info_trees
set_option hygiene false in
/-- The subgroup of the text at the route. -/
local notation "𝚪" => (routeWordGroup X M st e₀w psw hEw)

without_info_trees
set_option hygiene false in
/-- The twists of the decorations at the route. -/
local notation "𝐤" => (routeWordKappa X S st mk PP)

without_info_trees
set_option hygiene false in
/-- The reading of the starts at a tuple at the route. -/
local notation "𝐝" => (routeWordStarts X 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup hpos₀)

without_info_trees
set_option hygiene false in
/-- The values of the group words at a tuple at the route. -/
local notation "𝐯" => (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S)

without_info_trees
set_option hygiene false in
/-- The typed program of a context. -/
local notation "𝐏𝐓" x:max => (typedDecoProgram 𝔗 (𝐗).letterOf 𝐭𝐥 (PP.run x))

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

without_info_trees
set_option hygiene false in
/-- The facts of a word node at the data of the word tables. -/
local notation "𝐓𝐍𝐅" x:max p:max nd:max => (TermNodeFacts (𝐗).letterOf 𝐭𝐥 𝐥𝐨𝐓 (routeSlotTwistR X) 𝐮𝐧 hcount hun 𝔞𝔯 𝐒𝐭
  𝐓𝐰 (fun x => PP.run x) 𝚪 (le_refl _) hop 𝐯 𝐝 𝐤 (fun x => 𝔻ₘ x) visP tabP x p nd)

without_info_trees
set_option hygiene false in
/-- The typed reading of the word tables at a context. -/
local notation "𝐫𝐝" x:max => fun z => tdReading (𝐝 x z) 𝐥𝐨𝐓 𝐮𝐧 hcount (fun h => (𝐯 x z h).left) (PP.run x) 𝔞 (𝐤 x)

without_info_trees
set_option maxHeartbeats 4000000 in
/-- **The fibres of the readings and the first five parts of the further definitions name earlier definitions only**
(Lemmas 12.4, 12.5 and 14.36): the facts of the fold at the five parts (`routeFI_part₀` to `routeFI_part₄`, as in
`routeFI_hpartsOfGated`) give their references, and the fibres of the readings name earlier fibres
(`foldRefsAt_fibreDefs`). -/
theorem routeFI_hAGated (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x)) (hb : 1 ≤ b)
    (hDm : ∀ x, PreservesRelation op (Dm x))
    (htd : ∀ x (rest : FoldDefs r₀), PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x)
      (𝔽𝕀𝔹 x ++ ((routeWordTabDefsP X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP hpos₀ hMK
        hWP hrS hrG dfl Kd.segment 𝔽𝟑).run x ++ (tdP.run x ++ rest)))
      ((𝔽𝕀𝔹 x).length + ((routeWordTabDefsP X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP
        hpos₀ hMK hWP hrS hrG dfl Kd.segment 𝔽𝟑).run x).length) (tdP.run x))
    (x : Input D)
    (hpvΓ : ∀ z h, (𝔻ₘ x) z → routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z h ∈ routeWordGroup X M st e₀w psw hEw x)
    (Hc : TypedCouponsOf (routeTD X (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X)))
    (hmal : SymPlGH.IsMalTsev op)
    (hop' : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (hΓc : ∀ g ∈ routeWordGroup X M st e₀w psw hEw x, hop.Commutes (pairList (routeSlotTwistR X) (le_refl _) g,
      pairList (routeSlotTwistR X) (le_refl _) g, pairList (routeSlotTwistR X) (le_refl _) g,
      pairList (routeSlotTwistR X) (le_refl _) g))
    (hword : ∀ h (z₁ z₂ z₃ : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth), (𝔻ₘ x) z₁ → (𝔻ₘ x) z₂ → (𝔻ₘ x) z₃ →
      hop.Commutes (pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₁ h),
        pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₂ h),
        pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₃ h),
        pairList (routeSlotTwistR X) (le_refl _)
          (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x (fun i => op (z₁ i) (z₂ i) (z₃ i)) h)))
    (hstart : StartsCombine (le_refl _) op (𝔻ₘ x) (routeWordStarts X 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup hpos₀ x)
      fun lab => (routeTDatum X).letterSort ((𝔗).lo (routeWordLabelStarts X st mk PP x lab).1
        (routeWordLabelStarts X st mk PP x lab).2))
    (hLN : ∀ i < (PP.run x).length,
      (LNP.run x).getD i false = true ↔ TabNodeLines 𝔗 (𝐗).letterOf (PP.run x) (M := M) i)
    (hSF : ∀ i < (PP.run x).length,
      (SFP.run x).getD i false = true ↔ TabNodeSorts 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) i)
    (hm : ∀ a ∈ (coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x), a.2.2.2 ≤ (descsP.run (𝐄 x)).length)
    (hjb : ∀ a ∈ (coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x), a.2.2.1.1 < (PP.run x).length)
    (hbF : ∀ i (hi : i < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)).length),
      ∀ k < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))[i].2.2.2, ∀ j < cnt,
        coreWtBF 𝔚 Kd x (𝔰 x) false ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))[i] k + j <
            𝐛₄.run (𝐄 x) ∧
          coreWtBF 𝔚 Kd x (𝔰 x) true ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))[i] k + j <
            𝐛₄.run (𝐄 x))
    (hclEq : ∀ i (hi : i < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)).length),
      ∀ k < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))[i].2.2.2,
        PreservesRelation op (FoldRel (𝔻ₘ x) (fun _ _ => False) (𝕃𝔸𝔹 x)
          (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))
          (𝐛₄.run (𝐄 x) + i * coreWtWidth (descsP.run (𝐄 x)).length (M.blocks * (routeWordClasses X M hML hcol
            hrow).classes) +
            k)))    (dir : ℕ → ℕ → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → Fin (nP + 1))
    (Dgated : (x : Input D) → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → Prop)
    (hdir : ∀ t ∈ (trToksProgram toksP tagP).run (𝐄 x), trProgram.run (𝐄 x, t) = true → ∀ (col : Fin M.blocks) z, (Dgated x) z →
      (dir t col z ≠ Fin.last _ ↔ (𝔗).Reached M (frP.run (𝐄 x, t)).2.2.1 col))
    (henc : Function.Injective enc)
    (hlabD : ∀ t ∈ (trToksProgram toksP tagP).run (𝐄 x), ∀ col < M.blocks, ∀ a < dS, ∀ z, (Dgated x) z →
      trProgram.run (𝐄 x, t) = true → dir t col z ≠ Fin.last _ → (𝕃𝔸𝔹 x) (ℓP.run (𝐄 x, (t, (col, a)))) z = enc (dir t col z))
    (hpresD : ∀ t ∈ (trToksProgram toksP tagP).run (𝐄 x), ∀ col < M.blocks, trProgram.run (𝐄 x, t) = true →
      PreservesRelation op (fun z => (Dgated x) z ∧ dir t col z ≠ Fin.last _))
    (hcongD : ∀ t ∈ (trToksProgram toksP tagP).run (𝐄 x), ∀ col < M.blocks, trProgram.run (𝐄 x, t) = true →
      LabelCongruence op (fun z => (Dgated x) z ∧ dir t col z ≠ Fin.last _) (dir t col))
    (hu : PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))
      (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length) (𝐩₄ᵤ.run (𝐄 x))) :
    FoldRefsAt 0 (𝔽𝕀𝔹 x ++ (𝐩₀.run (𝐄 x) ++ (𝐩₁.run (𝐄 x) ++ (𝐩₂.run (𝐄 x) ++ (𝐩₃.run (𝐄 x) ++ 𝐩₄.run (𝐄 x)))))) := by
  have h₀ : PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x)) (𝔽𝕀𝔹 x).length (𝐩₀.run (𝐄 x)) :=
    routeFI_part₀ (startK := startK) (offK := offK) (islK := islK) (coreK := coreK) (islCK := islCK) (inPtK :=
      inPtK) (outPtK := outPtK) (ρ₀K := ρ₀K) (σ₀K := σ₀K) (nbK := nbK) (nPK := nPK) (nCK := nCK) (CpK := CpK) (repBK
      := repBK) (dcodeK := dcodeK) (outLeftBK := outLeftBK) (repOK := repOK) (X := X) (hML := hML) (hcol := hcol)
      (hrow := hrow) (hqr := hqr) (dfl := dfl) (Kd := Kd) (Lg := Lg) (Ls := Ls) (TS := TS) (nb := nb) (tokP := tokP)
      (isTrP := isTrP) (dirP := dirP) (c₀ := c₀) (MKP := MKP) (WP := WP) (hMK := hMK) (hWP := hWP) (hrS := hrS) (hrG
      := hrG) (topP := topP) (htop := htop) (Tb := Tb) (LB := LB) (Gl := Gl) (envInP := envInP) (letterP := letterP)
      (letter_run := letter_run) (code₀ := code₀) (act_e := act_e) (toksP := toksP) (tagP := tagP) (dS := dS) (frP :=
      frP) (trProgram := trProgram) (enc := enc) (ℓP := ℓP) (okvProgram := okvProgram) (coresP := coresP) (sitesP := sitesP) (descsP :=
      descsP) (eΞ := eΞ) (ξS := ξS) (readLP := readLP) (offAtP := offAtP) (yoffP := yoffP) (farP := farP) (dualP :=
      dualP) (cnt := cnt) (tabUP := tabUP) (ℓUP := ℓUP) (LNP := LNP) (SFP := SFP) (tdP := tdP) (hst := hst)
      (hcutsP := hcutsP) (hb := hb) (x := x)
      (hLN := hLN) (hSF := hSF) (htabs := fun rest => routeFI_tabs (hDm := hDm) (X := X) (hML := hML) (hcol := hcol)
      (hrow := hrow)
      (hqr := hqr) (dfl := dfl) (Kd := Kd) (Lg := Lg) (Ls := Ls) (TS := TS) (nb := nb) (tokP := tokP) (isTrP := isTrP)
      (dirP := dirP) (c₀ := c₀) (MKP := MKP) (WP := WP) (hMK := hMK) (hWP := hWP) (hrS := hrS) (hrG := hrG) (topP :=
      topP) (htop := htop) (hst := hst) (hcutsP := hcutsP) (hb := hb) (x := x) (hpvΓ := hpvΓ) (Hc := Hc) (hmal :=
      hmal) (hop' := hop') (hΓc := hΓc) (hword := hword) (hstart := hstart) (rest := rest))
  have h₁ : PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x))
        ((𝔽𝕀𝔹 x).length + (𝐩₀.run (𝐄 x)).length) (𝐩₁.run (𝐄 x)) :=
    routeFI_part₁ (startK := startK) (offK := offK) (islK := islK) (coreK := coreK) (islCK := islCK) (inPtK :=
      inPtK) (outPtK := outPtK) (ρ₀K := ρ₀K) (σ₀K := σ₀K) (nbK := nbK) (nPK := nPK) (nCK := nCK) (CpK := CpK) (repBK
      := repBK) (dcodeK := dcodeK) (outLeftBK := outLeftBK) (repOK := repOK) (X := X) (Tb := Tb) (LB := LB) (Gl := Gl)
      (envInP := envInP) (letterP := letterP) (letter_run := letter_run) (code₀ := code₀) (act_e := act_e) (toksP :=
      toksP) (tagP := tagP) (dS := dS) (frP := frP) (trProgram := trProgram) (enc := enc) (ℓP := ℓP) (okvProgram := okvProgram) (coresP :=
      coresP) (sitesP := sitesP) (descsP := descsP) (eΞ := eΞ) (ξS := ξS) (readLP := readLP) (offAtP := offAtP) (yoffP
      := yoffP) (farP := farP) (dualP := dualP) (cnt := cnt) (tabUP := tabUP) (ℓUP := ℓUP) (htd := htd) (x := x)
  have h₂ : PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x))
        ((𝔽𝕀𝔹 x).length + ((𝐩₀.run (𝐄 x)).length + (𝐩₁.run (𝐄 x)).length)) (𝐩₂.run (𝐄 x)) :=
    routeFI_part₂ (hDm := hDm) (startK := startK) (offK := offK) (islK := islK) (coreK := coreK)
      (islCK := islCK) (inPtK :=
      inPtK) (outPtK := outPtK) (ρ₀K := ρ₀K) (σ₀K := σ₀K) (nbK := nbK) (nPK := nPK) (nCK := nCK) (CpK := CpK) (repBK
      := repBK) (dcodeK := dcodeK) (outLeftBK := outLeftBK) (repOK := repOK) (KDP := KDP) (stP := stP) (cutsP :=
      cutsP) (NTP := NTP) (letterCup := letterCup) (PP := PP) (hpos₀ := hpos₀) (X := X) (hML := hML) (hcol := hcol)
      (hrow := hrow) (hqr := hqr) (dfl := dfl) (Kd := Kd) (Lg := Lg) (Ls := Ls) (TS := TS) (nb := nb) (tokP := tokP)
      (isTrP := isTrP) (dirP := dirP) (c₀ := c₀) (MKP := MKP) (WP := WP) (hMK := hMK) (hWP := hWP) (hrS := hrS) (hrG
      := hrG) (topP := topP) (htop := htop) (Tb := Tb) (LB := LB) (Gl := Gl) (envInP := envInP) (letterP := letterP)
      (letter_run := letter_run) (code₀ := code₀) (act_e := act_e) (toksP := toksP) (tagP := tagP) (dS := dS) (frP :=
      frP) (trProgram := trProgram) (enc := enc) (ℓP := ℓP) (okvProgram := okvProgram) (coresP := coresP) (sitesP := sitesP) (descsP :=
      descsP) (eΞ := eΞ) (ξS := ξS) (readLP := readLP) (offAtP := offAtP) (yoffP := yoffP) (farP := farP) (dualP :=
      dualP) (cnt := cnt) (tabUP := tabUP) (ℓUP := ℓUP) (LNP := LNP) (SFP := SFP) (tdP := tdP) (x := x)
  have h₃ : PreFacts op (Dgated x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x))
        ((𝔽𝕀𝔹 x).length + ((𝐩₀.run (𝐄 x)).length + ((𝐩₁.run (𝐄 x)).length + (𝐩₂.run (𝐄 x)).length)))
        (𝐩₃.run (𝐄 x)) :=
    routeFI_part₃ (Dm := Dgated) (startK := startK) (offK := offK) (islK := islK) (coreK := coreK) (islCK := islCK)
        (inPtK :=
      inPtK) (outPtK := outPtK) (ρ₀K := ρ₀K) (σ₀K := σ₀K) (nbK := nbK) (nPK := nPK) (nCK := nCK) (CpK := CpK) (repBK
      := repBK) (dcodeK := dcodeK) (outLeftBK := outLeftBK) (repOK := repOK) (X := X) (hML := hML) (hcol := hcol)
      (hrow := hrow) (LNP := LNP) (SFP := SFP) (tdP := tdP) (okvProgram := okvProgram) (coresP := coresP) (sitesP := sitesP)
      (descsP := descsP) (eΞ := eΞ) (ξS := ξS) (readLP := readLP) (offAtP := offAtP) (yoffP := yoffP) (farP := farP)
      (dualP := dualP) (cnt := cnt) (tabUP := tabUP) (ℓUP := ℓUP) (x := x) (dir := dir) (hdir := hdir) (henc := henc)
      (hlabD := hlabD) (hpresD :=
      hpresD) (hcongD := hcongD)
  have h₄ : PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x))
        ((𝔽𝕀𝔹 x).length + ((𝐩₀.run (𝐄 x)).length + ((𝐩₁.run (𝐄 x)).length + ((𝐩₂.run (𝐄 x)).length +
          (𝐩₃.run (𝐄 x)).length)))) (𝐩₄.run (𝐄 x)) :=
    routeFI_part₄ (startK := startK) (offK := offK) (islK := islK) (coreK := coreK) (islCK := islCK) (inPtK :=
      inPtK) (outPtK := outPtK) (ρ₀K := ρ₀K) (σ₀K := σ₀K) (nbK := nbK) (nPK := nPK) (nCK := nCK) (CpK := CpK) (repBK
      := repBK) (dcodeK := dcodeK) (outLeftBK := outLeftBK) (repOK := repOK) (X := X) (hML := hML) (hcol := hcol)
      (hrow := hrow) (hqr := hqr) (dfl := dfl) (Kd := Kd) (Lg := Lg) (Ls := Ls) (TS := TS) (nb := nb) (tokP := tokP)
      (isTrP := isTrP) (dirP := dirP) (c₀ := c₀) (MKP := MKP) (WP := WP) (hMK := hMK) (hWP := hWP) (hrS := hrS) (hrG
      := hrG) (topP := topP) (htop := htop) (Tb := Tb) (LB := LB) (Gl := Gl) (envInP := envInP) (letterP := letterP)
      (letter_run := letter_run) (code₀ := code₀) (act_e := act_e) (toksP := toksP) (tagP := tagP) (dS := dS) (frP :=
      frP) (trProgram := trProgram) (enc := enc) (ℓP := ℓP) (okvProgram := okvProgram) (coresP := coresP) (sitesP := sitesP) (descsP :=
      descsP) (eΞ := eΞ) (ξS := ξS) (readLP := readLP) (offAtP := offAtP) (yoffP := yoffP) (farP := farP) (dualP :=
      dualP) (cnt := cnt) (tabUP := tabUP) (ℓUP := ℓUP) (LNP := LNP) (SFP := SFP) (tdP := tdP) (hst := hst)
      (hcutsP := hcutsP) (hb := hb) (x := x)
      (hLN := hLN) (hSF := hSF) (hcw := routeFI_hcw (hDm := hDm) (startK := startK) (offK := offK) (islK := islK)
      (coreK := coreK)
      (islCK := islCK) (inPtK := inPtK) (outPtK := outPtK) (ρ₀K := ρ₀K) (σ₀K := σ₀K) (nbK := nbK) (nPK := nPK) (nCK :=
      nCK) (CpK := CpK) (repBK := repBK) (dcodeK := dcodeK) (outLeftBK := outLeftBK) (repOK := repOK) (X := X) (hML :=
      hML) (hcol := hcol) (hrow := hrow) (hqr := hqr) (dfl := dfl) (Kd := Kd) (Lg := Lg) (Ls := Ls) (TS := TS) (nb :=
      nb) (tokP := tokP) (isTrP := isTrP) (dirP := dirP) (c₀ := c₀) (MKP := MKP) (WP := WP) (hMK := hMK) (hWP := hWP)
      (hrS := hrS) (hrG := hrG) (topP := topP) (htop := htop) (Tb := Tb) (LB := LB) (Gl := Gl) (envInP := envInP)
      (letterP := letterP) (letter_run := letter_run) (code₀ := code₀) (act_e := act_e) (toksP := toksP) (tagP := tagP)
      (dS := dS) (frP := frP) (trProgram := trProgram) (enc := enc) (ℓP := ℓP) (okvProgram := okvProgram) (coresP := coresP) (sitesP :=
      sitesP) (descsP := descsP) (eΞ := eΞ) (ξS := ξS) (readLP := readLP) (offAtP := offAtP) (yoffP := yoffP) (farP :=
      farP) (dualP := dualP) (cnt := cnt) (tabUP := tabUP) (ℓUP := ℓUP) (LNP := LNP) (SFP := SFP) (tdP := tdP)
      (hst := hst) (hcutsP := hcutsP) (hb
      := hb) (x := x) (hpvΓ := hpvΓ) (Hc := Hc) (hmal := hmal) (hop' := hop') (hΓc := hΓc) (hword := hword) (hstart :=
      hstart) (hLN := hLN) (hSF := hSF) (hm := hm) (hjb := hjb) (hbF := hbF) (hclEq := hclEq)
      (hu := hu))
  exact foldRefsAt_five (𝔽𝕀𝔹 x) (𝐩₀.run (𝐄 x)) (𝐩₁.run (𝐄 x)) (𝐩₂.run (𝐄 x)) (𝐩₃.run (𝐄 x)) (𝐩₄.run (𝐄 x))
    (foldRefsAt_fibreDefs id _) h₀.fold_refs_at h₁.fold_refs_at h₂.fold_refs_at h₃.fold_refs_at h₄.fold_refs_at



without_info_trees
set_option maxHeartbeats 4000000 in
/-- **The fibres of the readings and the first five parts of the further definitions name earlier definitions only, at
every input** (Lemmas 12.4, 12.5 and 14.36): `routeFI_hAGated` with the tables of the input terms of
`routeFI_tdRouteNe` and
the
directions of the bent strips at their columns, as in `routeFI_hpartsRouteGated`. -/
theorem routeFI_hARouteGated (hst : ∀ x, stP.run x = st x)
    (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b)
    (hr : ∀ x, rangeTP.run x = List.range (rangeTP.run x).length)
    (hLN : ∀ x, ∀ i < (PP.run x).length,
      (LNP.run x).getD i false = true ↔ TabNodeLines 𝔗 (𝐗).letterOf (PP.run x) (M := M) i)
    (hSF : ∀ x, ∀ i < (PP.run x).length,
      (SFP.run x).getD i false = true ↔ TabNodeSorts 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) i)
    (htdP : tdP = 𝐭𝐝𝐏)
    (hPb : termPbProgram = SymPlGH.Record.Direct.termPbProgram 𝔗 𝐮𝐧 visP z0P tabP lensP)
    (TT : LabelSegment (InputBits D) (routeTDatum X).slotWidth r₀ 𝔞𝔯)
    (hTS : TS = (termSegment 𝔗 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 hun
      (slotCodeOf hrS) 𝔞𝔯 rangeTP wordP visP z0P tabP lensP memLabProgram (gsL.map (pairCodeOf hrG)) dfT).append TT)
    (htab : ∀ x z, TabReads 𝔗 𝐮𝐧 (𝐏𝐓 x) ((𝐫𝐝 x) z) (tabP.run x))
    (hlens : ∀ x a, (lensP.run x).getD a 0 = (𝐏𝐓 x).len a)
    (z₀ : (x : Input D) → Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth)
    (hz0 : ∀ x, z0P.run x = List.ofFn (z₀ x))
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
    (hrc : ∀ a, 0 < (routeTDatum X).readerCount a)
    (hgs : ∀ g, g ∈ gsL)
    (hok : ∀ l c, okT l c = true → (𝔗).Reached M l c)
    (hvis : ∀ l c, (𝔗).Reached M l c → ((routeWordClasses X M hML hcol hrow).classOf l c).isSome)
    (hrep : ∀ K', okT ((routeWordClasses X M hML hcol hrow).rep K').1 ((routeWordClasses X M hML hcol hrow).rep K').2 =
      true)
    (hpvΓ : ∀ x, ∀ z h, (𝔻ₘ x) z → 𝐯 x z h ∈ 𝚪 x)
    (hDom : ∀ x, PreservesRelation op (𝔻ₘ x))
    (htestR : ∀ (W' : List (Fin (𝐂₀.datum 𝐟 𝐜).letters)) (ρ' : 𝐇𝐕) (c : Fin M.blocks)
      (Kc : Fin (routeWordClasses X M hML hcol hrow).classes), okT ρ' c = true →
      (∀ y ∈ (𝔗).word W' (leftLift (𝔗).σ W' ρ'), M.isLine y) →
      PreservesRelation op fun t : Fin ((𝔗).word W' (leftLift (𝔗).σ W' ρ')).length → Fin (routeTDatum X).slotWidth =>
        ∃ pos, t = posCode (le_refl _) ((𝔗).word W' (leftLift (𝔗).σ W' ρ')) pos ∧
          (M.leftOf (selectedAt ((𝔗).word W' (leftLift (𝔗).σ W' ρ')) pos) c).bind
            ((routeWordClasses X M hML hcol hrow).classOf (leftLift (𝔗).σ W' ρ')) = some Kc)
    (Sc : CouponSignature (𝐂₀.datum 𝐟 𝐜).letters)
    (hpos : ∀ a, 0 < routeReaders X a)
    (hposN : ∀ x, ∀ p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∃ nd : TermNodeData 𝔞𝔯 x, 𝐓𝐍𝐅 x p nd ∧
      ReadsCombine 𝔗 Sc (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) hpos (le_refl _) op (𝔻ₘ x)
        (fun z => untypeSel (RT := routeTDatum X) (routeReaders X) 𝐮𝐧 hun (DecoSel.den (𝐏𝐓 x) ((𝐫𝐝 x) z) (nd.σin z)))
          nd.E.1
        (leftLift (𝔗).σ nd.E.1 nd.ρ) ∧
      ReadsCombine 𝔗 Sc (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) hpos (le_refl _) op (𝔻ₘ x)
        (fun z => untypeSel (RT := routeTDatum X) (routeReaders X) 𝐮𝐧 hun (DecoSel.den (𝐏𝐓 x) ((𝐫𝐝 x) z) (nd.σout z)))
          nd.E.2.1
        (leftLift (𝔗).σ nd.E.2.1 nd.ρ))
    (Hc : TypedCouponsOf (routeTD X (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X)))
    (hmal : SymPlGH.IsMalTsev op)
    (hop' : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (hΓc : ∀ x, ∀ g ∈ routeWordGroup X M st e₀w psw hEw x, hop.Commutes (pairList (routeSlotTwistR X) (le_refl _) g,
      pairList (routeSlotTwistR X) (le_refl _) g, pairList (routeSlotTwistR X) (le_refl _) g,
      pairList (routeSlotTwistR X) (le_refl _) g))
    (hword : ∀ x, ∀ h (z₁ z₂ z₃ : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth), (𝔻ₘ x) z₁ → (𝔻ₘ x) z₂ → (𝔻ₘ x) z₃ →
      hop.Commutes (pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₁ h),
        pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₂ h),
        pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₃ h),
        pairList (routeSlotTwistR X) (le_refl _)
          (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x (fun i => op (z₁ i) (z₂ i) (z₃ i)) h)))
    (hstart : ∀ x, StartsCombine (le_refl _) op (𝔻ₘ x)
      (routeWordStarts X 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup hpos₀ x)
      fun lab => (routeTDatum X).letterSort ((𝔗).lo (routeWordLabelStarts X st mk PP x lab).1
        (routeWordLabelStarts X st mk PP x lab).2))
    (hm : ∀ x, ∀ a ∈ (coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x), a.2.2.2 ≤ (descsP.run (𝐄 x)).length)
    (hjb : ∀ x, ∀ a ∈ (coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x), a.2.2.1.1 < (PP.run x).length)
    (hbF : ∀ x, ∀ i (hi : i < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)).length),
      ∀ k < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))[i].2.2.2, ∀ j < cnt,
        coreWtBF 𝔚 Kd x (𝔰 x) false ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))[i] k + j <
            𝐛₄.run (𝐄 x) ∧
          coreWtBF 𝔚 Kd x (𝔰 x) true ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))[i] k + j <
            𝐛₄.run (𝐄 x))
    (hclEq : ∀ x, ∀ i (hi : i < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)).length),
      ∀ k < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))[i].2.2.2,
        PreservesRelation op (FoldRel (𝔻ₘ x) (fun _ _ => False) (𝕃𝔸𝔹 x)
          (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))
          (𝐛₄.run (𝐄 x) + i * coreWtWidth (descsP.run (𝐄 x)).length (M.blocks * (routeWordClasses X M hML hcol
            hrow).classes) +
            k)))
    (sd : (x : Input D) → ℕ → Fin M.blocks → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → Fin (nP + 1))
    (Dgated : (x : Input D) → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → Prop)
    (hdirS : ∀ x, ∀ t ∈ (trToksProgram toksP tagP).run (𝐄 x), trProgram.run (𝐄 x, t) = true → ∀ (col : Fin M.blocks) z,
      (Dgated x) z → (sd x t col z ≠ Fin.last _ ↔ (𝔗).Reached M (frP.run (𝐄 x, t)).2.2.1 col))
    (henc : Function.Injective enc)
    (hlabS : ∀ x, ∀ t ∈ (trToksProgram toksP tagP).run (𝐄 x), ∀ col (hc : col < M.blocks), ∀ a < dS, ∀ z, (Dgated x) z →
      trProgram.run (𝐄 x, t) = true → sd x t ⟨col, hc⟩ z ≠ Fin.last _ →
        (𝕃𝔸𝔹 x) (ℓP.run (𝐄 x, (t, (col, a)))) z = enc (sd x t ⟨col, hc⟩ z))
    (hcongS : ∀ x, ∀ t ∈ (trToksProgram toksP tagP).run (𝐄 x), ∀ col (hc : col < M.blocks),
      trProgram.run (𝐄 x, t) = true →
        PreservesRelation op (fun z => (Dgated x) z ∧ sd x t ⟨col, hc⟩ z ≠ Fin.last _) ∧
          LabelCongruence op (fun z => (Dgated x) z ∧ sd x t ⟨col, hc⟩ z ≠ Fin.last _) (sd x t ⟨col, hc⟩))
    (hu : ∀ x, PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))
      (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length) (𝐩₄ᵤ.run (𝐄 x))) :
    ∀ x, FoldRefsAt 0 (𝔽𝕀𝔹 x ++ (𝐩₀.run (𝐄 x) ++ (𝐩₁.run (𝐄 x) ++ (𝐩₂.run (𝐄 x) ++ (𝐩₃.run (𝐄 x) ++
      𝐩₄.run (𝐄 x)))))) := by
  intro x
  subst htdP
  have htd : ∀ x (rest : FoldDefs r₀), PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x)
      (𝔽𝕀𝔹 x ++ ((routeWordTabDefsP X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP hpos₀ hMK
        hWP hrS hrG dfl Kd.segment 𝔽𝟑).run x ++ (𝐭𝐝𝐏.run x ++ rest)))
      ((𝔽𝕀𝔹 x).length + ((routeWordTabDefsP X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP
        hpos₀ hMK hWP hrS hrG dfl Kd.segment 𝔽𝟑).run x).length) (𝐭𝐝𝐏.run x) := fun x rest =>
    routeFI_tdRouteNe (hst := hst) (hcutsP := hcutsP) (hb := hb) (hr := hr) (x := x) (hLN := hLN x) (hSF := hSF x)
      (hPb := hPb) (TT := TT) (hTS := hTS) (htab := htab) (hlens := hlens) (z₀ := z₀) (hz0 := hz0) (hD0 := hD0) (hguard
          :=
      hguard) (hall := hall) (hmemP := hmemP) (hlineE := hlineE) (hsortE := hsortE) (hlo := hlo) (hdual := hdual)
      (hmate := hmate) (hunlo := hunlo) (hsd := hsd) (hrc := hrc) (hgs := hgs) (hok := hok) (hvis := hvis) (hrep :=
      hrep) (hpvΓ := hpvΓ x) (rest := rest) (hDom := hDom x) (htestR := htestR) (Sc := Sc) (hpos := hpos) (hposN :=
      hposN x) ..
  exact routeFI_hAGated (Dgated := Dgated) (hst := hst) (hcutsP := hcutsP) (hb := hb) (hDm := hDom) (htd := htd) (x :=
      x)
    (hpvΓ := hpvΓ x) (Hc := Hc)
    (hmal := hmal) (hop' := hop') (hΓc := hΓc x) (hword := hword x) (hstart := hstart x) (hLN := hLN x)
    (hSF := hSF x) (hm := hm x) (hjb := hjb x) (hbF := hbF x) (hclEq := hclEq x) (hu := hu x)
    (dir := fun t c z => if h : c < M.blocks then sd x t ⟨c, h⟩ z else Fin.last _)
    (hdir := fun t ht htr col z hz => by
      show (if h : (col : ℕ) < M.blocks then sd x t ⟨col, h⟩ z else Fin.last _) ≠ Fin.last _ ↔ _
      rw [dite_eq_left col.isLt]
      exact hdirS x t ht htr col z hz)
    (henc := henc)
    (hlabD := fun t ht col hc a ha z hz htr hne => by
      have e : (if h : col < M.blocks then sd x t ⟨col, h⟩ z else Fin.last _) = sd x t ⟨col, hc⟩ z := dite_eq_left hc
      have hne' : sd x t ⟨col, hc⟩ z ≠ Fin.last _ := by
        rw [← e]
        exact hne
      show _ = enc (if h : col < M.blocks then sd x t ⟨col, h⟩ z else Fin.last _)
      rw [e]
      exact hlabS x t ht col hc a ha z hz htr hne')
    (hpresD := fun t ht col hc htr => by
      have e : (fun z => if h : col < M.blocks then sd x t ⟨col, h⟩ z else Fin.last _) = sd x t ⟨col, hc⟩ :=
        funext fun z => dite_eq_left hc
      have h := (hcongS x t ht col hc htr).1
      rw [← e] at h
      exact h)
    (hcongD := fun t ht col hc htr => by
      have e : (fun z => if h : col < M.blocks then sd x t ⟨col, h⟩ z else Fin.last _) = sd x t ⟨col, hc⟩ :=
        funext fun z => dite_eq_left hc
      have h := (hcongS x t ht col hc htr).2
      rw [← e] at h
      exact h)
    ..



without_info_trees
set_option maxHeartbeats 4000000 in
/-- **The six parts of the further definitions have the facts of the fold at their starts**
(Lemmas 12.4, 12.5 and 14.36;
the hypothesis `hparts` of the inputs of the fold): the word tables of the route (`routeFI_tabs`), the tables of the
input terms (`htd`, the facts of `routeFI_td`), the supports of the bent strips, the ok fibres of the transports and the
word tables of the island cores (`routeFI_hcw`), by `routeFI_hparts`. -/
theorem routeFI_hpartsOfGated (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x)) (hb : 1
    ≤ b)
    (hDm : ∀ x, PreservesRelation op (Dm x))
    (htd : ∀ x (rest : FoldDefs r₀), PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x)
      (𝔽𝕀𝔹 x ++ ((routeWordTabDefsP X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP hpos₀ hMK
        hWP hrS hrG dfl Kd.segment 𝔽𝟑).run x ++ (tdP.run x ++ rest)))
      ((𝔽𝕀𝔹 x).length + ((routeWordTabDefsP X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP
        hpos₀ hMK hWP hrS hrG dfl Kd.segment 𝔽𝟑).run x).length) (tdP.run x))
    (x : Input D)
    (hpvΓ : ∀ z h, (𝔻ₘ x) z → routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z h ∈ routeWordGroup X M st e₀w psw hEw x)
    (Hc : TypedCouponsOf (routeTD X (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X)))
    (hmal : SymPlGH.IsMalTsev op)
    (hop' : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (hΓc : ∀ g ∈ routeWordGroup X M st e₀w psw hEw x, hop.Commutes (pairList (routeSlotTwistR X) (le_refl _) g,
      pairList (routeSlotTwistR X) (le_refl _) g, pairList (routeSlotTwistR X) (le_refl _) g,
      pairList (routeSlotTwistR X) (le_refl _) g))
    (hword : ∀ h (z₁ z₂ z₃ : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth), (𝔻ₘ x) z₁ → (𝔻ₘ x) z₂ → (𝔻ₘ x) z₃ →
      hop.Commutes (pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₁ h),
        pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₂ h),
        pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₃ h),
        pairList (routeSlotTwistR X) (le_refl _)
          (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x (fun i => op (z₁ i) (z₂ i) (z₃ i)) h)))
    (hstart : StartsCombine (le_refl _) op (𝔻ₘ x) (routeWordStarts X 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup hpos₀ x)
      fun lab => (routeTDatum X).letterSort ((𝔗).lo (routeWordLabelStarts X st mk PP x lab).1
        (routeWordLabelStarts X st mk PP x lab).2))
    (hLN : ∀ i < (PP.run x).length,
      (LNP.run x).getD i false = true ↔ TabNodeLines 𝔗 (𝐗).letterOf (PP.run x) (M := M) i)
    (hSF : ∀ i < (PP.run x).length,
      (SFP.run x).getD i false = true ↔ TabNodeSorts 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) i)
    (hm : ∀ a ∈ (coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x), a.2.2.2 ≤ (descsP.run (𝐄 x)).length)
    (hjb : ∀ a ∈ (coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x), a.2.2.1.1 < (PP.run x).length)
    (hbF : ∀ i (hi : i < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)).length),
      ∀ k < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))[i].2.2.2, ∀ j < cnt,
        coreWtBF 𝔚 Kd x (𝔰 x) false ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))[i] k + j <
            𝐛₄.run (𝐄 x) ∧
          coreWtBF 𝔚 Kd x (𝔰 x) true ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))[i] k + j <
            𝐛₄.run (𝐄 x))
    (hclEq : ∀ i (hi : i < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)).length),
      ∀ k < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))[i].2.2.2,
        PreservesRelation op (FoldRel (𝔻ₘ x) (fun _ _ => False) (𝕃𝔸𝔹 x)
          (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))
          (𝐛₄.run (𝐄 x) + i * coreWtWidth (descsP.run (𝐄 x)).length (M.blocks * (routeWordClasses X M hML hcol
            hrow).classes) +
            k)))    (dir : ℕ → ℕ → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → Fin (nP + 1))
    (Dgated : (x : Input D) → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → Prop)
    (hsubG : ∀ x z, Dgated x z → Dm x z) (hclosedG : ∀ x, PreservesRelation op (Dgated x))
    (hdir : ∀ t ∈ (trToksProgram toksP tagP).run (𝐄 x), trProgram.run (𝐄 x, t) = true → ∀ (col : Fin M.blocks) z, (Dgated x) z →
      (dir t col z ≠ Fin.last _ ↔ (𝔗).Reached M (frP.run (𝐄 x, t)).2.2.1 col))
    (henc : Function.Injective enc)
    (hlabD : ∀ t ∈ (trToksProgram toksP tagP).run (𝐄 x), ∀ col < M.blocks, ∀ a < dS, ∀ z, (Dgated x) z →
      trProgram.run (𝐄 x, t) = true → dir t col z ≠ Fin.last _ → (𝕃𝔸𝔹 x) (ℓP.run (𝐄 x, (t, (col, a)))) z = enc (dir t col z))
    (hpresD : ∀ t ∈ (trToksProgram toksP tagP).run (𝐄 x), ∀ col < M.blocks, trProgram.run (𝐄 x, t) = true →
      PreservesRelation op (fun z => (Dgated x) z ∧ dir t col z ≠ Fin.last _))
    (hcongD : ∀ t ∈ (trToksProgram toksP tagP).run (𝐄 x), ∀ col < M.blocks, trProgram.run (𝐄 x, t) = true →
      LabelCongruence op (fun z => (Dgated x) z ∧ dir t col z ≠ Fin.last _) (dir t col))
    (hu : PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))
      (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length) (𝐩₄ᵤ.run (𝐄 x)))
    (hcs : PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) ((𝔽𝕀𝔹 x ++ (𝐩₀.run (𝐄 x) ++ (𝐩₁.run (𝐄 x) ++ (𝐩₂.run (𝐄 x) ++
      (𝐩₃.run (𝐄 x) ++ 𝐩₄.run (𝐄 x)))))) ++ 𝐩₅.run (𝐄 x)) (𝐛₅.run (𝐄 x)) (𝐩₅.run (𝐄 x))) :
    ∀ k (hk : k < 𝐏𝐒.length), PreFacts op (Dgated x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x))
      ((𝔽𝕀𝔹 x).length + ((𝐏𝐒.take k).map fun p => p.run (𝐄 x)).flatten.length) (𝐏𝐒[k].run (𝐄 x)) := by
  apply routeFI_hparts (Dm := Dgated)
  · apply PreFacts.sub (hsubG x) op (hclosedG x)
    exact routeFI_part₀ (startK := startK) (offK := offK) (islK := islK) (coreK := coreK) (islCK := islCK) (inPtK :=
      inPtK) (outPtK := outPtK) (ρ₀K := ρ₀K) (σ₀K := σ₀K) (nbK := nbK) (nPK := nPK) (nCK := nCK) (CpK := CpK) (repBK
      := repBK) (dcodeK := dcodeK) (outLeftBK := outLeftBK) (repOK := repOK) (X := X) (hML := hML) (hcol := hcol)
      (hrow := hrow) (hqr := hqr) (dfl := dfl) (Kd := Kd) (Lg := Lg) (Ls := Ls) (TS := TS) (nb := nb) (tokP := tokP)
      (isTrP := isTrP) (dirP := dirP) (c₀ := c₀) (MKP := MKP) (WP := WP) (hMK := hMK) (hWP := hWP) (hrS := hrS) (hrG
      := hrG) (topP := topP) (htop := htop) (Tb := Tb) (LB := LB) (Gl := Gl) (envInP := envInP) (letterP := letterP)
      (letter_run := letter_run) (code₀ := code₀) (act_e := act_e) (toksP := toksP) (tagP := tagP) (dS := dS) (frP :=
      frP) (trProgram := trProgram) (enc := enc) (ℓP := ℓP) (okvProgram := okvProgram) (coresP := coresP) (sitesP := sitesP) (descsP :=
      descsP) (eΞ := eΞ) (ξS := ξS) (readLP := readLP) (offAtP := offAtP) (yoffP := yoffP) (farP := farP) (dualP :=
      dualP) (cnt := cnt)
      (tabUP := tabUP) (ℓUP := ℓUP) (LNP := LNP) (SFP := SFP) (tdP := tdP) (hst := hst) (hcutsP := hcutsP) (hb := hb)
        (x := x)
      (hLN := hLN) (hSF := hSF) (htabs := fun rest => routeFI_tabs (hDm := hDm) (X := X) (hML := hML) (hcol := hcol)
      (hrow := hrow)
      (hqr := hqr) (dfl := dfl) (Kd := Kd) (Lg := Lg) (Ls := Ls) (TS := TS) (nb := nb) (tokP := tokP) (isTrP := isTrP)
      (dirP := dirP) (c₀ := c₀) (MKP := MKP) (WP := WP) (hMK := hMK) (hWP := hWP) (hrS := hrS) (hrG := hrG) (topP :=
      topP) (htop := htop) (hst := hst) (hcutsP := hcutsP) (hb := hb) (x := x) (hpvΓ := hpvΓ) (Hc := Hc) (hmal :=
      hmal) (hop' := hop') (hΓc := hΓc) (hword := hword) (hstart := hstart) (rest := rest))
  · apply PreFacts.sub (hsubG x) op (hclosedG x)
    exact routeFI_part₁ (startK := startK) (offK := offK) (islK := islK) (coreK := coreK) (islCK := islCK) (inPtK :=
      inPtK) (outPtK := outPtK) (ρ₀K := ρ₀K) (σ₀K := σ₀K) (nbK := nbK) (nPK := nPK) (nCK := nCK) (CpK := CpK) (repBK
      := repBK) (dcodeK := dcodeK) (outLeftBK := outLeftBK) (repOK := repOK) (X := X) (Tb := Tb) (LB := LB) (Gl := Gl)
      (envInP := envInP) (letterP := letterP) (letter_run := letter_run) (code₀ := code₀) (act_e := act_e) (toksP :=
      toksP) (tagP := tagP) (dS := dS) (frP := frP) (trProgram := trProgram) (enc := enc) (ℓP := ℓP) (okvProgram := okvProgram) (coresP :=
      coresP) (sitesP := sitesP) (descsP := descsP) (eΞ := eΞ) (ξS := ξS) (readLP := readLP) (offAtP := offAtP) (yoffP
      := yoffP) (farP := farP) (dualP := dualP) (cnt := cnt) (tabUP := tabUP) (ℓUP := ℓUP) (htd := htd) (x := x)
  · apply PreFacts.sub (hsubG x) op (hclosedG x)
    exact routeFI_part₂ (hDm := hDm) (startK := startK) (offK := offK) (islK := islK) (coreK := coreK)
      (islCK := islCK) (inPtK :=
      inPtK) (outPtK := outPtK) (ρ₀K := ρ₀K) (σ₀K := σ₀K) (nbK := nbK) (nPK := nPK) (nCK := nCK) (CpK := CpK) (repBK
      := repBK) (dcodeK := dcodeK) (outLeftBK := outLeftBK) (repOK := repOK) (KDP := KDP) (stP := stP) (cutsP :=
      cutsP) (NTP := NTP) (letterCup := letterCup) (PP := PP) (hpos₀ := hpos₀) (X := X) (hML := hML) (hcol := hcol)
      (hrow := hrow) (hqr := hqr) (dfl := dfl) (Kd := Kd) (Lg := Lg) (Ls := Ls) (TS := TS) (nb := nb) (tokP := tokP)
      (isTrP := isTrP) (dirP := dirP) (c₀ := c₀) (MKP := MKP) (WP := WP) (hMK := hMK) (hWP := hWP) (hrS := hrS) (hrG
      := hrG) (topP := topP) (htop := htop) (Tb := Tb) (LB := LB) (Gl := Gl) (envInP := envInP) (letterP := letterP)
      (letter_run := letter_run) (code₀ := code₀) (act_e := act_e) (toksP := toksP) (tagP := tagP) (dS := dS) (frP :=
      frP) (trProgram := trProgram) (enc := enc) (ℓP := ℓP) (okvProgram := okvProgram) (coresP := coresP) (sitesP := sitesP) (descsP :=
      descsP) (eΞ := eΞ) (ξS := ξS) (readLP := readLP) (offAtP := offAtP) (yoffP := yoffP) (farP := farP) (dualP :=
      dualP) (cnt := cnt) (tabUP := tabUP) (ℓUP := ℓUP) (LNP := LNP) (SFP := SFP) (tdP := tdP) (x := x)
  · exact routeFI_part₃ (Dm := Dgated) (startK := startK) (offK := offK) (islK := islK) (coreK := coreK) (islCK :=
      islCK) (inPtK :=
      inPtK) (outPtK := outPtK) (ρ₀K := ρ₀K) (σ₀K := σ₀K) (nbK := nbK) (nPK := nPK) (nCK := nCK) (CpK := CpK) (repBK
      := repBK) (dcodeK := dcodeK) (outLeftBK := outLeftBK) (repOK := repOK) (X := X) (hML := hML) (hcol := hcol)
      (hrow := hrow) (LNP := LNP) (SFP := SFP) (tdP := tdP) (okvProgram := okvProgram) (coresP := coresP) (sitesP := sitesP)
      (descsP := descsP) (eΞ := eΞ) (ξS := ξS) (readLP := readLP) (offAtP := offAtP) (yoffP := yoffP) (farP := farP)
      (dualP := dualP) (cnt := cnt)
      (tabUP := tabUP) (ℓUP := ℓUP) (x := x) (dir := dir) (hdir := hdir) (henc := henc) (hlabD := hlabD) (hpresD :=
      hpresD) (hcongD := hcongD)
  · apply PreFacts.sub (hsubG x) op (hclosedG x)
    exact routeFI_part₄ (startK := startK) (offK := offK) (islK := islK) (coreK := coreK) (islCK := islCK) (inPtK :=
      inPtK) (outPtK := outPtK) (ρ₀K := ρ₀K) (σ₀K := σ₀K) (nbK := nbK) (nPK := nPK) (nCK := nCK) (CpK := CpK) (repBK
      := repBK) (dcodeK := dcodeK) (outLeftBK := outLeftBK) (repOK := repOK) (X := X) (hML := hML) (hcol := hcol)
      (hrow := hrow) (hqr := hqr) (dfl := dfl) (Kd := Kd) (Lg := Lg) (Ls := Ls) (TS := TS) (nb := nb) (tokP := tokP)
      (isTrP := isTrP) (dirP := dirP) (c₀ := c₀) (MKP := MKP) (WP := WP) (hMK := hMK) (hWP := hWP) (hrS := hrS) (hrG
      := hrG) (topP := topP) (htop := htop) (Tb := Tb) (LB := LB) (Gl := Gl) (envInP := envInP) (letterP := letterP)
      (letter_run := letter_run) (code₀ := code₀) (act_e := act_e) (toksP := toksP) (tagP := tagP) (dS := dS) (frP :=
      frP) (trProgram := trProgram) (enc := enc) (ℓP := ℓP) (okvProgram := okvProgram) (coresP := coresP) (sitesP := sitesP) (descsP :=
      descsP) (eΞ := eΞ) (ξS := ξS) (readLP := readLP) (offAtP := offAtP) (yoffP := yoffP) (farP := farP) (dualP :=
      dualP) (cnt := cnt)
      (tabUP := tabUP) (ℓUP := ℓUP) (LNP := LNP) (SFP := SFP) (tdP := tdP) (hst := hst) (hcutsP := hcutsP) (hb := hb)
        (x := x)
      (hLN := hLN) (hSF := hSF) (hcw := routeFI_hcw (hDm := hDm) (startK := startK) (offK := offK) (islK := islK)
      (coreK := coreK)
      (islCK := islCK) (inPtK := inPtK) (outPtK := outPtK) (ρ₀K := ρ₀K) (σ₀K := σ₀K) (nbK := nbK) (nPK := nPK) (nCK :=
      nCK) (CpK := CpK) (repBK := repBK) (dcodeK := dcodeK) (outLeftBK := outLeftBK) (repOK := repOK) (X := X) (hML :=
      hML) (hcol := hcol) (hrow := hrow) (hqr := hqr) (dfl := dfl) (Kd := Kd) (Lg := Lg) (Ls := Ls) (TS := TS) (nb :=
      nb) (tokP := tokP) (isTrP := isTrP) (dirP := dirP) (c₀ := c₀) (MKP := MKP) (WP := WP) (hMK := hMK) (hWP := hWP)
      (hrS := hrS) (hrG := hrG) (topP := topP) (htop := htop) (Tb := Tb) (LB := LB) (Gl := Gl) (envInP := envInP)
      (letterP := letterP) (letter_run := letter_run) (code₀ := code₀) (act_e := act_e) (toksP := toksP) (tagP := tagP)
      (dS := dS) (frP := frP) (trProgram := trProgram) (enc := enc) (ℓP := ℓP) (okvProgram := okvProgram) (coresP := coresP) (sitesP :=
      sitesP) (descsP := descsP) (eΞ := eΞ) (ξS := ξS) (readLP := readLP) (offAtP := offAtP) (yoffP := yoffP) (farP :=
      farP) (dualP := dualP) (cnt := cnt)
      (tabUP := tabUP) (ℓUP := ℓUP) (LNP := LNP) (SFP := SFP) (tdP := tdP) (hst := hst) (hcutsP := hcutsP) (hb
      := hb) (x := x) (hpvΓ := hpvΓ) (Hc := Hc) (hmal := hmal) (hop' := hop') (hΓc := hΓc) (hword := hword) (hstart :=
      hstart) (hLN := hLN) (hSF := hSF) (hm := hm) (hjb := hjb) (hbF := hbF) (hclEq := hclEq) (hu := hu))
  · apply PreFacts.sub (hsubG x) op (hclosedG x)
    exact routeFI_part₅ (startK := startK) (offK := offK) (islK := islK) (coreK := coreK) (islCK := islCK) (inPtK :=
      inPtK) (outPtK := outPtK) (ρ₀K := ρ₀K) (σ₀K := σ₀K) (nbK := nbK) (nPK := nPK) (nCK := nCK) (CpK := CpK) (repBK
      := repBK) (dcodeK := dcodeK) (outLeftBK := outLeftBK) (repOK := repOK) (X := X) (hML := hML) (hcol := hcol)
      (hrow := hrow) (hqr := hqr) (dfl := dfl) (Kd := Kd) (Lg := Lg) (Ls := Ls) (TS := TS) (nb := nb) (tokP := tokP)
      (isTrP := isTrP) (dirP := dirP) (c₀ := c₀) (MKP := MKP) (WP := WP) (hMK := hMK) (hWP := hWP) (hrS := hrS) (hrG
      := hrG) (topP := topP) (htop := htop) (Tb := Tb) (LB := LB) (Gl := Gl) (envInP := envInP) (letterP := letterP)
      (letter_run := letter_run) (code₀ := code₀) (act_e := act_e) (toksP := toksP) (tagP := tagP) (dS := dS) (frP :=
      frP) (trProgram := trProgram) (enc := enc) (ℓP := ℓP) (okvProgram := okvProgram) (coresP := coresP) (sitesP := sitesP) (descsP :=
      descsP) (eΞ := eΞ) (ξS := ξS) (readLP := readLP) (offAtP := offAtP) (yoffP := yoffP) (farP := farP) (dualP :=
      dualP) (cnt := cnt)
      (tabUP := tabUP) (ℓUP := ℓUP) (LNP := LNP) (SFP := SFP) (tdP := tdP) (KDP := KDP) (stP := stP) (cutsP := cutsP)
        (NTP :=
      NTP) (letterCup := letterCup) (PP := PP) (hpos₀ := hpos₀) (x := x) (hcs := hcs)



set_option maxHeartbeats 4000000 in
/-- **The six parts of the further definitions have the facts of the fold at their starts at every
input** (Lemmas 12.4, 12.5 and 14.36; the hypothesis `hparts` of the inputs of the fold):
`routeFI_hpartsOfGated` with the tables of the input
terms
of `routeFI_tdRouteNe` (`tdP` the program of the tables of the input terms) and the directions of the bent strips at
their columns (`sd`, the label of the directions at a column below the number of the blocks), whose reached columns
(`hdirS`), labels (`hlabS`), preserved fibres and congruences (`hcongS`) give those of the directions. -/
theorem routeFI_hpartsRouteGated (hst : ∀ x, stP.run x = st x)
    (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b)
    (hr : ∀ x, rangeTP.run x = List.range (rangeTP.run x).length)
    (hLN : ∀ x, ∀ i < (PP.run x).length,
      (LNP.run x).getD i false = true ↔ TabNodeLines 𝔗 (𝐗).letterOf (PP.run x) (M := M) i)
    (hSF : ∀ x, ∀ i < (PP.run x).length,
      (SFP.run x).getD i false = true ↔ TabNodeSorts 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) i)
    (htdP : tdP = 𝐭𝐝𝐏)
    (hPb : termPbProgram = SymPlGH.Record.Direct.termPbProgram 𝔗 𝐮𝐧 visP z0P tabP lensP)
    (TT : LabelSegment (InputBits D) (routeTDatum X).slotWidth r₀ 𝔞𝔯)
    (hTS : TS = (termSegment 𝔗 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝐮𝐧 hun
      (slotCodeOf hrS) 𝔞𝔯 rangeTP wordP visP z0P tabP lensP memLabProgram (gsL.map (pairCodeOf hrG)) dfT).append TT)
    (htab : ∀ x z, TabReads 𝔗 𝐮𝐧 (𝐏𝐓 x) ((𝐫𝐝 x) z) (tabP.run x))
    (hlens : ∀ x a, (lensP.run x).getD a 0 = (𝐏𝐓 x).len a)
    (z₀ : (x : Input D) → Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth)
    (hz0 : ∀ x, z0P.run x = List.ofFn (z₀ x))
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
    (hrc : ∀ a, 0 < (routeTDatum X).readerCount a)
    (hgs : ∀ g, g ∈ gsL)
    (hok : ∀ l c, okT l c = true → (𝔗).Reached M l c)
    (hvis : ∀ l c, (𝔗).Reached M l c → ((routeWordClasses X M hML hcol hrow).classOf l c).isSome)
    (hrep : ∀ K', okT ((routeWordClasses X M hML hcol hrow).rep K').1 ((routeWordClasses X M hML hcol hrow).rep K').2 =
      true)
    (hpvΓ : ∀ x, ∀ z h, (𝔻ₘ x) z → 𝐯 x z h ∈ 𝚪 x)
    (hDom : ∀ x, PreservesRelation op (𝔻ₘ x))
    (htestR : ∀ (W' : List (Fin (𝐂₀.datum 𝐟 𝐜).letters)) (ρ' : 𝐇𝐕) (c : Fin M.blocks)
      (Kc : Fin (routeWordClasses X M hML hcol hrow).classes), okT ρ' c = true →
      (∀ y ∈ (𝔗).word W' (leftLift (𝔗).σ W' ρ'), M.isLine y) →
      PreservesRelation op fun t : Fin ((𝔗).word W' (leftLift (𝔗).σ W' ρ')).length → Fin (routeTDatum X).slotWidth =>
        ∃ pos, t = posCode (le_refl _) ((𝔗).word W' (leftLift (𝔗).σ W' ρ')) pos ∧
          (M.leftOf (selectedAt ((𝔗).word W' (leftLift (𝔗).σ W' ρ')) pos) c).bind
            ((routeWordClasses X M hML hcol hrow).classOf (leftLift (𝔗).σ W' ρ')) = some Kc)
    (Sc : CouponSignature (𝐂₀.datum 𝐟 𝐜).letters)
    (hpos : ∀ a, 0 < routeReaders X a)
    (hposN : ∀ x, ∀ p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∃ nd : TermNodeData 𝔞𝔯 x, 𝐓𝐍𝐅 x p nd ∧
      ReadsCombine 𝔗 Sc (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) hpos (le_refl _) op (𝔻ₘ x)
        (fun z => untypeSel (RT := routeTDatum X) (routeReaders X) 𝐮𝐧 hun (DecoSel.den (𝐏𝐓 x) ((𝐫𝐝 x) z) (nd.σin z)))
          nd.E.1
        (leftLift (𝔗).σ nd.E.1 nd.ρ) ∧
      ReadsCombine 𝔗 Sc (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) hpos (le_refl _) op (𝔻ₘ x)
        (fun z => untypeSel (RT := routeTDatum X) (routeReaders X) 𝐮𝐧 hun (DecoSel.den (𝐏𝐓 x) ((𝐫𝐝 x) z) (nd.σout z)))
          nd.E.2.1
        (leftLift (𝔗).σ nd.E.2.1 nd.ρ))
    (Hc : TypedCouponsOf (routeTD X (routeTyping X)) (routePerm X) (routeDatumAt X (routeTyping X)))
    (hmal : SymPlGH.IsMalTsev op)
    (hop' : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (hΓc : ∀ x, ∀ g ∈ routeWordGroup X M st e₀w psw hEw x, hop.Commutes (pairList (routeSlotTwistR X) (le_refl _) g,
      pairList (routeSlotTwistR X) (le_refl _) g, pairList (routeSlotTwistR X) (le_refl _) g,
      pairList (routeSlotTwistR X) (le_refl _) g))
    (hword : ∀ x, ∀ h (z₁ z₂ z₃ : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth), (𝔻ₘ x) z₁ → (𝔻ₘ x) z₂ → (𝔻ₘ x) z₃ →
      hop.Commutes (pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₁ h),
        pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₂ h),
        pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₃ h),
        pairList (routeSlotTwistR X) (le_refl _)
          (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x (fun i => op (z₁ i) (z₂ i) (z₃ i)) h)))
    (hstart : ∀ x, StartsCombine (le_refl _) op (𝔻ₘ x)
      (routeWordStarts X 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup hpos₀ x)
      fun lab => (routeTDatum X).letterSort ((𝔗).lo (routeWordLabelStarts X st mk PP x lab).1
        (routeWordLabelStarts X st mk PP x lab).2))
    (hm : ∀ x, ∀ a ∈ (coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x), a.2.2.2 ≤ (descsP.run (𝐄 x)).length)
    (hjb : ∀ x, ∀ a ∈ (coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x), a.2.2.1.1 < (PP.run x).length)
    (hbF : ∀ x, ∀ i (hi : i < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)).length),
      ∀ k < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))[i].2.2.2, ∀ j < cnt,
        coreWtBF 𝔚 Kd x (𝔰 x) false ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))[i] k + j <
            𝐛₄.run (𝐄 x) ∧
          coreWtBF 𝔚 Kd x (𝔰 x) true ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))[i] k + j <
            𝐛₄.run (𝐄 x))
    (hclEq : ∀ x, ∀ i (hi : i < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)).length),
      ∀ k < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))[i].2.2.2,
        PreservesRelation op (FoldRel (𝔻ₘ x) (fun _ _ => False) (𝕃𝔸𝔹 x)
          (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))
          (𝐛₄.run (𝐄 x) + i * coreWtWidth (descsP.run (𝐄 x)).length (M.blocks * (routeWordClasses X M hML hcol
            hrow).classes) +
            k)))
    (sd : (x : Input D) → ℕ → Fin M.blocks → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → Fin (nP + 1))
    (Dgated : (x : Input D) → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → Prop)
    (hsubG : ∀ x z, Dgated x z → Dm x z) (hclosedG : ∀ x, PreservesRelation op (Dgated x))
    (hdirS : ∀ x, ∀ t ∈ (trToksProgram toksP tagP).run (𝐄 x), trProgram.run (𝐄 x, t) = true → ∀ (col : Fin M.blocks) z,
      (Dgated x) z → (sd x t col z ≠ Fin.last _ ↔ (𝔗).Reached M (frP.run (𝐄 x, t)).2.2.1 col))
    (henc : Function.Injective enc)
    (hlabS : ∀ x, ∀ t ∈ (trToksProgram toksP tagP).run (𝐄 x), ∀ col (hc : col < M.blocks), ∀ a < dS, ∀ z, (Dgated x) z →
      trProgram.run (𝐄 x, t) = true → sd x t ⟨col, hc⟩ z ≠ Fin.last _ →
        (𝕃𝔸𝔹 x) (ℓP.run (𝐄 x, (t, (col, a)))) z = enc (sd x t ⟨col, hc⟩ z))
    (hcongS : ∀ x, ∀ t ∈ (trToksProgram toksP tagP).run (𝐄 x), ∀ col (hc : col < M.blocks),
      trProgram.run (𝐄 x, t) = true →
        PreservesRelation op (fun z => (Dgated x) z ∧ sd x t ⟨col, hc⟩ z ≠ Fin.last _) ∧
          LabelCongruence op (fun z => (Dgated x) z ∧ sd x t ⟨col, hc⟩ z ≠ Fin.last _) (sd x t ⟨col, hc⟩))
    (hu : ∀ x, PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))
      (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length) (𝐩₄ᵤ.run (𝐄 x)))
    (hcs : ∀ x, PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) ((𝔽𝕀𝔹 x ++ (𝐩₀.run (𝐄 x) ++ (𝐩₁.run (𝐄 x) ++ (𝐩₂.run (𝐄 x) ++
      (𝐩₃.run (𝐄 x) ++ 𝐩₄.run (𝐄 x)))))) ++ 𝐩₅.run (𝐄 x)) (𝐛₅.run (𝐄 x)) (𝐩₅.run (𝐄 x))) :
    ∀ x k (hk : k < 𝐏𝐒.length), PreFacts op (Dgated x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x))
      ((𝔽𝕀𝔹 x).length + ((𝐏𝐒.take k).map fun p => p.run (𝐄 x)).flatten.length) (𝐏𝐒[k].run (𝐄 x)) := by
  intro x k hk
  subst htdP
  have htd : ∀ x (rest : FoldDefs r₀), PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x)
      (𝔽𝕀𝔹 x ++ ((routeWordTabDefsP X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP hpos₀ hMK
        hWP hrS hrG dfl Kd.segment 𝔽𝟑).run x ++ (𝐭𝐝𝐏.run x ++ rest)))
      ((𝔽𝕀𝔹 x).length + ((routeWordTabDefsP X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP
        hpos₀ hMK hWP hrS hrG dfl Kd.segment 𝔽𝟑).run x).length) (𝐭𝐝𝐏.run x) := fun x rest =>
    routeFI_tdRouteNe (hst := hst) (hcutsP := hcutsP) (hb := hb) (hr := hr) (x := x) (hLN := hLN x) (hSF := hSF x)
      (hPb := hPb) (TT := TT) (hTS := hTS) (htab := htab) (hlens := hlens) (z₀ := z₀) (hz0 := hz0) (hD0 := hD0) (hguard
          :=
      hguard) (hall := hall) (hmemP := hmemP) (hlineE := hlineE) (hsortE := hsortE) (hlo := hlo) (hdual := hdual)
      (hmate := hmate) (hunlo := hunlo) (hsd := hsd) (hrc := hrc) (hgs := hgs) (hok := hok) (hvis := hvis) (hrep :=
      hrep) (hpvΓ := hpvΓ x) (rest := rest) (hDom := hDom x) (htestR := htestR) (Sc := Sc) (hpos := hpos) (hposN :=
      hposN x) ..
  exact routeFI_hpartsOfGated (Dgated := Dgated) (hsubG := hsubG) (hclosedG := hclosedG) (hst := hst) (hcutsP :=
      hcutsP) (hb := hb) (hDm := hDom) (htd := htd) (x := x)
    (hpvΓ := hpvΓ x) (Hc := Hc)
    (hmal := hmal) (hop' := hop') (hΓc := hΓc x) (hword := hword x) (hstart := hstart x) (hLN := hLN x)
    (hSF := hSF x) (hm := hm x) (hjb := hjb x) (hbF := hbF x) (hclEq := hclEq x) (hu := hu x)
    (dir := fun t c z => if h : c < M.blocks then sd x t ⟨c, h⟩ z else Fin.last _)
    (hdir := fun t ht htr col z hz => by
      show (if h : (col : ℕ) < M.blocks then sd x t ⟨col, h⟩ z else Fin.last _) ≠ Fin.last _ ↔ _
      rw [dite_eq_left col.isLt]
      exact hdirS x t ht htr col z hz)
    (henc := henc)
    (hlabD := fun t ht col hc a ha z hz htr hne => by
      have e : (if h : col < M.blocks then sd x t ⟨col, h⟩ z else Fin.last _) = sd x t ⟨col, hc⟩ z := dite_eq_left hc
      have hne' : sd x t ⟨col, hc⟩ z ≠ Fin.last _ := by
        rw [← e]
        exact hne
      show _ = enc (if h : col < M.blocks then sd x t ⟨col, h⟩ z else Fin.last _)
      rw [e]
      exact hlabS x t ht col hc a ha z hz htr hne')
    (hpresD := fun t ht col hc htr => by
      have e : (fun z => if h : col < M.blocks then sd x t ⟨col, h⟩ z else Fin.last _) = sd x t ⟨col, hc⟩ :=
        funext fun z => dite_eq_left hc
      have h := (hcongS x t ht col hc htr).1
      rw [← e] at h
      exact h)
    (hcongD := fun t ht col hc htr => by
      have e : (fun z => if h : col < M.blocks then sd x t ⟨col, h⟩ z else Fin.last _) = sd x t ⟨col, hc⟩ :=
        funext fun z => dite_eq_left hc
      have h := (hcongS x t ht col hc htr).2
      rw [← e] at h
      exact h)
    (hcs := hcs x) ..


end Route
end SymPlGH.Record.Direct
