module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessFIUnion
public import SymPlGH.Even.Direct.RouteCore.RouteCoreWtTabLt
public import SymPlGH.Evaluation.Odd.Record.UnionTabP
public import SymPlGH.Evaluation.Odd.Record.UnionLabelCongruence
public import SymPlGH.Evaluation.Odd.Record.Core.CoreLeafComap

/-!
# The facts of the fold at the unions of the fibres of the top labels at the route

See Lemma 14.36.

The three premises of `routeFI_hu` at the programs of the unions. When the table of a union is the empty definition
at the keys of offset `0` and otherwise the word table of the typed copy at its key (`unionTabZP`, `unionTabProgram`), every
table of a listed key lies at most at the empty definition (`routeFI_htab`). The relation of a definition of the fold
lies in the domain (`foldRel_sub_dom`), so when the label of every key of positive offset is, at every tuple, an
injective code of a label congruence on the domain, it is a congruence on each of the tables of the key; at the keys of
offset `0` the tables are empty (`routeFI_hcong`). The relation of a union at a key of positive offset is the domain
where the table at the member of the tuple holds (`routeFI_unionRel`), so it is preserved when that relation is; at
the keys of offset `0` it is empty (`routeFI_hclosed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.constructorNameAsVariable false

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


/-! ## The labels at the route -/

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
local notation "𝐂" => (routeTD X (routeTyping X))
set_option hygiene false in
/-- The untyped core of the route. -/
local notation "𝐂₀" => (routeDatumAt X (routeTyping X))
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => (rangeSection (routeLetters X).K)
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => (starRingEnd (routeLetters X).K.K)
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
local notation "𝔞" => (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
set_option hygiene false in
/-- The reorders of the slots of the copies of the route. -/
local notation "𝔱𝔰" => (copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
set_option hygiene false in
/-- The lifted letters of the route on the letters of its untyped datum. -/
local notation "𝔗" => (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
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
local notation "𝕔" x => (routeCast 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries
  (isIslandC closeL) 𝔞𝔯 RW harity x)
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝔻" x => (RouteD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
  (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode (𝐂.datum
    𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL)
  𝔞𝔯 RW harity x)
set_option hygiene false in
/-- The top label of the root at a tuple of the record. -/
local notation "𝕥" => fun x a => topCL (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞 (RW x).inProgram (RW x).outP (RW x).c
  (List.ofFn ((RW x).cz ((𝕔 x) a))) 1

variable {Dm : (x : Input D) → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → Prop}

set_option hygiene false in
/-- The domain of the fold at a context. -/
local notation "𝔻ₘ" x => (Dm x)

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
local notation "𝔚" => (routeWordTabSegment X 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS hrG dfl)

/-! ### The labels of the fold -/

variable (topP : Program ((Input D) × List (Fin (routeTDatum X).slotWidth)) (𝐂.datum 𝐟 𝐜).Perms
    (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (routeTDatum X).slotWidth))) permsBits)
  (htop : ∀ x (a : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth), topP.run (x, List.ofFn a) = 𝕥 x a)

set_option hygiene false in
/-- The third segment of the labels with the root. -/
local notation "𝔽𝟑" => (routeFIF₃ X M hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl Lg Ls TS nb tokP
  isTrP dirP c₀ topP htop)

set_option hygiene false in
/-- The labels of the three segments with the root. -/
local notation "𝕃𝔸𝔹" x:max => (labelsLab 𝔚 Kd.segment 𝔽𝟑 x)

set_option hygiene false in
/-- The fibres of the readings of the labels of the three segments with the root. -/
local notation "𝔽𝕀𝔹" x:max => (fibreDefs id (labelsRds 𝔚 Kd.segment 𝔽𝟑 x))

/-! ### The environment of the fold -/

variable (act_e : Equiv.Perm (ClassVariant D DL DR C) → (𝐂.datum 𝐟 𝐜).Perms → (𝐂.datum 𝐟 𝐜).Perms)

set_option hygiene false in
/-- The environment of the fold at a context, as a program. -/
local notation "𝔼" => (routeWalkEnvP Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X)) 𝔗 act_e (InputBits D) envInP 𝐗 letterP letter_run (textLabelCode (routeTDatum X))
  code₀)

set_option hygiene false in
/-- The encoding of the environments of the fold. -/
local notation "𝔈𝔅" => (wenvLBits Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X)))

set_option hygiene false in
/-- The paired environments of the fold. -/
local notation "𝔈𝔓" => (Input D) × WEnvL Tb Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C))
  (textLabelCount (routeTDatum X))

set_option hygiene false in
/-- The encoding of the paired environments of the fold. -/
local notation "𝔈𝔓𝔅" => (prodBitEncoding (InputBits D) 𝔈𝔅)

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

set_option hygiene false in
/-- The definitions of the word tables at the route. -/
local notation "𝔇" => (routeWordTabsDefs X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀
  hMK hWP hrS hrG dfl e₀w psw hEw Kd.segment 𝔽𝟑)

set_option hygiene false in
/-- The program of the word tables of the route on the paired environment. -/
local notation "𝐩₀" => (routeFIp₀ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop)

set_option hygiene false in
/-- The program of the tables of the input terms on the paired environment. -/
local notation "𝐩₁" => (tdP.comp (projectFirst (InputBits D) 𝔈𝔅))

set_option hygiene false in
/-- The program of the supports of the bent strips. -/
local notation "𝐩₂" => (routeFIp₂ X M r₀ Tb LB Gl toksP tagP dS frP trProgram)

set_option hygiene false in
/-- The number of the fibres of the readings on the paired environment. -/
local notation "𝐋₀" => (labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑).comp (projectFirst (InputBits D) 𝔈𝔅)

set_option hygiene false in
/-- The start of the supports of the bent strips. -/
local notation "𝐛₁" => (routeFIb₁ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP)

set_option hygiene false in
/-- The program of the ok fibres of the transports. -/
local notation "𝐩₃" => (routeFIp₃ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP toksP tagP dS frP
    enc
    ℓP
  okvProgram)

set_option hygiene false in
/-- The start of the word tables of the island cores. -/
local notation "𝐛₄" => (routeFIb₄ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP toksP tagP dS frP
    trProgram
  enc ℓP okvProgram)

set_option hygiene false in
/-- The program of the word tables of the island cores at their keys. -/
local notation "𝐩₄w" => (routeFIp₄w X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl
  KDP Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP toksP tagP dS frP
    trProgram
  enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt)

set_option hygiene false in
/-- The unions of the fibres of the top labels at the left outer identities. -/
local notation "𝐩₄ᵤ" => (routeFIp₄ᵤ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl
  KDP Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP toksP tagP dS frP
    trProgram
  enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt tabUP ℓUP)

set_option hygiene false in
/-- The program of the word tables of the island cores and the unions at the left outer identities. -/
local notation "𝐩₄" => (routeFIp₄ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP toksP tagP dS frP
    trProgram
  enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt tabUP ℓUP)

set_option hygiene false in
/-- The start of the segments of the island cores. -/
local notation "𝐛₅" => (routeFIb₅ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP
    htop tdP toksP tagP dS frP trProgram enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt tabUP
      ℓUP)

set_option hygiene false in
/-- The segments of the island cores. -/
local notation "𝐩₅" => (routeFIp₅ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP
    htop tdP toksP tagP dS frP trProgram enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt tabUP
      ℓUP startK offK islK coreK islCK inPtK outPtK ρ₀K σ₀K nbK nPK nCK CpK
  repBK dcodeK outLeftBK repOK)

set_option hygiene false in
/-- The six parts. -/
local notation "𝐏𝐒" => ([𝐩₀, 𝐩₁, 𝐩₂, 𝐩₃, 𝐩₄, 𝐩₅] : List (Program 𝔈𝔓 (FoldDefs r₀) 𝔈𝔓𝔅 (foldDefsBits r₀)))

set_option hygiene false in
/-- The paired environment of a context. -/
local notation "𝐄" x:max => (𝔼𝔓).run x

/-! ### The tables of the input terms -/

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

set_option hygiene false in
/-- The entries of the terms as a program. -/
local notation "𝐞𝐬𝐏" => (termEntriesProgram rangeTP wordP termPbProgram
  (kTermProgram 𝔞𝔯 𝔚 Kd.segment (Lg.append (Ls.append (dirSeg (arity := 𝔞𝔯) nb tokP isTrP dirP c₀)))))

set_option hygiene false in
/-- The tables of the input terms as a program. -/
local notation "𝐭𝐝𝐏" => (termDefsP (routeWordClasses X M hML hcol hrow)
  (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C))) (Fintype.equivFin 𝔊) okT gsL (slotCodeOf hrS)
  (pairCodeOf hrG) 𝐞𝐬𝐏 (labelsRdsProgram 𝔚 Kd.segment 𝔽𝟑) (restBaseProgram (labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑) [𝐰𝐭] 1)
  (labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑))

set_option hygiene false in
/-- The entries of the terms at a context. -/
local notation "𝐄𝐒" x:max => (termEntries (fun x => (rangeTP.run x).length) (fun x p => wordP.run (x, p))
  (fun x p => termPbProgram.run (x, p)) (fun x => (kTermProgram 𝔞𝔯 𝔚 Kd.segment
    (Lg.append (Ls.append (dirSeg (arity := 𝔞𝔯) nb tokP isTrP dirP c₀)))).run x) x)

set_option hygiene false in
/-- The places of the readings of the letters of a key at a context. -/
local notation "𝔰" x:max => fun t k o => posS ξS (fun t => yoffP.run (𝐄 x, t)) (fun t => offAtP.run (𝐄 x, t))
  (fun t k => farP.run (𝐄 x, (t, k))) (fun t k => dualP.run (𝐄 x, (t, k))) (readLP.run x) t k o

set_option hygiene false in
/-- The keys of the word tables of the island cores at a context. -/
local notation "𝐤𝐬" x:max => (coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)

set_option hygiene false in
/-- The parts between the word tables of the route and those of the island cores. -/
local notation "𝐒𝐝" x:max => (𝐩₁.run (𝐄 x) ++ (𝐩₂.run (𝐄 x) ++ 𝐩₃.run (𝐄 x)))



/-- **The relation of a definition of a fold lies in the domain.** -/
theorem foldRel_sub_dom {n d r : ℕ} {dom : (Fin n → Fin d) → Prop} {base : ℕ → (Fin n → Fin d) → Prop}
    {lab : ℕ → (Fin n → Fin d) → Fin r} (defs : FoldDefs r) (i : ℕ) (z : Fin n → Fin d)
    (h : FoldRel dom base lab defs i z) : dom z := by
  unfold FoldRel at h
  rw [List.getD_eq_getElem?_getD] at h
  rcases hg : (foldRels dom base lab [] defs)[i]? with _ | R
  · rw [hg] at h
    exact h.elim
  · rw [hg] at h
    exact foldRels_sub_dom base lab [] (fun _ hR => absurd hR List.not_mem_nil) defs R (List.mem_of_getElem? hg) z h

include e₀w psw hEw in
/-- **The tables of the listed keys lie at most at the empty definition** (Lemma 14.36; the premise `htab` of
`routeFI_hu`): when the table of a union at a key of offset `0` is the empty definition `𝐛₄ + |𝐩₄w|` and otherwise the
word table of the typed copy of the node of the key (`unionTabZP` over `unionTabProgram` at the start `𝐋₀` of the word tables
of the route), and the node of every listed key of positive offset is a node of the program. -/
theorem routeFI_htab (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b) (x : Input D)
    (hLN : ∀ i < (PP.run x).length,
      (LNP.run x).getD i false = true ↔ TabNodeLines 𝔗 (𝐗).letterOf (PP.run x) (M := M) i)
    (hSF : ∀ i < (PP.run x).length,
      (SFP.run x).getD i false = true ↔ TabNodeSorts 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) i)
    (wptP : Program (Input D) (List (Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C)))
      (InputBits D) (liftTableBits (Equiv.Perm (ClassVariant D DL DR C))))
    (ρLP : Program ((ℕ × Equiv.Perm (ClassVariant D DL DR C) × (ℕ × Bool) × ℕ) × 𝔈𝔓)
      (Equiv.Perm (ClassVariant D DL DR C)) (prodBitEncoding (stripSiteBits (prodBitEncoding NB BB)) 𝔈𝔓𝔅)
      (liftBits (Equiv.Perm (ClassVariant D DL DR C))))
    (htabUP : ∀ a e t m, tabUP.run ((a, e), (t, m)) =
      (unionTabZP (EvenProg.addP 𝐛₄ (SymPlGH.Record.Direct.CoreProg.lengthProgram 𝐩₄w))
        (unionTabProgram (projectFirst (InputBits D) 𝔈𝔅) wptP (labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑)
          (tabWidth (routeWordClasses X M hML hcol hrow) (Fintype.card (Equiv.Perm (ClassVariant D DL DR C)))
            (Fintype.card 𝔊)) (M.blocks * (routeWordClasses X M hML hcol hrow).classes) (Fintype.card 𝔊) ρLP)).run
        ((a, e), (t, m)))
    (hkey : ∀ a ∈ 𝐤𝐬 x, a.1 ≠ 0 → a.2.2.1.1 < (PP.run x).length) :
    ∀ a ∈ 𝐤𝐬 x, ∀ t < M.blocks * (routeWordClasses X M hML hcol hrow).classes, ∀ m,
      tabUP.run ((a, 𝐄 x), (t, m)) < 𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length + 1 := by
  intro a ha t ht m
  rw [htabUP, unionTabZP_run]
  split_ifs with h0
  · rw [EvenProg.addP_run, SymPlGH.Record.Direct.CoreProg.lengthProgram_run]
    exact Nat.lt_succ_self _
  have hC : 0 < (routeWordClasses X M hML hcol hrow).classes := by
    rcases Nat.eq_zero_or_pos (routeWordClasses X M hML hcol hrow).classes with h | h
    · rw [h, Nat.mul_zero] at ht
      omega
    · exact h
  obtain ⟨col, K, rfl⟩ : ∃ (col : Fin M.blocks) (K : Fin (routeWordClasses X M hML hcol hrow).classes),
      t = coreWtTOf col K := by
    refine ⟨⟨t / (routeWordClasses X M hML hcol hrow).classes, ?_⟩,
      ⟨t % (routeWordClasses X M hML hcol hrow).classes, Nat.mod_lt _ hC⟩, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hC]
      exact ht
    · simp only [coreWtTOf]
      exact (Nat.div_add_mod' t _).symm
  rw [unionTabProgram_tabIdx (projectFirst (InputBits D) 𝔈𝔅) wptP (labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑) _ _ _ ρLP
    (routeWordClasses X M hML hcol hrow) (Fintype.equivFin 𝔊) a (𝐄 x) m col K rfl rfl]
  have hx : (projectFirst (InputBits D) 𝔈𝔅).run (𝐄 x) = x := by
    rw [pairEnvProgram_run, projectFirst_run]
  rw [hx]
  have h := routeCoreWt_tabIdx_lt (X := X) (M := M) (hML := hML) (hcol := hcol) (hrow := hrow) (arity := 𝔞𝔯)
    (stP := stP) (cutsP := cutsP) (NTP := NTP) (KDP := KDP) (S := S) (st := st) (mk := mk) (letterCup := letterCup)
    (PP := PP) (MKP := MKP) (WP := WP) (hpos₀ := hpos₀) (hMK := hMK) (hWP := hWP) (hrS := hrS) (hrG := hrG)
    (dflt := dfl) (e₀ := e₀w) (ps := psw) (hE := hEw) (K := Kd.segment) (F := 𝔽𝟑) x (hkey a ha h0)
    ((((wptP.run x).getD a.2.2.1.1 (1, 1)).1)⁻¹ * ρLP.run (a, 𝐄 x)) true (ρLP.run (a, 𝐄 x))
    ((Fintype.equivFin 𝔊).symm m) col K
  have hb₄ : 𝐛₄.run (𝐄 x) = (𝔽𝕀𝔹 x).length + (𝔇 x).length + (𝐒𝐝 x).length :=
    routeFI_b₄_eq (hst := hst) (hcutsP := hcutsP) (hb := hb) (x := x) (hLN := hLN) (hSF := hSF) ..
  have hL₀ := length_fibreDefs_labels 𝔚 Kd.segment 𝔽𝟑 x
  have hlt : tabIdx (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
      (Fintype.equivFin 𝔊) ((labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑).run x)
      (typedAddr a.2.2.1.1 ((((wptP.run x).getD a.2.2.1.1 (1, 1)).1)⁻¹ * ρLP.run (a, 𝐄 x))) true
      (ρLP.run (a, 𝐄 x)) ((Fintype.equivFin 𝔊).symm m) col K <
      (labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑).run x + (𝔇 x).length := h
  unfold typedAddr at hlt
  omega

/-- **The label of every listed key is a congruence on each of its tables** (Lemma 14.36; the premise `hcong` of
`routeFI_hu`, `labelCongruence_of_code_top`): at a key of offset `0` the table is the empty definition; at a key of
positive offset the label of the key `i` is, at every tuple, the injective code `enc` of the label `topK i`, a label
congruence on the domain. -/
theorem routeFI_hcong (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b) (x : Input D)
    (hLN : ∀ i < (PP.run x).length,
      (LNP.run x).getD i false = true ↔ TabNodeLines 𝔗 (𝐗).letterOf (PP.run x) (M := M) i)
    (hSF : ∀ i < (PP.run x).length,
      (SFP.run x).getD i false = true ↔ TabNodeSorts 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) i)
    (hz : ∀ a t m, a.1 = 0 → tabUP.run ((a, 𝐄 x), (t, m)) = 𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length)
    {Q : Type} (topK : ℕ → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → Q)
    (encK : Q → Fin r₀) (henc : Function.Injective encK)
    (hlabK : ∀ i < (𝐤𝐬 x).length, ((𝐤𝐬 x).getD i (0, 1, (0, false), 0)).1 ≠ 0 → ∀ z,
      (𝕃𝔸𝔹 x) (ℓUP.run ((𝐤𝐬 x).getD i (0, 1, (0, false), 0), 𝐄 x)) z = encK (topK i z))
    (htopK : ∀ i < (𝐤𝐬 x).length, ((𝐤𝐬 x).getD i (0, 1, (0, false), 0)).1 ≠ 0 →
      LabelCongruence op (𝔻ₘ x) (topK i)) :
    ∀ i < (𝐤𝐬 x).length, ∀ t < M.blocks * (routeWordClasses X M hML hcol hrow).classes,
      ∀ m : Fin (Fintype.card 𝔊),
        LabelCongruence op (FoldRel (𝔻ₘ x) (fun _ _ => False) (𝕃𝔸𝔹 x)
          (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))
          (tabUP.run (((𝐤𝐬 x).getD i (0, 1, (0, false), 0), 𝐄 x), (t, m))))
          ((𝕃𝔸𝔹 x) (ℓUP.run ((𝐤𝐬 x).getD i (0, 1, (0, false), 0), 𝐄 x))) := by
  intro i hi t _ m
  obtain h0 | h0 := Classical.em (((𝐤𝐬 x).getD i (0, 1, (0, false), 0)).1 = 0)
  · have h₀ : (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))[𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length]? =
        some ([], none) :=
      routeFI_emptyAt (hst := hst) (hcutsP := hcutsP) (hb := hb) (x := x) (hLN := hLN) (hSF := hSF) ..
    rw [hz _ t m h0]
    exact labelCongruence_of_not _ (foldRel_not_of_empty _ h₀) _
  · have hl := hlabK i hi h0
    have ht := htopK i hi h0
    have hR : ∀ z, FoldRel (𝔻ₘ x) (fun _ _ => False) (𝕃𝔸𝔹 x)
        (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))
        (tabUP.run (((𝐤𝐬 x).getD i (0, 1, (0, false), 0), 𝐄 x), (t, m))) z → (𝔻ₘ x) z :=
      fun z hz => by with_reducible exact foldRel_sub_dom _ _ z hz
    with_reducible exact labelCongruence_of_code_top hR hl henc ht

include e₀w psw hEw in
/-- **The relation of every union is preserved** (Lemma 14.36; the premise `hclosed` of `routeFI_hu`): at a key of
offset `0` the union is empty; at a key of positive offset the label of the key `i` reads the member `g i z` of the
tuple (`routeFI_unionRel`), and the domain where the table of the key at the member of the tuple holds is the relation
`P i t`, preserved by the operation. -/
theorem routeFI_hclosed (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b) (x : Input D)
    (hLN : ∀ i < (PP.run x).length,
      (LNP.run x).getD i false = true ↔ TabNodeLines 𝔗 (𝐗).letterOf (PP.run x) (M := M) i)
    (hSF : ∀ i < (PP.run x).length,
      (SFP.run x).getD i false = true ↔ TabNodeSorts 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) i)
    (htab : ∀ a ∈ 𝐤𝐬 x, ∀ t < M.blocks * (routeWordClasses X M hML hcol hrow).classes, ∀ m,
      tabUP.run ((a, 𝐄 x), (t, m)) < 𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length + 1)
    (hz : ∀ a t m, a.1 = 0 → tabUP.run ((a, 𝐄 x), (t, m)) = 𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length)
    (g : ℕ → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → 𝔊)
    (hcode : ∀ i (hi : i < (𝐤𝐬 x).length), ((𝐤𝐬 x)[i]).1 ≠ 0 → ∀ z, (𝔻ₘ x) z → ∀ m,
      (𝕃𝔸𝔹 x) (ℓUP.run ((𝐤𝐬 x)[i], 𝐄 x)) z = pairCodeOf hrG ((Fintype.equivFin 𝔊).symm m) ↔
        m = Fintype.equivFin 𝔊 (g i z))
    (P : ℕ → ℕ → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → Prop)
    (hP : ∀ i (hi : i < (𝐤𝐬 x).length), ((𝐤𝐬 x)[i]).1 ≠ 0 →
      ∀ t < M.blocks * (routeWordClasses X M hML hcol hrow).classes, ∀ z,
      ((𝔻ₘ x) z ∧ ∃ μ : 𝔊, FoldRel (𝔻ₘ x) (fun _ _ => False) (𝕃𝔸𝔹 x)
        (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))
        (tabUP.run (((𝐤𝐬 x)[i], 𝐄 x), (t, Fintype.equivFin 𝔊 μ))) z ∧ μ = g i z) ↔ P i t z)
    (hpres : ∀ i (hi : i < (𝐤𝐬 x).length), ((𝐤𝐬 x)[i]).1 ≠ 0 →
      ∀ t < M.blocks * (routeWordClasses X M hML hcol hrow).classes, PreservesRelation op (P i t)) :
    ∀ i < (𝐤𝐬 x).length, ∀ t < M.blocks * (routeWordClasses X M hML hcol hrow).classes,
      PreservesRelation op (FoldRel (𝔻ₘ x) (fun _ _ => False) (𝕃𝔸𝔹 x)
        (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))
        (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length + 1 +
          (i * (M.blocks * (routeWordClasses X M hML hcol hrow).classes) + t) * (Fintype.card 𝔊 + 1) +
          Fintype.card 𝔊)) := by
  intro i hi t ht
  obtain h0 | h0 := Classical.em (((𝐤𝐬 x)[i]).1 = 0)
  · have hE : ∀ z, ¬ FoldRel (𝔻ₘ x) (fun _ _ => False) (𝕃𝔸𝔹 x)
        (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))
        (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length + 1 +
          (i * (M.blocks * (routeWordClasses X M hML hcol hrow).classes) + t) * (Fintype.card 𝔊 + 1) +
          Fintype.card 𝔊) z := (fun z => routeFI_unionEmpty (hst := hst) (hcutsP := hcutsP) (hb := hb)
      (x := x) (hLN := hLN) (hSF := hSF) (htab := htab) (hi := hi) (ht := ht) (hz := fun m => hz _ t m h0) (z := z)
      (e₀w := e₀w) (psw := psw) (hEw := hEw) (ℓUP := ℓUP) (startK := startK) (offK := offK) (islK := islK)
        (coreK := coreK) (islCK := islCK) (inPtK := inPtK) (outPtK := outPtK) (ρ₀K := ρ₀K) (σ₀K := σ₀K) (nbK := nbK)
        (nPK := nPK) (nCK := nCK) (CpK := CpK) (repBK := repBK) (dcodeK := dcodeK) (outLeftBK := outLeftBK)
        (repOK := repOK))
    intro a _ _ ha
    exfalso
    with_reducible exact absurd ha (hE a)
  have e : FoldRel (𝔻ₘ x) (fun _ _ => False) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))
      (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length + 1 +
        (i * (M.blocks * (routeWordClasses X M hML hcol hrow).classes) + t) * (Fintype.card 𝔊 + 1) +
        Fintype.card 𝔊) = P i t := by
    funext z
    apply propext
    rw [routeFI_unionRel (hst := hst) (hcutsP := hcutsP) (hb := hb) (x := x) (hLN := hLN) (hSF := hSF)
      (htab := htab) (hi := hi) (ht := ht) (g := g i) (hcode := hcode i hi h0) (z := z)
      (e₀w := e₀w) (psw := psw) (hEw := hEw) (ℓUP := ℓUP) (startK := startK) (offK := offK) (islK := islK)
        (coreK := coreK) (islCK := islCK) (inPtK := inPtK) (outPtK := outPtK) (ρ₀K := ρ₀K) (σ₀K := σ₀K) (nbK := nbK)
        (nPK := nPK) (nCK := nCK) (CpK := CpK) (repBK := repBK) (dcodeK := dcodeK) (outLeftBK := outLeftBK)
        (repOK := repOK)]
    exact hP i hi h0 t ht z
  rw [e]
  exact hpres i hi h0 t ht

end Route

end SymPlGH.Record.Direct
