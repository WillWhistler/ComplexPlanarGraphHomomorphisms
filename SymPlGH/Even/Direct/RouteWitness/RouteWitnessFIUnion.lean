module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessFICoreLb
public import SymPlGH.Evaluation.Summation.UnionFibreMember
public import SymPlGH.Evaluation.Odd.Record.UnionEmptyFacts

/-!
# The unions of the fibres of the top labels at the route

See Lemma 14.36, with the definitions by unions and by
fibres of Lemmas 12.4 and 12.5 and the programs of the record of Theorem 14.1.

The unions of the fibres of the top labels at the left outer identities (`𝐩₄ᵤ`) follow the word tables of the island
cores in the definitions of the fold: they are the block of the definitions at the start `𝐛₄ + |𝐩₄w|`
(`routeFI_unionBlk`), the empty definition (`routeFI_emptyAt`) followed by the unions at the keys
(`routeFI_unionBlk₁`). So the facts of the fold at the unions (the premise `hu` of `routeFI_hcw`) follow from the tables
being at most the empty definition, the closure of every union and the label congruences of the fibres on their tables
(`routeFI_hu`); the union at a key and a table is the domain where the table at the member of the tuple holds, when the
label of the key reads the member (`routeFI_unionRel`), and it is empty when its tables are the empty definition
(`routeFI_unionEmpty`).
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


/-- **The unions of the fibres of the top labels are the block after the word tables of the island cores**
(Lemma 14.36): the definitions of the fold from `𝐛₄ + |𝐩₄w|` on, as many as the unions, are the unions. -/
theorem routeFI_unionBlk (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b) (x : Input D)
    (hLN : ∀ i < (PP.run x).length,
      (LNP.run x).getD i false = true ↔ TabNodeLines 𝔗 (𝐗).letterOf (PP.run x) (M := M) i)
    (hSF : ∀ i < (PP.run x).length,
      (SFP.run x).getD i false = true ↔ TabNodeSorts 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) i) :
    ((𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x))).drop
        (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length)).take (𝐩₄ᵤ.run (𝐄 x)).length = 𝐩₄ᵤ.run (𝐄 x) := by
  have hb₄ : 𝐛₄.run (𝐄 x) = (𝔽𝕀𝔹 x).length + (𝔇 x).length + (𝐒𝐝 x).length :=
    routeFI_b₄_eq (hst := hst) (hcutsP := hcutsP) (hb := hb) (x := x) (hLN := hLN) (hSF := hSF) ..
  have hp₄ : 𝐩₄.run (𝐄 x) = 𝐩₄w.run (𝐄 x) ++ 𝐩₄ᵤ.run (𝐄 x) := EvenProg.appP_run _ _ _
  have hL : 𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)) =
      (𝔽𝕀𝔹 x ++ 𝔇 x ++ 𝐒𝐝 x ++ 𝐩₄w.run (𝐄 x)) ++ (𝐩₄ᵤ.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)) := by
    rw [hp₄]
    simp only [List.append_assoc]
  rw [hL, List.drop_left' (by simp only [List.length_append] at hb₄ ⊢; omega), List.take_left' rfl]

/-- **The unions of the fibres of the top labels are the empty definition and the unions at their keys**: the
program of the unions runs the empty definition, then the unions at the keys placed after it. -/
theorem routeFI_p₄ᵤ_run (x : Input D) :
    𝐩₄ᵤ.run (𝐄 x) = [([], none)] ++ unionBlocks (Fintype.card 𝔊)
      (M.blocks * (routeWordClasses X M hML hcol hrow).classes)
      (fun a t m => tabUP.run ((a, 𝐄 x), (t, m))) (fun a => ℓUP.run (a, 𝐄 x))
      (fun i => pairCodeOf hrG ((Fintype.equivFin 𝔊).symm i)) (0, 1, (0, false), 0)
      ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)) (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length + 1) := by
  simp only [routeFIp₄ᵤ, EvenProg.appP_run, constant_run, unionBlocksProgram_run, EvenProg.addP_run,
    SymPlGH.Record.Direct.CoreProg.lengthProgram_run]

/-- **The empty definition at the start of the unions** (Lemma 14.36): the definition `𝐛₄ + |𝐩₄w|` of the fold is the
empty definition. -/
theorem routeFI_emptyAt (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b) (x : Input D)
    (hLN : ∀ i < (PP.run x).length,
      (LNP.run x).getD i false = true ↔ TabNodeLines 𝔗 (𝐗).letterOf (PP.run x) (M := M) i)
    (hSF : ∀ i < (PP.run x).length,
      (SFP.run x).getD i false = true ↔ TabNodeSorts 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) i) :
    (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))[𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length]? =
      some ([], none) := by
  have hblk : ((𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x))).drop
      (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length)).take (𝐩₄ᵤ.run (𝐄 x)).length = 𝐩₄ᵤ.run (𝐄 x) :=
    routeFI_unionBlk (hst := hst) (hcutsP := hcutsP) (hb := hb) (x := x) (hLN := hLN) (hSF := hSF) ..
  rw [routeFI_p₄ᵤ_run] at hblk
  exact (drop_take_cons_block _ _ _ _ hblk).1

set_option maxHeartbeats 1500000 in
/-- **The facts of the fold at the unions of the fibres of the top labels** (Lemma 14.36; the premise `hu` of
`routeFI_hcw`): when the tables of the listed keys lie at most at the empty definition, the relation of every union is
preserved and the label of every key is a congruence on each of its tables. -/
theorem routeFI_hu (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b) (x : Input D)
    (hLN : ∀ i < (PP.run x).length,
      (LNP.run x).getD i false = true ↔ TabNodeLines 𝔗 (𝐗).letterOf (PP.run x) (M := M) i)
    (hSF : ∀ i < (PP.run x).length,
      (SFP.run x).getD i false = true ↔ TabNodeSorts 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) i)
    (htab : ∀ a ∈ (coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x),
      ∀ t < M.blocks * (routeWordClasses X M hML hcol hrow).classes, ∀ m,
      tabUP.run ((a, 𝐄 x), (t, m)) < 𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length + 1)
    (hclosed : ∀ i < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)).length,
      ∀ t < M.blocks * (routeWordClasses X M hML hcol hrow).classes,
        PreservesRelation op (FoldRel (𝔻ₘ x) (fun _ _ => False) (𝕃𝔸𝔹 x)
          (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))
          (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length + 1 +
            (i * (M.blocks * (routeWordClasses X M hML hcol hrow).classes) + t) * (Fintype.card 𝔊 + 1) +
            Fintype.card 𝔊)))
    (hcong : ∀ i < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)).length,
      ∀ t < M.blocks * (routeWordClasses X M hML hcol hrow).classes, ∀ m : Fin (Fintype.card 𝔊),
        LabelCongruence op (FoldRel (𝔻ₘ x) (fun _ _ => False) (𝕃𝔸𝔹 x)
          (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))
          (tabUP.run ((((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)).getD i (0, 1, (0, false), 0),
            𝐄 x), (t, m))))
          ((𝕃𝔸𝔹 x) (ℓUP.run (((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)).getD i
            (0, 1, (0, false), 0), 𝐄 x)))) :
    PreFacts op (𝔻ₘ x) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))
      (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length) (𝐩₄ᵤ.run (𝐄 x)) := by
  have hblk₀ : ((𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x))).drop
      (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length)).take (𝐩₄ᵤ.run (𝐄 x)).length = 𝐩₄ᵤ.run (𝐄 x) :=
    routeFI_unionBlk (hst := hst) (hcutsP := hcutsP) (hb := hb) (x := x) (hLN := hLN) (hSF := hSF) ..
  rw [routeFI_p₄ᵤ_run] at hblk₀
  have h₀ := (drop_take_cons_block _ _ _ _ hblk₀).1
  rw [routeFI_p₄ᵤ_run]
  exact preFacts_empty_unionBlocks (op := op) (dom := 𝔻ₘ x) (lab := 𝕃𝔸𝔹 x) _ _ _ _ _ _ _ _ _ h₀ htab hclosed hcong

/-- **The unions at their keys are the block after the empty definition** (Lemma 14.36): the definitions of the fold
from `𝐛₄ + |𝐩₄w| + 1` on, as many as the unions at the keys, are the unions. -/
theorem routeFI_unionBlk₁ (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b) (x : Input D)
    (hLN : ∀ i < (PP.run x).length,
      (LNP.run x).getD i false = true ↔ TabNodeLines 𝔗 (𝐗).letterOf (PP.run x) (M := M) i)
    (hSF : ∀ i < (PP.run x).length,
      (SFP.run x).getD i false = true ↔ TabNodeSorts 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) i) :
    ((𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x))).drop
        (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length + 1)).take
        (((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)).length *
          (M.blocks * (routeWordClasses X M hML hcol hrow).classes) * (Fintype.card 𝔊 + 1)) =
      unionBlocks (Fintype.card 𝔊) (M.blocks * (routeWordClasses X M hML hcol hrow).classes)
        (fun a t m => tabUP.run ((a, 𝐄 x), (t, m))) (fun a => ℓUP.run (a, 𝐄 x))
        (fun i => pairCodeOf hrG ((Fintype.equivFin 𝔊).symm i)) (0, 1, (0, false), 0)
        ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))
        (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length + 1) := by
  have hblk : ((𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x))).drop
      (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length)).take (𝐩₄ᵤ.run (𝐄 x)).length = 𝐩₄ᵤ.run (𝐄 x) :=
    routeFI_unionBlk (hst := hst) (hcutsP := hcutsP) (hb := hb) (x := x) (hLN := hLN) (hSF := hSF) ..
  rw [routeFI_p₄ᵤ_run] at hblk
  have h := (drop_take_cons_block _ _ _ _ hblk).2
  rw [length_unionBlocks] at h
  exact h

/-- **The union at a key and a table is the table at the member of the tuple** (Lemma 14.36):
where the label of the key `i` at a tuple of the domain is the code of a value exactly at the number of the member
`g z`, the relation of the fold at the union of the key and the table `t` is the domain where the table of the key at
`t` and the member `g z` holds. -/
theorem routeFI_unionRel (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b) (x : Input D)
    (hLN : ∀ i < (PP.run x).length,
      (LNP.run x).getD i false = true ↔ TabNodeLines 𝔗 (𝐗).letterOf (PP.run x) (M := M) i)
    (hSF : ∀ i < (PP.run x).length,
      (SFP.run x).getD i false = true ↔ TabNodeSorts 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) i)
    (htab : ∀ a ∈ (coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x),
      ∀ t < M.blocks * (routeWordClasses X M hML hcol hrow).classes, ∀ m,
      tabUP.run ((a, 𝐄 x), (t, m)) < 𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length + 1)
    {i t : ℕ} (hi : i < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)).length)
    (ht : t < M.blocks * (routeWordClasses X M hML hcol hrow).classes)
    (g : (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → 𝔊)
    (hcode : ∀ z, (𝔻ₘ x) z → ∀ m, (𝕃𝔸𝔹 x) (ℓUP.run (((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))[i],
      𝐄 x)) z = pairCodeOf hrG ((Fintype.equivFin 𝔊).symm m) ↔ m = Fintype.equivFin 𝔊 (g z))
    (z : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) :
    FoldRel (𝔻ₘ x) (fun _ _ => False) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))
        (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length + 1 +
          (i * (M.blocks * (routeWordClasses X M hML hcol hrow).classes) + t) * (Fintype.card 𝔊 + 1) +
          Fintype.card 𝔊) z ↔
      (𝔻ₘ x) z ∧ ∃ μ : 𝔊, FoldRel (𝔻ₘ x) (fun _ _ => False) (𝕃𝔸𝔹 x)
        (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))
        (tabUP.run ((((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))[i], 𝐄 x),
          (t, Fintype.equivFin 𝔊 μ))) z ∧ μ = g z := by
  have hblk : ((𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x))).drop
        (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length + 1)).take
        (((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)).length *
          (M.blocks * (routeWordClasses X M hML hcol hrow).classes) * (Fintype.card 𝔊 + 1)) =
      unionBlocks (Fintype.card 𝔊) (M.blocks * (routeWordClasses X M hML hcol hrow).classes)
        (fun a t m => tabUP.run ((a, 𝐄 x), (t, m))) (fun a => ℓUP.run (a, 𝐄 x))
        (fun i => pairCodeOf hrG ((Fintype.equivFin 𝔊).symm i)) (0, 1, (0, false), 0)
        ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))
        (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length + 1) :=
    routeFI_unionBlk₁ (hst := hst) (hcutsP := hcutsP) (hb := hb) (x := x) (hLN := hLN) (hSF := hSF) ..
  have hlen : 𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length + 1 +
      ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)).length *
        (M.blocks * (routeWordClasses X M hML hcol hrow).classes) * (Fintype.card 𝔊 + 1) ≤
      (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x))).length := by
    have hb₄ : 𝐛₄.run (𝐄 x) = (𝔽𝕀𝔹 x).length + (𝔇 x).length + (𝐒𝐝 x).length :=
      routeFI_b₄_eq (hst := hst) (hcutsP := hcutsP) (hb := hb) (x := x) (hLN := hLN) (hSF := hSF) ..
    have hp₄ : 𝐩₄.run (𝐄 x) = 𝐩₄w.run (𝐄 x) ++ 𝐩₄ᵤ.run (𝐄 x) := EvenProg.appP_run _ _ _
    have hl := congrArg List.length (show 𝐩₄ᵤ.run (𝐄 x) = _ from routeFI_p₄ᵤ_run (x := x) ..)
    rw [List.length_append, List.length_singleton, length_unionBlocks] at hl
    simp only [List.length_append] at hb₄
    simp only [List.length_append, hp₄]
    omega
  exact foldRel_unionBlocks_member _ _ _ _ _ _ _ _ _ _ _ _ hblk hlen htab hi ht (Fintype.equivFin 𝔊) g hcode z

/-- **A union at a key whose tables are the empty definition is empty** (Lemma 14.36): at a key `i` all of whose tables
at `t` are the empty definition `𝐛₄ + |𝐩₄w|`, the relation of the union of the key at `t` is empty. -/
theorem routeFI_unionEmpty (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b) (x : Input D)
    (hLN : ∀ i < (PP.run x).length,
      (LNP.run x).getD i false = true ↔ TabNodeLines 𝔗 (𝐗).letterOf (PP.run x) (M := M) i)
    (hSF : ∀ i < (PP.run x).length,
      (SFP.run x).getD i false = true ↔ TabNodeSorts 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) i)
    (htab : ∀ a ∈ (coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x),
      ∀ t < M.blocks * (routeWordClasses X M hML hcol hrow).classes, ∀ m,
      tabUP.run ((a, 𝐄 x), (t, m)) < 𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length + 1)
    {i t : ℕ} (hi : i < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)).length)
    (ht : t < M.blocks * (routeWordClasses X M hML hcol hrow).classes)
    (hz : ∀ m, tabUP.run ((((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))[i], 𝐄 x), (t, m)) =
      𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length)
    (z : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) :
    ¬ FoldRel (𝔻ₘ x) (fun _ _ => False) (𝕃𝔸𝔹 x) (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)))
        (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length + 1 +
          (i * (M.blocks * (routeWordClasses X M hML hcol hrow).classes) + t) * (Fintype.card 𝔊 + 1) +
          Fintype.card 𝔊) z := by
  have hblk : ((𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x))).drop
        (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length + 1)).take
        (((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)).length *
          (M.blocks * (routeWordClasses X M hML hcol hrow).classes) * (Fintype.card 𝔊 + 1)) =
      unionBlocks (Fintype.card 𝔊) (M.blocks * (routeWordClasses X M hML hcol hrow).classes)
        (fun a t m => tabUP.run ((a, 𝐄 x), (t, m))) (fun a => ℓUP.run (a, 𝐄 x))
        (fun i => pairCodeOf hrG ((Fintype.equivFin 𝔊).symm i)) (0, 1, (0, false), 0)
        ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x))
        (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length + 1) :=
    routeFI_unionBlk₁ (hst := hst) (hcutsP := hcutsP) (hb := hb) (x := x) (hLN := hLN) (hSF := hSF) ..
  have hblk₀ : ((𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x))).drop
      (𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length)).take (𝐩₄ᵤ.run (𝐄 x)).length = 𝐩₄ᵤ.run (𝐄 x) :=
    routeFI_unionBlk (hst := hst) (hcutsP := hcutsP) (hb := hb) (x := x) (hLN := hLN) (hSF := hSF) ..
  rw [routeFI_p₄ᵤ_run] at hblk₀
  have h₀ := (drop_take_cons_block _ _ _ _ hblk₀).1
  have hlen : 𝐛₄.run (𝐄 x) + (𝐩₄w.run (𝐄 x)).length + 1 +
      ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x)).length *
        (M.blocks * (routeWordClasses X M hML hcol hrow).classes) * (Fintype.card 𝔊 + 1) ≤
      (𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x))).length := by
    have hb₄ : 𝐛₄.run (𝐄 x) = (𝔽𝕀𝔹 x).length + (𝔇 x).length + (𝐒𝐝 x).length :=
      routeFI_b₄_eq (hst := hst) (hcutsP := hcutsP) (hb := hb) (x := x) (hLN := hLN) (hSF := hSF) ..
    have hp₄ : 𝐩₄.run (𝐄 x) = 𝐩₄w.run (𝐄 x) ++ 𝐩₄ᵤ.run (𝐄 x) := EvenProg.appP_run _ _ _
    have hl := congrArg List.length (show 𝐩₄ᵤ.run (𝐄 x) = _ from routeFI_p₄ᵤ_run (x := x) ..)
    rw [List.length_append, List.length_singleton, length_unionBlocks] at hl
    simp only [List.length_append] at hb₄
    simp only [List.length_append, hp₄]
    omega
  refine foldRel_unionBlocks_not_of_empty _ _ _ _ _ _ _ _ _ hblk hlen htab hi ht (fun m z' => ?_) z
  simp only [hz m]
  exact foldRel_not_of_empty _ h₀ z'

end Route

end SymPlGH.Record.Direct
