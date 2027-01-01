module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessFICorePlace
public import SymPlGH.Even.Direct.RouteCore.RouteCoreBlockProgs

/-!
# The segments of the island cores at the programs of the data of the blocks

See Lemmas 14.36 and 14.37, read in the labelled frame of Lemmas 13.25 and 14.37.

When the block programs of the sixth part are `routeCoreBlockProgs` at keyed programs `Kp` (the kinds of the nodes
read on the environment), and the programs of the tensor products read the pairs of directions of a function at every
tensor product of the text, the sixth part is the segments of the cores visited by the walk of the text at the data of
the keyed programs at the tokens of the environment (`routeFI_p₅_coreSegsProg`): the block functions are those of the
programs, the same for every core. Read at the input and an environment of the walk, the segment of every core lies at
its index in the definitions of the fold (`routeFI_corePlaceProg`, `routeFI_corePlaceProg_le`), and the definitions
name earlier definitions when the segments of the cores do (`routeFI_preRefsProg`).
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

/-- **The sixth part is the segments of the visited cores at the data of the keyed programs** (Lemmas 14.36 and 14.37;
`routeFI_p₅_coreSegsEnv` with `routeCoreBlockProgs_spec`): when the block programs are `routeCoreBlockProgs` at the
keyed programs `Kp` (`hCp`), the programs of the kinds of the labels read the kinds (`hlocL`, `hstripL`, `hleafL`), and
the programs of the tensor products read `tensPairs`, `tensDir` at every tensor product of the text (`htP`, `htD`), the
sixth part is the segments of the cores of the walk of the text at the block functions of `Kp` read at the paired
environment. -/
theorem routeFI_p₅_coreSegsProg (x : Input D) (c : CExpr (𝐂₀.datum 𝐟 𝐜).signature) (P₀ : DecoProgram)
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
      (H := Equiv.Perm (ClassVariant D DL DR C)) (d := textLabelCount (routeTDatum X)) islandTokProgram carriesC))
    (hcoreK : coreK = pairProgProgram (InputBits D) 𝔈𝔅 (EvenProg.islELP Tb LB Gl (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) islandTokProgram))
    (hislCK : islCK = pairProgProgram (InputBits D) 𝔈𝔅 (routeIslOccP (Tb := Tb) (LB := LB) (Gl := Gl) (R₀ := 𝐂₀.datum 𝐟 𝐜)
      (H := Equiv.Perm (ClassVariant D DL DR C)) (d := textLabelCount (routeTDatum X)) leafTokP carriesC))
    (hinPt : inPtK = pairProgProgram (InputBits D) 𝔈𝔅 (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)))))
    (houtPt : outPtK = pairProgProgram (InputBits D) 𝔈𝔅 (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)))))
    (locLP stripLP leafLP : Program ℕ Bool NB BB) (hlocL : ∀ l, locLP.run l = localL l)
    (hstripL : ∀ l, stripLP.run l = stripL l) (hleafL : ∀ l, leafLP.run l = leafL l)
    (Kp : CoreKeyedProgs 𝔈𝔓𝔅 (Equiv.Perm (ClassVariant D DL DR C)) nbK nPK nCK) (β₀P : Program 𝔈𝔓 ℕ 𝔈𝔓𝔅 NB)
    (wordTP : Program (𝔈𝔓 × ℕ) Bool (prodBitEncoding 𝔈𝔓𝔅 NB) BB)
    (hCp : CpK = routeCoreBlockProgs Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
      (routeTDatum X)) code₀
      locLP stripLP leafLP (InputBits D) eA' toksP tagP startK offK islK inPtK outPtK coreK ρ₀K σ₀K islCK nbK nPK nCK
      Kp β₀P wordTP)
    (tensPairs : CExpr (𝐂₀.datum 𝐟 𝐜).signature → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D
      DL DR C) → List (Fin nPK × Fin nPK))
    (tensDir : CExpr (𝐂₀.datum 𝐟 𝐜).signature → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D
      DL DR C) → Fin nPK → List (Fin nPK × Fin nPK))
    (htP : ∀ s q v, SubAt c 0 0 s q v → coreKind localL stripL leafL s = .tensor → ∀ (ρ σ : Equiv.Perm (ClassVariant D
      DL DR C)),
      Kp.tensPairsK.run (𝐄 x, (EvenProg.rootAt q s, offK.run (𝐄 x, q), ρ, σ)) = tensPairs s (offK.run (𝐄 x, q)) ρ σ)
    (htD : ∀ s q v, SubAt c 0 0 s q v → coreKind localL stripL leafL s = .tensor → ∀ (ρ σ : Equiv.Perm (ClassVariant D
      DL DR C)) r,
      Kp.tensDirK.run (𝐄 x, ((EvenProg.rootAt q s, offK.run (𝐄 x, q), ρ, σ), r)) =
        tensDir s (offK.run (𝐄 x, q)) ρ σ r) :
    𝐩₅.run (𝐄 x) = coreSegs (EvenProg.inPC 𝔗 𝐗 (eraseDecorated P₀)) (EvenProg.outPC 𝔗 𝐗 (eraseDecorated P₀))
      carriesC (coreWidth nbK nPK nCK) (isLeafC leafL)
      (coreBlkC localL stripL leafL nbK nPK nCK (Kp.locSupG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K
        σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (tokOfBlockGP 𝔈𝔓𝔅 eA' toksP tagP startK
          offK islK inPtK outPtK coreK ρ₀K σ₀K islCK nbK nPK nCK β₀P) (𝐄 x))
        (Kp.locDirG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP
          startK islK inPtK outPtK ρ₀K σ₀K) (tokOfBlockGP 𝔈𝔓𝔅 eA' toksP tagP startK offK islK inPtK outPtK coreK ρ₀K
            σ₀K islCK nbK nPK nCK β₀P) (𝐄 x)) (Kp.wtIdxG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K
              σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (tokOfOffProgram 𝔈𝔓𝔅 eA' toksP offK
                wordTP) (𝐄 x)) repBK
        (Kp.sLabG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK
          islK inPtK outPtK ρ₀K σ₀K) (tokOfBlockGP 𝔈𝔓𝔅 eA' toksP tagP startK offK islK inPtK outPtK coreK ρ₀K σ₀K
            islCK nbK nPK nCK β₀P) (𝐄 x)) dcodeK)
      (coreBlkT localL stripL leafL nbK nPK nCK tensPairs tensDir outLeftBK repOK)
      (coreBlkL localL stripL leafL nbK nPK nCK (Kp.lSupG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K
        σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (𝐄 x)) (Kp.lDirG (coreTokProgram 𝔈𝔓𝔅 eA' toksP
          tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (𝐄 x))
        (Kp.lOutG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK
          islK inPtK outPtK ρ₀K σ₀K) (𝐄 x)) (Kp.idIdxG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K)
            (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (tokOfOffProgram 𝔈𝔓𝔅 eA' toksP offK wordTP) (𝐄
              x)))
      (fun a => offK.run (𝐄 x, a))
      (visitedCores (EvenProg.inPC 𝔗 𝐗 (eraseDecorated P₀)) (EvenProg.outPC 𝔗 𝐗 (eraseDecorated P₀)) carriesC
        isIslandC c ρ₀K σ₀K) (𝐛₅.run (𝐄 x)) := by
  have he : (EvenProg.envLP Tb LB Gl 𝔗 𝐗 letterP letter_run (textLabelCode (routeTDatum X)) act_e code₀).run
      (((c, P₀), []), b) = (𝔼).run x := (routeWalkEnvProgram_run Tb LB Gl _ _ _ 𝔗 act_e (InputBits D) envInP 𝐗 letterP
        letter_run (textLabelCode (routeTDatum X)) code₀ x c P₀ b henv).symm
  have hE : 𝐄 x = (x, (𝔼).run x) := pairEnvProgram_run (InputBits D) 𝔈𝔅 𝔼 x
  refine routeFI_p₅_coreSegsEnv (X := X) (M := M) (hML := hML) (hcol := hcol) (hrow := hrow) (hrd := hrd) (hrL := hrL)
    (op := op)
    (hop := hop) (couponOutL := couponOutL) (carries := carries) (closeL := closeL) (st := st) (RW := RW)
    (harity := harity) (r₀ := r₀) (hqr := hqr) (dfl := dfl) (KDP := KDP) (Kd := Kd) (Lg := Lg) (Ls := Ls) (TS := TS)
    (nb := nb) (tokP := tokP) (isTrP := isTrP) (dirP := dirP) (c₀ := c₀) (Tb := Tb) (LB := LB) (Gl := Gl)
    (stP := stP) (cutsP := cutsP) (NTP := NTP) (S := S) (mk := mk) (letterCup := letterCup) (PP := PP) (MKP := MKP)
    (WP := WP) (LNP := LNP) (SFP := SFP) (hpos₀ := hpos₀) (hMK := hMK) (hWP := hWP) (hrS := hrS) (hrG := hrG)
    (topP := topP) (htop := htop) (tdP := tdP) (toksP := toksP) (tagP := tagP) (dS := dS) (frP := frP) (trProgram := trProgram)
    (enc := enc) (ℓP := ℓP) (okvProgram := okvProgram) (coresP := coresP) (sitesP := sitesP) (descsP := descsP) (eΞ := eΞ)
    (ξS := ξS) (readLP := readLP) (offAtP := offAtP) (yoffP := yoffP) (farP := farP) (dualP := dualP) (cnt := cnt)
    (tabUP := tabUP) (ℓUP := ℓUP)
    (startK := startK) (offK := offK) (islK := islK) (coreK := coreK) (islCK := islCK) (inPtK := inPtK)
    (outPtK := outPtK) (ρ₀K := ρ₀K) (σ₀K := σ₀K) (nbK := nbK) (nPK := nPK) (nCK := nCK) (CpK := CpK)
    (repBK := repBK) (dcodeK := dcodeK) (outLeftBK := outLeftBK) (repOK := repOK) (envInP := envInP)
    (letterP := letterP) (letter_run := letter_run) (code₀ := code₀) (act_e := act_e)
    (x := x) (c := c) (henv := henv) (islandTokProgram := islandTokProgram)
    (leafTokP := leafTokP) (isIslandC := isIslandC) (hisl := hisl) (localL := localL) (stripL := stripL)
    (leafL := leafL) (hleaf := hleaf) (carriesC := carriesC) (htoks := htoks) (htag := htag) (hstart := hstart)
    (hoff := hoff) (hislK := hislK) (hcoreK := hcoreK) (hislCK := hislCK) (hinPt := hinPt) (houtPt := houtPt)
    (lSup := (Kp.lSupG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP
      startK islK inPtK outPtK ρ₀K σ₀K) (𝐄 x))) (lDir := (Kp.lDirG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK
        outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (𝐄 x))) (lOut := (Kp.lOutG
          (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK
            inPtK outPtK ρ₀K σ₀K) (𝐄 x))) (idIdx := (Kp.idIdxG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK
              ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (tokOfOffProgram 𝔈𝔓𝔅 eA' toksP offK
                wordTP) (𝐄 x))) (locSup := (Kp.locSupG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K)
                  (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (tokOfBlockGP 𝔈𝔓𝔅 eA' toksP tagP
                    startK offK islK inPtK outPtK coreK ρ₀K σ₀K islCK nbK nPK nCK β₀P) (𝐄 x))) (locDir := (Kp.locDirG
                      (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP
                        startK islK inPtK outPtK ρ₀K σ₀K) (tokOfBlockGP 𝔈𝔓𝔅 eA' toksP tagP startK offK islK inPtK
                          outPtK coreK ρ₀K σ₀K islCK nbK nPK nCK β₀P) (𝐄 x))) (wtIdx := (Kp.wtIdxG (coreTokProgram 𝔈𝔓𝔅 eA'
                            toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK
                              inPtK outPtK ρ₀K σ₀K) (tokOfOffProgram 𝔈𝔓𝔅 eA' toksP offK wordTP) (𝐄 x))) (sLab := (Kp.sLabG
                                (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA'
                                  toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (tokOfBlockGP 𝔈𝔓𝔅 eA' toksP tagP startK
                                    offK islK inPtK outPtK coreK ρ₀K σ₀K islCK nbK nPK nCK β₀P) (𝐄 x)))
    (tensPairs := tensPairs) (tensDir := tensDir) (hspec := fun cl U q v hU _ => ?_) ..
  subst hCp
  rw [hE] at htP htD ⊢
  exact routeCoreBlockProgs_spec (Tb := Tb) (LB := LB) (Gl := Gl) (R₀ := 𝐂₀.datum 𝐟 𝐜) (H := Equiv.Perm (ClassVariant
    D DL DR C))
    (d := textLabelCount (routeTDatum X)) (code₀ := code₀) (locLP := locLP) (stripLP := stripLP) (leafLP := leafLP)
    (eI := InputBits D) (eA := eA') (toksP := toksP) (tagP := tagP) (startP := startK) (offP := offK) (islP := islK)
    (inPtP := inPtK) (outPtP := outPtK) (coreP := coreK) (ρ₀ := ρ₀K) (σ₀ := σ₀K) (islCP := islCK) (nb := nbK)
    (nP := nPK) (nC := nCK) (Kp := Kp) (β₀P := β₀P) (wordTP := wordTP) (he := he) (x := x) (hlocL := hlocL)
    (hstripL := hstripL) (hleafL := hleafL) (tensPairs := tensPairs) (tensDir := tensDir) (cl := cl) (U := U) (q := q)
    (v := v) (hU := hU) (htP := fun s q' v' hs hk ρ σ => htP s q' v' (subAt_trans (SubAt.compR hU) hs) hk ρ σ)
    (htD := fun s q' v' hs hk ρ σ r => htD s q' v' (subAt_trans (SubAt.compR hU) hs) hk ρ σ r)


/-- **The segment of the core `i` lies at its index in the definitions of the fold, at the keyed programs**
(Lemma 14.36; `routeFI_corePlace` at `routeFI_p₅_coreSegsProg`), read at the input and an
environment `e` of the walk (`hee`): the definitions `pre` of the fold from the index of the core, as many as the
length of its segment, are its segment at the block functions of the keyed programs. -/
theorem routeFI_corePlaceProg (x : Input D) (c : CExpr (𝐂₀.datum 𝐟 𝐜).signature) (P₀ : DecoProgram)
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
      (H := Equiv.Perm (ClassVariant D DL DR C)) (d := textLabelCount (routeTDatum X)) islandTokProgram carriesC))
    (hcoreK : coreK = pairProgProgram (InputBits D) 𝔈𝔅 (EvenProg.islELP Tb LB Gl (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) islandTokProgram))
    (hislCK : islCK = pairProgProgram (InputBits D) 𝔈𝔅 (routeIslOccP (Tb := Tb) (LB := LB) (Gl := Gl) (R₀ := 𝐂₀.datum 𝐟 𝐜)
      (H := Equiv.Perm (ClassVariant D DL DR C)) (d := textLabelCount (routeTDatum X)) leafTokP carriesC))
    (hinPt : inPtK = pairProgProgram (InputBits D) 𝔈𝔅 (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)))))
    (houtPt : outPtK = pairProgProgram (InputBits D) 𝔈𝔅 (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)))))
    (locLP stripLP leafLP : Program ℕ Bool NB BB) (hlocL : ∀ l, locLP.run l = localL l)
    (hstripL : ∀ l, stripLP.run l = stripL l) (hleafL : ∀ l, leafLP.run l = leafL l)
    (Kp : CoreKeyedProgs 𝔈𝔓𝔅 (Equiv.Perm (ClassVariant D DL DR C)) nbK nPK nCK) (β₀P : Program 𝔈𝔓 ℕ 𝔈𝔓𝔅 NB)
    (wordTP : Program (𝔈𝔓 × ℕ) Bool (prodBitEncoding 𝔈𝔓𝔅 NB) BB)
    (hCp : CpK = routeCoreBlockProgs Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
      (routeTDatum X)) code₀
      locLP stripLP leafLP (InputBits D) eA' toksP tagP startK offK islK inPtK outPtK coreK ρ₀K σ₀K islCK nbK nPK nCK
      Kp β₀P wordTP)
    (tensPairs : CExpr (𝐂₀.datum 𝐟 𝐜).signature → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D
      DL DR C) → List (Fin nPK × Fin nPK))
    (tensDir : CExpr (𝐂₀.datum 𝐟 𝐜).signature → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D
      DL DR C) → Fin nPK → List (Fin nPK × Fin nPK))
    (htP : ∀ s q v, SubAt c 0 0 s q v → coreKind localL stripL leafL s = .tensor → ∀ (ρ σ : Equiv.Perm (ClassVariant D
      DL DR C)),
      Kp.tensPairsK.run (𝐄 x, (EvenProg.rootAt q s, offK.run (𝐄 x, q), ρ, σ)) = tensPairs s (offK.run (𝐄 x, q)) ρ σ)
    (htD : ∀ s q v, SubAt c 0 0 s q v → coreKind localL stripL leafL s = .tensor → ∀ (ρ σ : Equiv.Perm (ClassVariant D
      DL DR C)) r,
      Kp.tensDirK.run (𝐄 x, ((EvenProg.rootAt q s, offK.run (𝐄 x, q), ρ, σ), r)) =
        tensDir s (offK.run (𝐄 x, q)) ρ σ r)
    (e : WEnvL Tb Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)))
    (hee : (𝔼).run x = e) (pre : FoldDefs r₀) (hpre : pre = 𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x))
    (i : ℕ) (hi : i < (visitedCores (EvenProg.inPC 𝔗 𝐗 (eraseDecorated P₀)) (EvenProg.outPC 𝔗 𝐗 (eraseDecorated P₀))
      carriesC isIslandC c ρ₀K σ₀K).length) :
    (pre.drop (placeBase (coreSegLen carriesC (coreWidth nbK nPK nCK) (isLeafC leafL)) (visitedCores (EvenProg.inPC 𝔗
      𝐗 (eraseDecorated P₀)) (EvenProg.outPC 𝔗 𝐗 (eraseDecorated P₀)) carriesC isIslandC c ρ₀K σ₀K) (𝐛₅.run (x, e))
        i)).take (coreSegLen carriesC (coreWidth nbK nPK nCK) (isLeafC leafL) (visitedCores (EvenProg.inPC 𝔗 𝐗
          (eraseDecorated P₀)) (EvenProg.outPC 𝔗 𝐗 (eraseDecorated P₀)) carriesC isIslandC c ρ₀K σ₀K)[i]) =
      (coreSeg (EvenProg.inPC 𝔗 𝐗 (eraseDecorated P₀)) (EvenProg.outPC 𝔗 𝐗 (eraseDecorated P₀)) carriesC (coreWidth
        nbK nPK nCK) (isLeafC leafL) (coreBlkC localL stripL leafL nbK nPK nCK (Kp.locSupG (coreTokProgram 𝔈𝔓𝔅 eA' toksP
          tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K)
            (tokOfBlockGP 𝔈𝔓𝔅 eA' toksP tagP startK offK islK inPtK outPtK coreK ρ₀K σ₀K islCK nbK nPK nCK β₀P) (x,
              e)) (Kp.locDirG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP
                tagP startK islK inPtK outPtK ρ₀K σ₀K) (tokOfBlockGP 𝔈𝔓𝔅 eA' toksP tagP startK offK islK inPtK outPtK
                  coreK ρ₀K σ₀K islCK nbK nPK nCK β₀P) (x, e)) (Kp.wtIdxG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK
                    inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (tokOfOffProgram
                      𝔈𝔓𝔅 eA' toksP offK wordTP) (x, e)) repBK (Kp.sLabG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK
                        inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K)
                          (tokOfBlockGP 𝔈𝔓𝔅 eA' toksP tagP startK offK islK inPtK outPtK coreK ρ₀K σ₀K islCK nbK nPK
                            nCK β₀P) (x, e)) dcodeK) (coreBlkT localL stripL leafL nbK nPK nCK tensPairs tensDir
                              outLeftBK repOK) (coreBlkL localL stripL leafL nbK nPK nCK (Kp.lSupG (coreTokProgram 𝔈𝔓𝔅 eA'
                                toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK
                                  inPtK outPtK ρ₀K σ₀K) (x, e)) (Kp.lDirG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK
                                    inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K
                                      σ₀K) (x, e)) (Kp.lOutG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K
                                        σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (x, e))
                                          (Kp.idIdxG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K)
                                            (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (tokOfOffProgram
                                              𝔈𝔓𝔅 eA' toksP offK wordTP) (x, e))) (fun a => offK.run ((x, e), a))
                                                (visitedCores (EvenProg.inPC 𝔗 𝐗 (eraseDecorated P₀)) (EvenProg.outPC
                                                  𝔗 𝐗 (eraseDecorated P₀)) carriesC isIslandC c ρ₀K σ₀K)[i] (placeBase
                                                    (coreSegLen carriesC (coreWidth nbK nPK nCK) (isLeafC leafL))
                                                      (visitedCores (EvenProg.inPC 𝔗 𝐗 (eraseDecorated P₀))
                                                        (EvenProg.outPC 𝔗 𝐗 (eraseDecorated P₀)) carriesC isIslandC c
                                                          ρ₀K σ₀K) (𝐛₅.run (x, e)) i)) := by
  have hsp : 𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x) = (𝔽𝕀𝔹 x ++ (𝐩₀.run (𝐄 x) ++ (𝐩₁.run (𝐄 x) ++ (𝐩₂.run (𝐄 x) ++
        (𝐩₃.run (𝐄 x) ++ 𝐩₄.run (𝐄 x)))))) ++ 𝐩₅.run (𝐄 x) ∧
      𝐛₅.run (𝐄 x) = (𝔽𝕀𝔹 x ++ (𝐩₀.run (𝐄 x) ++ (𝐩₁.run (𝐄 x) ++ (𝐩₂.run (𝐄 x) ++
        (𝐩₃.run (𝐄 x) ++ 𝐩₄.run (𝐄 x)))))).length :=
    routeFI_coreSplit (startK := startK) (offK := offK) (islK := islK) (coreK := coreK) (islCK := islCK) (inPtK :=
      inPtK) (outPtK := outPtK) (ρ₀K := ρ₀K) (σ₀K := σ₀K) (nbK := nbK) (nPK := nPK) (nCK := nCK) (CpK := CpK) (repBK
      := repBK) (dcodeK := dcodeK) (outLeftBK := outLeftBK) (repOK := repOK) (X := X) (hML := hML) (hcol := hcol)
      (hrow := hrow) (hqr := hqr) (dfl := dfl) (Kd := Kd) (Lg := Lg) (Ls := Ls) (TS := TS) (nb := nb) (tokP := tokP)
      (isTrP := isTrP) (dirP := dirP) (c₀ := c₀) (MKP := MKP) (WP := WP) (hMK := hMK) (hWP := hWP) (hrS := hrS) (hrG
      := hrG) (topP := topP) (htop := htop) (Tb := Tb) (LB := LB) (Gl := Gl) (envInP := envInP) (letterP := letterP)
      (letter_run := letter_run) (code₀ := code₀) (act_e := act_e) (toksP := toksP) (tagP := tagP) (dS := dS) (frP :=
      frP) (trProgram := trProgram) (enc := enc) (ℓP := ℓP) (okvProgram := okvProgram) (coresP := coresP) (sitesP := sitesP) (descsP :=
      descsP) (eΞ := eΞ) (ξS := ξS) (readLP := readLP) (offAtP := offAtP) (yoffP := yoffP) (farP := farP) (dualP :=
      dualP) (cnt := cnt) (tabUP := tabUP) (ℓUP := ℓUP) (LNP := LNP) (SFP := SFP) (tdP := tdP) (KDP := KDP)
      (stP := stP) (cutsP := cutsP) (NTP :=
      NTP) (letterCup := letterCup) (PP := PP) (hpos₀ := hpos₀) (x := x) ..
  have hS := routeFI_p₅_coreSegsProg (X := X) (M := M) (hML := hML) (hcol := hcol) (hrow := hrow) (hrd := hrd) (hrL :=
    hrL) (op := op)
    (hop := hop) (couponOutL := couponOutL) (carries := carries) (closeL := closeL) (st := st) (RW := RW)
    (harity := harity) (r₀ := r₀) (hqr := hqr) (dfl := dfl) (KDP := KDP) (Kd := Kd) (Lg := Lg) (Ls := Ls) (TS := TS)
    (nb := nb) (tokP := tokP) (isTrP := isTrP) (dirP := dirP) (c₀ := c₀) (Tb := Tb) (LB := LB) (Gl := Gl)
    (stP := stP) (cutsP := cutsP) (NTP := NTP) (S := S) (mk := mk) (letterCup := letterCup) (PP := PP) (MKP := MKP)
    (WP := WP) (LNP := LNP) (SFP := SFP) (hpos₀ := hpos₀) (hMK := hMK) (hWP := hWP) (hrS := hrS) (hrG := hrG)
    (topP := topP) (htop := htop) (tdP := tdP) (toksP := toksP) (tagP := tagP) (dS := dS) (frP := frP) (trProgram := trProgram)
    (enc := enc) (ℓP := ℓP) (okvProgram := okvProgram) (coresP := coresP) (sitesP := sitesP) (descsP := descsP) (eΞ := eΞ)
    (ξS := ξS) (readLP := readLP) (offAtP := offAtP) (yoffP := yoffP) (farP := farP) (dualP := dualP) (cnt := cnt)
    (tabUP := tabUP) (ℓUP := ℓUP)
    (startK := startK) (offK := offK) (islK := islK) (coreK := coreK) (islCK := islCK) (inPtK := inPtK)
    (outPtK := outPtK) (ρ₀K := ρ₀K) (σ₀K := σ₀K) (nbK := nbK) (nPK := nPK) (nCK := nCK) (CpK := CpK)
    (repBK := repBK) (dcodeK := dcodeK) (outLeftBK := outLeftBK) (repOK := repOK) (envInP := envInP)
    (letterP := letterP) (letter_run := letter_run) (code₀ := code₀) (act_e := act_e)
    (x := x) (c := c) (henv := henv) (islandTokProgram := islandTokProgram) (leafTokP := leafTokP)
    (isIslandC := isIslandC) (hisl := hisl) (localL := localL) (stripL := stripL) (leafL := leafL) (hleaf := hleaf)
    (carriesC := carriesC) (htoks := htoks) (htag := htag) (hstart := hstart) (hoff := hoff) (hislK := hislK)
    (hcoreK := hcoreK) (hislCK := hislCK) (hinPt := hinPt) (houtPt := houtPt) (locLP := locLP) (stripLP := stripLP)
    (leafLP := leafLP) (hlocL := hlocL) (hstripL := hstripL) (hleafL := hleafL) (Kp := Kp) (β₀P := β₀P)
    (wordTP := wordTP) (hCp := hCp) (tensPairs := tensPairs) (tensDir := tensDir) (htP := htP) (htD := htD)
  have hE : 𝐄 x = (x, e) := (pairEnvProgram_run (InputBits D) 𝔈𝔅 𝔼 x).trans (by rw [hee])
  subst hpre
  have h := coreSegs_place (EvenProg.inPC 𝔗 𝐗 (eraseDecorated P₀)) (EvenProg.outPC 𝔗 𝐗 (eraseDecorated P₀)) carriesC
    (coreWidth nbK nPK nCK) (isLeafC leafL) (coreBlkC localL stripL leafL nbK nPK nCK (Kp.locSupG (coreTokProgram 𝔈𝔓𝔅 eA'
      toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K)
        (tokOfBlockGP 𝔈𝔓𝔅 eA' toksP tagP startK offK islK inPtK outPtK coreK ρ₀K σ₀K islCK nbK nPK nCK β₀P) (𝐄 x))
          (Kp.locDirG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP
            startK islK inPtK outPtK ρ₀K σ₀K) (tokOfBlockGP 𝔈𝔓𝔅 eA' toksP tagP startK offK islK inPtK outPtK coreK ρ₀K
              σ₀K islCK nbK nPK nCK β₀P) (𝐄 x)) (Kp.wtIdxG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K
                σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (tokOfOffProgram 𝔈𝔓𝔅 eA' toksP offK
                  wordTP) (𝐄 x)) repBK (Kp.sLabG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K)
                    (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (tokOfBlockGP 𝔈𝔓𝔅 eA' toksP tagP
                      startK offK islK inPtK outPtK coreK ρ₀K σ₀K islCK nbK nPK nCK β₀P) (𝐄 x)) dcodeK) (coreBlkT
                        localL stripL leafL nbK nPK nCK tensPairs tensDir outLeftBK repOK) (coreBlkL localL stripL
                          leafL nbK nPK nCK (Kp.lSupG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K)
                            (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (𝐄 x)) (Kp.lDirG (coreTokProgram
                              𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP
                                startK islK inPtK outPtK ρ₀K σ₀K) (𝐄 x)) (Kp.lOutG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK
                                  islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK
                                    ρ₀K σ₀K) (𝐄 x)) (Kp.idIdxG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK
                                      ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K)
                                        (tokOfOffProgram 𝔈𝔓𝔅 eA' toksP offK wordTP) (𝐄 x))) (fun a => offK.run (𝐄 x, a))
    (length_coreBlkC localL stripL leafL nbK nPK nCK (Kp.locSupG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK
      ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (tokOfBlockGP 𝔈𝔓𝔅 eA' toksP tagP startK
        offK islK inPtK outPtK coreK ρ₀K σ₀K islCK nbK nPK nCK β₀P) (𝐄 x)) (Kp.locDirG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP
          startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K)
            (tokOfBlockGP 𝔈𝔓𝔅 eA' toksP tagP startK offK islK inPtK outPtK coreK ρ₀K σ₀K islCK nbK nPK nCK β₀P) (𝐄 x))
              (Kp.wtIdxG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP
                startK islK inPtK outPtK ρ₀K σ₀K) (tokOfOffProgram 𝔈𝔓𝔅 eA' toksP offK wordTP) (𝐄 x)) repBK (Kp.sLabG
                  (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK
                    islK inPtK outPtK ρ₀K σ₀K) (tokOfBlockGP 𝔈𝔓𝔅 eA' toksP tagP startK offK islK inPtK outPtK coreK
                      ρ₀K σ₀K islCK nbK nPK nCK β₀P) (𝐄 x)) dcodeK) (length_coreBlkT localL stripL leafL nbK nPK nCK
                        tensPairs tensDir outLeftBK repOK) (length_coreBlkL localL stripL leafL nbK nPK nCK (Kp.lSupG
                          (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP
                            startK islK inPtK outPtK ρ₀K σ₀K) (𝐄 x)) (Kp.lDirG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK
                              islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K
                                σ₀K) (𝐄 x)) (Kp.lOutG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K)
                                  (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (𝐄 x)) (Kp.idIdxG
                                    (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA'
                                      toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (tokOfOffProgram 𝔈𝔓𝔅 eA' toksP offK
                                        wordTP) (𝐄 x))) (𝔽𝕀𝔹 x ++ (𝐩₀.run (𝐄 x) ++ (𝐩₁.run (𝐄 x) ++ (𝐩₂.run (𝐄 x) ++
                                          (𝐩₃.run (𝐄 x) ++ 𝐩₄.run (𝐄 x)))))) [] (visitedCores (EvenProg.inPC 𝔗 𝐗
                                            (eraseDecorated P₀)) (EvenProg.outPC 𝔗 𝐗 (eraseDecorated P₀)) carriesC
                                              isIslandC c ρ₀K σ₀K) i hi
  rw [List.append_nil] at h
  rw [← hE, hsp.1, hS, hsp.2]
  exact h

/-- **The segment of the core `i` ends inside the definitions of the fold, at the keyed programs**
(`routeFI_corePlace_le` at `routeFI_p₅_coreSegsProg`). -/
theorem routeFI_corePlaceProg_le (x : Input D) (c : CExpr (𝐂₀.datum 𝐟 𝐜).signature) (P₀ : DecoProgram)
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
      (H := Equiv.Perm (ClassVariant D DL DR C)) (d := textLabelCount (routeTDatum X)) islandTokProgram carriesC))
    (hcoreK : coreK = pairProgProgram (InputBits D) 𝔈𝔅 (EvenProg.islELP Tb LB Gl (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)) islandTokProgram))
    (hislCK : islCK = pairProgProgram (InputBits D) 𝔈𝔅 (routeIslOccP (Tb := Tb) (LB := LB) (Gl := Gl) (R₀ := 𝐂₀.datum 𝐟 𝐜)
      (H := Equiv.Perm (ClassVariant D DL DR C)) (d := textLabelCount (routeTDatum X)) leafTokP carriesC))
    (hinPt : inPtK = pairProgProgram (InputBits D) 𝔈𝔅 (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)))))
    (houtPt : outPtK = pairProgProgram (InputBits D) 𝔈𝔅 (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl (𝐂₀.datum 𝐟 𝐜)
      (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)))))
    (locLP stripLP leafLP : Program ℕ Bool NB BB) (hlocL : ∀ l, locLP.run l = localL l)
    (hstripL : ∀ l, stripLP.run l = stripL l) (hleafL : ∀ l, leafLP.run l = leafL l)
    (Kp : CoreKeyedProgs 𝔈𝔓𝔅 (Equiv.Perm (ClassVariant D DL DR C)) nbK nPK nCK) (β₀P : Program 𝔈𝔓 ℕ 𝔈𝔓𝔅 NB)
    (wordTP : Program (𝔈𝔓 × ℕ) Bool (prodBitEncoding 𝔈𝔓𝔅 NB) BB)
    (hCp : CpK = routeCoreBlockProgs Tb LB Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount
      (routeTDatum X)) code₀
      locLP stripLP leafLP (InputBits D) eA' toksP tagP startK offK islK inPtK outPtK coreK ρ₀K σ₀K islCK nbK nPK nCK
      Kp β₀P wordTP)
    (tensPairs : CExpr (𝐂₀.datum 𝐟 𝐜).signature → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D
      DL DR C) → List (Fin nPK × Fin nPK))
    (tensDir : CExpr (𝐂₀.datum 𝐟 𝐜).signature → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D
      DL DR C) → Fin nPK → List (Fin nPK × Fin nPK))
    (htP : ∀ s q v, SubAt c 0 0 s q v → coreKind localL stripL leafL s = .tensor → ∀ (ρ σ : Equiv.Perm (ClassVariant D
      DL DR C)),
      Kp.tensPairsK.run (𝐄 x, (EvenProg.rootAt q s, offK.run (𝐄 x, q), ρ, σ)) = tensPairs s (offK.run (𝐄 x, q)) ρ σ)
    (htD : ∀ s q v, SubAt c 0 0 s q v → coreKind localL stripL leafL s = .tensor → ∀ (ρ σ : Equiv.Perm (ClassVariant D
      DL DR C)) r,
      Kp.tensDirK.run (𝐄 x, ((EvenProg.rootAt q s, offK.run (𝐄 x, q), ρ, σ), r)) =
        tensDir s (offK.run (𝐄 x, q)) ρ σ r)
    (e : WEnvL Tb Gl (𝐂₀.datum 𝐟 𝐜) (Equiv.Perm (ClassVariant D DL DR C)) (textLabelCount (routeTDatum X)))
    (hee : (𝔼).run x = e) (pre : FoldDefs r₀) (hpre : pre = 𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x))
    (i : ℕ) (hi : i < (visitedCores (EvenProg.inPC 𝔗 𝐗 (eraseDecorated P₀)) (EvenProg.outPC 𝔗 𝐗 (eraseDecorated P₀))
      carriesC isIslandC c ρ₀K σ₀K).length) :
    (placeBase (coreSegLen carriesC (coreWidth nbK nPK nCK) (isLeafC leafL)) (visitedCores (EvenProg.inPC 𝔗 𝐗
      (eraseDecorated P₀)) (EvenProg.outPC 𝔗 𝐗 (eraseDecorated P₀)) carriesC isIslandC c ρ₀K σ₀K) (𝐛₅.run (x, e)) i) +
        coreSegLen carriesC (coreWidth nbK nPK nCK) (isLeafC leafL) (visitedCores (EvenProg.inPC 𝔗 𝐗 (eraseDecorated
          P₀)) (EvenProg.outPC 𝔗 𝐗 (eraseDecorated P₀)) carriesC isIslandC c ρ₀K σ₀K)[i] ≤ pre.length := by
  have hsp : 𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x) = (𝔽𝕀𝔹 x ++ (𝐩₀.run (𝐄 x) ++ (𝐩₁.run (𝐄 x) ++ (𝐩₂.run (𝐄 x) ++
        (𝐩₃.run (𝐄 x) ++ 𝐩₄.run (𝐄 x)))))) ++ 𝐩₅.run (𝐄 x) ∧
      𝐛₅.run (𝐄 x) = (𝔽𝕀𝔹 x ++ (𝐩₀.run (𝐄 x) ++ (𝐩₁.run (𝐄 x) ++ (𝐩₂.run (𝐄 x) ++
        (𝐩₃.run (𝐄 x) ++ 𝐩₄.run (𝐄 x)))))).length :=
    routeFI_coreSplit (startK := startK) (offK := offK) (islK := islK) (coreK := coreK) (islCK := islCK) (inPtK :=
      inPtK) (outPtK := outPtK) (ρ₀K := ρ₀K) (σ₀K := σ₀K) (nbK := nbK) (nPK := nPK) (nCK := nCK) (CpK := CpK) (repBK
      := repBK) (dcodeK := dcodeK) (outLeftBK := outLeftBK) (repOK := repOK) (X := X) (hML := hML) (hcol := hcol)
      (hrow := hrow) (hqr := hqr) (dfl := dfl) (Kd := Kd) (Lg := Lg) (Ls := Ls) (TS := TS) (nb := nb) (tokP := tokP)
      (isTrP := isTrP) (dirP := dirP) (c₀ := c₀) (MKP := MKP) (WP := WP) (hMK := hMK) (hWP := hWP) (hrS := hrS) (hrG
      := hrG) (topP := topP) (htop := htop) (Tb := Tb) (LB := LB) (Gl := Gl) (envInP := envInP) (letterP := letterP)
      (letter_run := letter_run) (code₀ := code₀) (act_e := act_e) (toksP := toksP) (tagP := tagP) (dS := dS) (frP :=
      frP) (trProgram := trProgram) (enc := enc) (ℓP := ℓP) (okvProgram := okvProgram) (coresP := coresP) (sitesP := sitesP) (descsP :=
      descsP) (eΞ := eΞ) (ξS := ξS) (readLP := readLP) (offAtP := offAtP) (yoffP := yoffP) (farP := farP) (dualP :=
      dualP) (cnt := cnt) (tabUP := tabUP) (ℓUP := ℓUP) (LNP := LNP) (SFP := SFP) (tdP := tdP) (KDP := KDP)
      (stP := stP) (cutsP := cutsP) (NTP :=
      NTP) (letterCup := letterCup) (PP := PP) (hpos₀ := hpos₀) (x := x) ..
  have hS := routeFI_p₅_coreSegsProg (X := X) (M := M) (hML := hML) (hcol := hcol) (hrow := hrow) (hrd := hrd) (hrL :=
    hrL) (op := op)
    (hop := hop) (couponOutL := couponOutL) (carries := carries) (closeL := closeL) (st := st) (RW := RW)
    (harity := harity) (r₀ := r₀) (hqr := hqr) (dfl := dfl) (KDP := KDP) (Kd := Kd) (Lg := Lg) (Ls := Ls) (TS := TS)
    (nb := nb) (tokP := tokP) (isTrP := isTrP) (dirP := dirP) (c₀ := c₀) (Tb := Tb) (LB := LB) (Gl := Gl)
    (stP := stP) (cutsP := cutsP) (NTP := NTP) (S := S) (mk := mk) (letterCup := letterCup) (PP := PP) (MKP := MKP)
    (WP := WP) (LNP := LNP) (SFP := SFP) (hpos₀ := hpos₀) (hMK := hMK) (hWP := hWP) (hrS := hrS) (hrG := hrG)
    (topP := topP) (htop := htop) (tdP := tdP) (toksP := toksP) (tagP := tagP) (dS := dS) (frP := frP) (trProgram := trProgram)
    (enc := enc) (ℓP := ℓP) (okvProgram := okvProgram) (coresP := coresP) (sitesP := sitesP) (descsP := descsP) (eΞ := eΞ)
    (ξS := ξS) (readLP := readLP) (offAtP := offAtP) (yoffP := yoffP) (farP := farP) (dualP := dualP) (cnt := cnt)
    (tabUP := tabUP) (ℓUP := ℓUP)
    (startK := startK) (offK := offK) (islK := islK) (coreK := coreK) (islCK := islCK) (inPtK := inPtK)
    (outPtK := outPtK) (ρ₀K := ρ₀K) (σ₀K := σ₀K) (nbK := nbK) (nPK := nPK) (nCK := nCK) (CpK := CpK)
    (repBK := repBK) (dcodeK := dcodeK) (outLeftBK := outLeftBK) (repOK := repOK) (envInP := envInP)
    (letterP := letterP) (letter_run := letter_run) (code₀ := code₀) (act_e := act_e)
    (x := x) (c := c) (henv := henv) (islandTokProgram := islandTokProgram) (leafTokP := leafTokP)
    (isIslandC := isIslandC) (hisl := hisl) (localL := localL) (stripL := stripL) (leafL := leafL) (hleaf := hleaf)
    (carriesC := carriesC) (htoks := htoks) (htag := htag) (hstart := hstart) (hoff := hoff) (hislK := hislK)
    (hcoreK := hcoreK) (hislCK := hislCK) (hinPt := hinPt) (houtPt := houtPt) (locLP := locLP) (stripLP := stripLP)
    (leafLP := leafLP) (hlocL := hlocL) (hstripL := hstripL) (hleafL := hleafL) (Kp := Kp) (β₀P := β₀P)
    (wordTP := wordTP) (hCp := hCp) (tensPairs := tensPairs) (tensDir := tensDir) (htP := htP) (htD := htD)
  have hE : 𝐄 x = (x, e) := (pairEnvProgram_run (InputBits D) 𝔈𝔅 𝔼 x).trans (by rw [hee])
  subst hpre
  have h := coreSegs_place_le (EvenProg.inPC 𝔗 𝐗 (eraseDecorated P₀)) (EvenProg.outPC 𝔗 𝐗 (eraseDecorated P₀))
    carriesC (coreWidth nbK nPK nCK) (isLeafC leafL) (coreBlkC localL stripL leafL nbK nPK nCK (Kp.locSupG (coreTokProgram
      𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K
        σ₀K) (tokOfBlockGP 𝔈𝔓𝔅 eA' toksP tagP startK offK islK inPtK outPtK coreK ρ₀K σ₀K islCK nbK nPK nCK β₀P) (𝐄
          x)) (Kp.locDirG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP
            startK islK inPtK outPtK ρ₀K σ₀K) (tokOfBlockGP 𝔈𝔓𝔅 eA' toksP tagP startK offK islK inPtK outPtK coreK ρ₀K
              σ₀K islCK nbK nPK nCK β₀P) (𝐄 x)) (Kp.wtIdxG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K
                σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (tokOfOffProgram 𝔈𝔓𝔅 eA' toksP offK
                  wordTP) (𝐄 x)) repBK (Kp.sLabG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K)
                    (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (tokOfBlockGP 𝔈𝔓𝔅 eA' toksP tagP
                      startK offK islK inPtK outPtK coreK ρ₀K σ₀K islCK nbK nPK nCK β₀P) (𝐄 x)) dcodeK) (coreBlkT
                        localL stripL leafL nbK nPK nCK tensPairs tensDir outLeftBK repOK) (coreBlkL localL stripL
                          leafL nbK nPK nCK (Kp.lSupG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K)
                            (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (𝐄 x)) (Kp.lDirG (coreTokProgram
                              𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP
                                startK islK inPtK outPtK ρ₀K σ₀K) (𝐄 x)) (Kp.lOutG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK
                                  islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK
                                    ρ₀K σ₀K) (𝐄 x)) (Kp.idIdxG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK
                                      ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K)
                                        (tokOfOffProgram 𝔈𝔓𝔅 eA' toksP offK wordTP) (𝐄 x)))
    (fun a => offK.run (𝐄 x, a)) (length_coreBlkC localL stripL leafL nbK nPK nCK (Kp.locSupG (coreTokProgram 𝔈𝔓𝔅 eA' toksP
      tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K)
        (tokOfBlockGP 𝔈𝔓𝔅 eA' toksP tagP startK offK islK inPtK outPtK coreK ρ₀K σ₀K islCK nbK nPK nCK β₀P) (𝐄 x))
          (Kp.locDirG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP
            startK islK inPtK outPtK ρ₀K σ₀K) (tokOfBlockGP 𝔈𝔓𝔅 eA' toksP tagP startK offK islK inPtK outPtK coreK ρ₀K
              σ₀K islCK nbK nPK nCK β₀P) (𝐄 x)) (Kp.wtIdxG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K
                σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (tokOfOffProgram 𝔈𝔓𝔅 eA' toksP offK
                  wordTP) (𝐄 x)) repBK (Kp.sLabG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K)
                    (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (tokOfBlockGP 𝔈𝔓𝔅 eA' toksP tagP
                      startK offK islK inPtK outPtK coreK ρ₀K σ₀K islCK nbK nPK nCK β₀P) (𝐄 x)) dcodeK)
                        (length_coreBlkT localL stripL leafL nbK nPK nCK tensPairs tensDir outLeftBK repOK)
                          (length_coreBlkL localL stripL leafL nbK nPK nCK (Kp.lSupG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP
                            startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK
                              ρ₀K σ₀K) (𝐄 x)) (Kp.lDirG (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K)
                                (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (𝐄 x)) (Kp.lOutG
                                  (coreTokProgram 𝔈𝔓𝔅 eA' toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA'
                                    toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (𝐄 x)) (Kp.idIdxG (coreTokProgram 𝔈𝔓𝔅 eA'
                                      toksP tagP startK islK inPtK outPtK ρ₀K σ₀K) (coreLiftProgram 𝔈𝔓𝔅 eA' toksP tagP
                                        startK islK inPtK outPtK ρ₀K σ₀K) (tokOfOffProgram 𝔈𝔓𝔅 eA' toksP offK wordTP) (𝐄
                                          x))) (𝔽𝕀𝔹 x ++ (𝐩₀.run (𝐄 x) ++ (𝐩₁.run (𝐄 x) ++ (𝐩₂.run (𝐄 x) ++ (𝐩₃.run (𝐄
                                            x) ++ 𝐩₄.run (𝐄 x)))))) [] (visitedCores (EvenProg.inPC 𝔗 𝐗
                                              (eraseDecorated P₀)) (EvenProg.outPC 𝔗 𝐗 (eraseDecorated P₀)) carriesC
                                                isIslandC c ρ₀K σ₀K) i hi
  rw [List.append_nil] at h
  rw [← hE, hsp.1, hS, hsp.2]
  exact h

end Route

end SymPlGH.Record.Direct
