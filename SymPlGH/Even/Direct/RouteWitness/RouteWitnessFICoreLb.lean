module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessFIParts
public import SymPlGH.Util.WithoutInfoTrees

/-!
# The bound of the word tables and the definitions before the segments of the island cores

See Lemmas 12.4, 12.5 and 14.36.

The definitions before the nodes of the fold of the support at the route are the fibres of the readings, the word
tables of the route and four further parts, with the segments of the island cores last (`routeFIps`). They are the
fibres, the word tables of the route and the rest (`routeFI_preSplitW`), the word tables of the island cores start
after the fibres, the word tables of the route and the three parts between (`routeFI_b₄_eq`), and the segments of the
island cores start after them (`routeFI_b₅_eq`). With the bound `Lb` the start of the segments of the island cores,
the fibres (`routeFI_fibreLb`), the word tables of the route (`routeFI_identLb`, the bound of the word tables at the
outer identities) and the part of the word tables of the island cores at the keys of each core (`routeFI_coreWtLb`,
the bound of the word tables at the word subdivisions) end before `Lb`.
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
local macro "𝔞𝔯" : term => `(fun x => textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X))
  (RecordCodeLegs.ofSlots (𝐂.datum 𝐟 𝐜) (le_refl _) (routeTD_laws X (routeTyping X))) 𝐗 (EvenDatumCore.routeWordsC
    (routeCutsOf X)) 𝐞 (st x))

without_info_trees
variable (harity : ∀ x, textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X)) (routeCodeLegs X) 𝐗
      (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 (st x) =
    ∑ j, LiftedLetters.textWidth (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X)) (le_refl _)
      (RW x).e₀ (CExpr.selectOf 𝐗 (RW x).ws (RW x).hE) j)

without_info_trees
set_option hygiene false in
/-- The cast of a context. -/
local macro "𝕔" x:term : term =>
  `(routeCast 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries
  (isIslandC closeL) 𝔞𝔯 RW harity $x)
without_info_trees
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local macro "𝔻" x:term : term =>
  `(RouteD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
  (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode (𝐂.datum
    𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL)
  𝔞𝔯 RW harity $x)
without_info_trees
set_option hygiene false in
/-- The top label of the root at a tuple of the record. -/
local macro "𝕥" : term => `(fun x a => topCL (textLabelCode (𝐂.datum 𝐟 𝐜)) 𝔞 (RW x).inProgram (RW x).outP (RW x).c
  (List.ofFn ((RW x).cz ((𝕔 x) a))) 1)

without_info_trees
variable {Dm : (x : Input D) → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → Prop}

without_info_trees
set_option hygiene false in
/-- The domain of the fold at a context. -/
local macro "𝔻ₘ" x:term : term => `(Dm $x)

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
local macro "𝔚" : term =>
  `(routeWordTabSegment X 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS hrG dfl)

/-! ### The labels of the fold -/

without_info_trees
variable (topP : Program ((Input D) × List (Fin (routeTDatum X).slotWidth)) (𝐂.datum 𝐟 𝐜).Perms
    (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (routeTDatum X).slotWidth))) permsBits)
  (htop : ∀ x (a : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth), topP.run (x, List.ofFn a) = 𝕥 x a)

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

/-! ### The environment of the fold -/

without_info_trees
variable (act_e : Equiv.Perm (ClassVariant D DL DR C) → (𝐂.datum 𝐟 𝐜).Perms → (𝐂.datum 𝐟 𝐜).Perms)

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
/-- The program of the word tables of the island cores at their keys. -/
local macro "𝐩₄w" : term =>
  `(routeFIp₄w X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl
  KDP Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP toksP tagP dS frP
    trProgram
  enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt)

without_info_trees
set_option hygiene false in
/-- The unions of the fibres of the top labels at the left outer identities. -/
local macro "𝐩₄ᵤ" : term =>
  `(routeFIp₄ᵤ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl
  KDP Kd Lg Ls TS nb tokP isTrP
  dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP htop tdP toksP tagP dS frP
    trProgram
  enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt tabUP ℓUP)

without_info_trees
set_option hygiene false in
/-- The program of the word tables of the island cores and the unions at the left outer identities. -/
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
    htop tdP toksP tagP dS frP trProgram enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt tabUP
      ℓUP)

without_info_trees
set_option hygiene false in
/-- The segments of the island cores. -/
local macro "𝐩₅" : term =>
  `(routeFIp₅ X M hML hcol hrow hrd hrL op hop couponOutL carries closeL st RW harity r₀ hqr dfl KDP
  Kd Lg Ls TS nb tokP isTrP dirP c₀ Tb LB Gl stP cutsP NTP S mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP hrS hrG topP
    htop tdP toksP tagP dS frP trProgram enc ℓP okvProgram coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP cnt tabUP
      ℓUP startK offK islK coreK islCK inPtK outPtK ρ₀K σ₀K nbK nPK nCK CpK
  repBK dcodeK outLeftBK repOK)

without_info_trees
set_option hygiene false in
/-- The six parts. -/
local macro "𝐏𝐒" : term => `(([𝐩₀, 𝐩₁, 𝐩₂, 𝐩₃, 𝐩₄, 𝐩₅] : List (Program 𝔈𝔓 (FoldDefs r₀) 𝔈𝔓𝔅 (foldDefsBits r₀))))

without_info_trees
set_option hygiene false in
/-- The paired environment of a context. -/
local macro "𝐄" x:term:max : term => `((𝔼𝔓).run $x)

/-! ### The tables of the input terms -/

without_info_trees
set_option hygiene false in
/-- The word tables of the route at a context. -/
local macro "𝐰𝐭" : term =>
  `(routeWordTabDefsP X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP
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
/-- The places of the readings of the letters of a key at a context. -/
local macro "𝔰" x:term:max : term =>
  `(fun t k o => posS ξS (fun t => yoffP.run (𝐄 $x, t)) (fun t => offAtP.run (𝐄 $x, t))
  (fun t k => farP.run (𝐄 $x, (t, k))) (fun t k => dualP.run (𝐄 $x, (t, k))) (readLP.run $x) t k o)

without_info_trees
set_option hygiene false in
/-- The keys of the word tables of the island cores at a context. -/
local macro "𝐤𝐬" x:term:max : term => `((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 $x))

without_info_trees
set_option hygiene false in
/-- The parts between the word tables of the route and those of the island cores. -/
local macro "𝐒𝐝" x:term:max : term => `(𝐩₁.run (𝐄 $x) ++ (𝐩₂.run (𝐄 $x) ++ 𝐩₃.run (𝐄 $x)))


without_info_trees
/-- **The definitions before the nodes are the fibres, the word tables of the route and the rest**
(Lemma 14.36): the rest
is the three parts between the word tables of the route and those of the island cores, the word tables of the island
cores and their segments. -/
theorem routeFI_preSplitW (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b) (x : Input D)
    (hLN : ∀ i < (PP.run x).length,
      (LNP.run x).getD i false = true ↔ TabNodeLines 𝔗 (𝐗).letterOf (PP.run x) (M := M) i)
    (hSF : ∀ i < (PP.run x).length,
      (SFP.run x).getD i false = true ↔ TabNodeSorts 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) i) :
    𝔽𝕀𝔹 x ++ (restListProgram 𝐏𝐒).run (𝐄 x) = 𝔽𝕀𝔹 x ++ 𝔇 x ++ (𝐒𝐝 x ++ 𝐩₄.run (𝐄 x) ++ 𝐩₅.run (𝐄 x)) := by
  have hw : 𝐩₀.run (𝐄 x) = 𝔇 x := by
    rw [Program.comp_run, pairEnvProgram_run, projectFirst_run]
    exact routeWordTabDefsP_run X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP
      hrS hrG dfl e₀w psw hEw Kd.segment 𝔽𝟑 hst hcutsP hb x hLN hSF
  rw [restListProgram_run_six, hw]
  simp only [List.append_assoc]

without_info_trees
/-- **The word tables of the island cores start after the fibres, the word tables of the route and the three parts
between** (Lemma 14.36). -/
theorem routeFI_b₄_eq (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b) (x : Input D)
    (hLN : ∀ i < (PP.run x).length,
      (LNP.run x).getD i false = true ↔ TabNodeLines 𝔗 (𝐗).letterOf (PP.run x) (M := M) i)
    (hSF : ∀ i < (PP.run x).length,
      (SFP.run x).getD i false = true ↔ TabNodeSorts 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) i) :
    𝐛₄.run (𝐄 x) = (𝔽𝕀𝔹 x).length + (𝔇 x).length + (𝐒𝐝 x).length := by
  have hw : 𝐩₀.run (𝐄 x) = 𝔇 x := by
    rw [Program.comp_run, pairEnvProgram_run, projectFirst_run]
    exact routeWordTabDefsP_run X M hML hcol hrow 𝔞𝔯 stP cutsP NTP KDP S st mk letterCup PP MKP WP LNP SFP hpos₀ hMK hWP
      hrS hrG dfl e₀w psw hEw Kd.segment 𝔽𝟑 hst hcutsP hb x hLN hSF
  rw [restBaseProgram_run_four, pairEnv_first_run, ← length_fibreDefs_labels, hw]
  simp only [List.length_append, Nat.add_assoc]

without_info_trees
/-- **The fibres of the readings end before the segments of the island cores.** -/
theorem routeFI_fibreLb (x : Input D) : (𝔽𝕀𝔹 x).length ≤ 𝐛₅.run (𝐄 x) := by
  rw [restBaseProgram_run_five, pairEnv_first_run, ← length_fibreDefs_labels]
  omega

without_info_trees
/-- **The part of the word tables of the island cores at the keys of one core ends before the segments of the island
cores** (Lemma 14.36): the bound of the word tables at the word subdivisions of the core, at the start of the
segments, with the keys of the core and the start of its part. -/
theorem routeFI_coreWtLb (x : Input D)
    (hm : ∀ a ∈ (coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run (𝐄 x), a.2.2.2 ≤ (descsP.run (𝐄 x)).length)
    {i : ℕ} (hi : i < (coresP.run (𝐄 x)).length) :
    𝐛₄.run (𝐄 x) + (((coresP.run (𝐄 x)).take i).flatMap fun c =>
        sitesP.run (c, 𝐄 x) ++ [(0, 1, (0, false), 0)]).length *
        coreWtWidth (descsP.run (𝐄 x)).length (M.blocks * (routeWordClasses X M hML hcol hrow).classes) +
      (coreWtKeys (sitesP.run ((coresP.run (𝐄 x))[i], 𝐄 x)) 1).length *
        coreWtWidth (descsP.run (𝐄 x)).length (M.blocks * (routeWordClasses X M hML hcol hrow).classes) ≤
      𝐛₅.run (𝐄 x) := by
  have h1 := coreWtEnvProgram_run_le (projectFirst (InputBits D) 𝔈𝔅) coresP sitesP (0, 1, (0, false), 0) descsP eΞ ξS
    readLP offAtP yoffP farP dualP Kd.segment.rdsProgram (secondFibreBaseProgram 𝔚) (routeWordWPT X PP)
    (labelsFibreLenProgram 𝔚 Kd.segment 𝔽𝟑)
    (tabWidth (routeWordClasses X M hML hcol hrow) (Fintype.card (Equiv.Perm (ClassVariant D DL DR C)))
      (Fintype.card 𝔊))
    (coreWtKeyTab (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
      (Fintype.equivFin 𝔊) 1) 𝐛₄ cnt (M.blocks * (routeWordClasses X M hML hcol hrow).classes) (𝐄 x) hm
  have h2 := coreWtCore_end_le (r := r₀) (descsP.run (𝐄 x)).length cnt
    (M.blocks * (routeWordClasses X M hML hcol hrow).classes) (fun a => a.2.2.2)
    (fun a k => 0) (fun a k => 0) (fun a t => 0) (fun c => sitesP.run (c, 𝐄 x) ++ [(0, 1, (0, false), 0)])
    (coresP.run (𝐄 x)) hi (𝐛₄.run (𝐄 x))
  have hl : (𝐩₄w.run (𝐄 x)).length = ((coresP.run (𝐄 x)).flatMap fun c => sitesP.run (c, 𝐄 x) ++
      [(0, 1, (0, false), 0)]).length *
      coreWtWidth (descsP.run (𝐄 x)).length (M.blocks * (routeWordClasses X M hML hcol hrow).classes) := by
    rw [show 𝐩₄w.run (𝐄 x) = _ from h1, length_coreWtDefs, coreWtKeysProgram_run]
  have hp₄ : (𝐩₄.run (𝐄 x)).length = (𝐩₄w.run (𝐄 x)).length + (𝐩₄ᵤ.run (𝐄 x)).length := by
    rw [show 𝐩₄.run (𝐄 x) = 𝐩₄w.run (𝐄 x) ++ 𝐩₄ᵤ.run (𝐄 x) from EvenProg.appP_run _ _ _, List.length_append]
  have h4 : 𝐛₄.run (𝐄 x) = _ := restBaseProgram_run_four 𝐋₀ 𝐩₀ 𝐩₁ 𝐩₂ 𝐩₃ (𝐄 x)
  rw [length_coreWtDefs] at h2
  rw [restBaseProgram_run_five]
  unfold coreWtKeys
  simp only [List.length_append] at h2 h4 ⊢
  omega

end Route

end SymPlGH.Record.Direct
