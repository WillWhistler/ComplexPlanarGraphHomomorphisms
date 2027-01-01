module

public import SymPlGH.Paper.Section44LiftListedW
public import SymPlGH.Paper.PlainLengths.SheetSupply

/-!
# The supply of the sorted odd branch at a support pair, at the stable length of Step 5 (Theorem 44.4)

`nativeOddSupplyAt_of_inputsP` and `pairOddSupplyAtP` with the listed data at the stable length of
Step 5 (`nativeOddSupplyAt_of_inputsPW`, `pairOddSupplyAtPW`), at leaf bound `3 · 2^{t+1}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open SymPlGH.Decision.Loops.Cut (paperLengthsP)

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
  SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded (OddSupplyAtPW)
open SymPlGH.Decision.Compile.Bal.OddCol (printedPeriodOf liftListedData_of_inputsPW)
open SymPlGH.Decision.Compile.Bal.OddCol (OddLeafRow leafWordD leafLit litQ encVec cupLit sortIota NormMoments
  NormCExp OddFitsP oddGBP oddLeafN liftListedData_of_inputsP)
open SymPlGH.Decision.Compile.Bal.OddPal (sortK)
open SymPlGH.Evaluation.Odd.Typed (pinLetters)
open SymPlGH.TwoSorted (Presentation ResiduePalette FramedProductData FramedCyclicPresentation)
open SymPlGH.Decision.ReplicaDatum (MixedReplicaOver)
open scoped TensorProduct Matrix

universe u v


section Native

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] (B : FamBridge D S)
  (U : ∀ p, D.UnitRealization (S p)) (hU : ∀ p, (U p).AtPosition)
  {Ξ : Type} [Fintype Ξ] [LinearOrder Ξ] {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (B.real b).word).Transparent ((S b).probe.unit ≫ (B.real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (symm : LiftSymm B.real X) (hn : ∀ x, (X x).n = 2)
  (gram : Gram X hn)

set_option hygiene false in
local notation "XN" => nativeLifts (S := S) (side := side) X

set_option hygiene false in
local notation "RuN" => fun k => (ChainData.nativeUnits U hU k).retract

set_option hygiene false in
local notation "HruN" => fun k => (ChainData.nativeUnits U hU k).unit_retract

set_option hygiene false in
local notation "FixN" => native_fix X fix

set_option hygiene false in
local notation "HutN" => native_hut B.real hut

set_option hygiene false in
local notation "LawN" => fun x => TotalZeroLift.native_anchorLaw _ _ _ (law x)

set_option hygiene false in
local notation "SymmN" => native_liftSymm B.real X symm

set_option hygiene false in
local notation "GramN" => native_gram X hn gram

set_option hygiene false in
local notation "Lst" => TwistLines.slotLeaves Tl e he (Option (OddLeafRow cc)) (leafWordD cc)
  fun ρ => encVec G₀ D enc (leafWordD cc ρ) (leafLit cc (sortIota cc) ρ)

include B U hU X fix hut law symm hn gram in
/-- **The supply of the sorted odd branch from the column inputs on the native span, at the stable length of
Step 5**: the column inputs at the native
lift detectors from the facts of `D` (`nativeColumnInputs`), the listed data from the column inputs
(`liftListedData_of_inputsP`) and the supply from the listed data (`nativeOddSupplyAtP`), at the bound `oddGBP Λ x` of
the integers `x`. -/
theorem nativeOddSupplyAt_of_inputsPW (x : SymPlGH.Decision.Compile.Bal.OddInts) (c : SymPlGH.Decision.Run.SheetCode)
    (w : SymPlGH.Decision.Branch.PrimCert) (L : List ℝ) (cc : SymPlGH.Decision.Branch.CycCode) [NeZero cc.2.2.1]
    (hcc : SymPlGH.Decision.Branch.cycOf c w = some cc)
    {ι : Type} [Fintype ι] [DecidableEq ι] {A : StarSubalgebra ℂ (Matrix ι ι ℂ)} {F₀ : RefFrobenius A}
    {G₀ : BimFunctor d F₀} (rows : ∀ Y : C, d.toComplexDagger.RowState Y)
    (fin : ∀ Y Y' : C, FiniteDimensional ℂ (Y ⟶ Y')) (hne : 𝟙 (𝟙_ C) ≠ 0) (mate : SelfMate (d := d) X)
    (hfs : D.FullSupport) (c₀ : Fin D.hL × Fin D.hR)
    (CD₀ : D.ChartData c₀) (pc qc : Fin D.hL × Fin D.hR → Pk) (Ψc : ∀ c', D.SidePsi (S (pc c')) (S (qc c')) c')
    (lifts : ∀ a : Pk, ∃ y : Ξ, side y = a) (kP kQ : Pk)
    (Tl : TwistLines D G₀) [Fintype Tl.Gl] (e : Tl.Gl → A ⊗[ℂ] A)
    (he : ∀ g k, TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ k) (e g) =
      TensorProduct.map (LinearMap.mulLeft ℂ (Tl.aut g k)) LinearMap.id (e g))
    (hsum : ∑ g, e g = 1 ⊗ₜ 1) (enc : ∀ b, Fin (litQ cc) → (G₀.obj (D.letter b)).bim.ι → ℂ)
    (hmix : Tl.RealMixed (lst := Lst))
    (hrule : ∀ (y : Ξ) (T : List Bool) (f : D.wordObj T ⟶ D.wordObj T) (s : ℂ), f ∈ act.actual → s ≠ 0 →
      (s⁻¹ • f) ≫ (s⁻¹ • f) = s⁻¹ • f → WordNatural (X y).wordPassage (s⁻¹ • f))
    {hh : ℕ} (htup : WordPassages.LineTuples (fun y => Tl.wordPassages (lst := Lst) (fun T => (X y).wordPassage T))
      (SymPlGH.Decision.Compile.Bal.oddTableN (SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1) hh))
    (hhx : hh = x.2.1)
    (hrorth : ∀ b i j (z : A), star (enc b j) ⬝ᵥ ((G₀.obj (D.letter b)).bim.right (MulOpposite.op z) *ᵥ enc b i) =
      if i = j then F₀.τ z else 0)
    (htwist : ∀ g b i, (Tl.twist g b).U *ᵥ enc b i = enc b i)
    (hcup : ∀ b, mat (TwistLines.realCup D G₀ b) *ᵥ unitVec F₀ = ∑ i : Fin (litQ cc), ∑ j : Fin (litQ cc),
      cupLit cc b (i * litQ cc + j) 0 • balancedVec (enc b i) (enc (!b) j))
    (hboxed : ∀ y, SymPlGH.Decision.Compile.Boxed (litQ cc ^ sortK cc y) (litQ cc) (sortIota cc y))
    (hiso : ∀ y, SymPlGH.Decision.Compile.fmul (litQ cc) (litQ cc ^ sortK cc y) (litQ cc)
      (SymPlGH.Decision.Compile.fadj (litQ cc ^ sortK cc y) (litQ cc) (sortIota cc y)) (sortIota cc y) =
        SymPlGH.Decision.Compile.fid (litQ cc))
    {P₀ : Presentation (litQ cc) (litQ cc)} {R₀ : ResiduePalette P₀} (Dr : FramedProductData P₀ R₀)
    (T : SymPlGH.Evaluation.Odd.Typed.ThetaData Dr.residuePalette Dr.presentation.field.complexEmbedding)
    (Mi : SymPlGH.Evaluation.Odd.Typed.ComplexMirror Dr.residuePalette Dr.presentation.field.complexEmbedding)
    (ℓ : SymPlGH.Evaluation.Odd.Typed.Letter Dr.residuePalette) (hℓ : ℓ.1 = false)
    (nat : ∀ w : List Bool, Submodule ℂ ((G₀.obj (D.wordObj w)).bim.ι → ℂ))
    (hnat : ∀ {w w' : List Bool} (B' : D.wordObj w ⟶ D.wordObj w'), B' ∈ act.actual →
      ∀ v ∈ nat w, mat (G₀.map B') *ᵥ v ∈ nat w')
    (hpal : ∀ (g : Tl.Gl) (e' : LineExpr (Tl.lineData _ _ _ (Lst)) g), mat e'.ev *ᵥ unitVec F₀ ∈ nat e'.wd)
    (hchart : ∀ u ∈ nat (List.replicate (2 * 2 ^ (cc.1 + 1)) false),
      ∃ φ ∈ (SymPlGH.Evaluation.Odd.Typed.typedAlphabet Dr.residuePalette
          Dr.presentation.field.complexEmbedding).homSpan .empty (.tensor (.letter ℓ) (.letter ℓ)),
        SymPlGH.Decision.Diagram.flat (C := SymPlGH.Decision.Compile.Bal.OddCol.litC cc) 2 0
          (fun ys _ => star (encVec G₀ D enc (List.replicate (2 * 2 ^ (cc.1 + 1)) false)
            fun r _ => if r = SymPlGH.Decision.Diagram.idx (ys.flatMap (List.replicate (2 ^ (cc.1 + 1)))) then 1
              else 0) ⬝ᵥ u) =
        SymPlGH.Decision.Compile.matFM (dim := fun _ => litQ cc) (X := .empty)
          (Y := (pinLetters T).realization.realize (.tensor (.letter ℓ) (.letter ℓ)))
          ((pinLetters T).realization.chart (.tensor (.letter ℓ) (.letter ℓ)) * φ))
    (q₀ : ℕ) [NeZero q₀] (q₀_eq : q₀ = w.n) {Po : Presentation q₀ q₀} {Ro : ResiduePalette Po}
    (D₀ : FramedProductData Po Ro) {period₀ : ℕ} (C₀ : FramedCyclicPresentation D₀ period₀)
    (raw : C₀.HasFiniteRawType) (N : ℕ) (roots : SymPlGH.Decision.ReplicaDatum.RootsAt D₀.presentation N)
    (even : Even N) (lam : Fin (3 + 1) → ℕ) (detects : SymPlGH.Decision.Arithmetic.DetectsTorsion N lam)
    (coprime : ∀ i, (lam i).Coprime N) (lam_pos : ∀ i, 0 < lam i) (hq : q₀ ^ (3 + 1) = litQ cc)
    (rep : MixedReplicaOver D₀ Dr (fun i => lam (Fin.rev i)) hq)
    (hW : ∀ b, Fintype.card (G₀.obj (D.letter b)).bim.ι ≤
      SymPlGH.Decision.Compile.Bal.oddTableK (SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1) *
        SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1)
    (hp : ∀ y, Fintype.card (G₀.obj (S (side y)).probe.obj).bim.ι ≤
      SymPlGH.Decision.Compile.Bal.oddDimP (SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1))
    (period_eq : x.2.1 = 2 ^ (cc.1 + 1)) (leaf_len : ∀ ρ, (leafWordD cc ρ).length ≤ x.2.2.1)
    (two_le : 2 ≤ x.2.2.1)
    (hΞ : Fintype.card Ξ ≤ 2 * SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1)
    (hk : F₀.k ≤ SymPlGH.Decision.Compile.Bal.oddTableK (SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1))
    (hk0 : 0 < F₀.k) (hmom : NormMoments w) (hwn : w.n ≤ x.1) (hcexp : NormCExp w)
    (hm : Fintype.card (Option (OddLeafRow cc) × Tl.Gl) ≤ oddLeafN x) (hx : OddFitsP paperLengthsP x)
    (hleaf : x.2.2.1 = 3 * 2 ^ (cc.1 + 1)) (hx1 : 0 < x.1) (hxn : x.1 = w.n) :
    OddSupplyAtPW.{1, v} x (printedPeriodOf cc.1) c w L :=
  nativeOddSupplyAtPW B U hU X fix hut law symm hn gram x (printedPeriodOf cc.1) c w L G₀ rows fin hne mate hΞ hk hk0
    hx1 hp
    (liftListedData_of_inputsPW B.native (RuN) (XN) (HruN) (FixN) (HutN) (LawN) (SymmN) hn (GramN) x c w L
      (G₀.native act) (fun Y => NativeSpan.rowState (rows Y.obj)) (NativeSpan.finiteDimensional fin)
      (native_selfMate X mate)
      (nativeColumnInputs B U hU X fix hut law symm hn gram x c w cc hcc (rows (𝟙_ C)) hfs c₀ CD₀ pc qc Ψc lifts
        kP kQ Tl e he hsum enc hmix hrule htup hhx hrorth htwist hcup hboxed hiso Dr T Mi ℓ hℓ nat hnat hpal hchart
        q₀ q₀_eq D₀ C₀ raw N roots even lam detects coprime lam_pos hq rep
        (fun b => (hW b).trans (SymPlGH.Evaluation.Odd.Record.oddTableK_mul_le_oddDimP _)) hp period_eq leaf_len
        two_le)
      hk hk0 hΞ hmom hwn hcexp hm hx hleaf hxn (fun b => (card_wireLetter (XN) kP kQ G₀ b).trans_le (hW b)))

end Native

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Decision.Loops.Cut (paperLengthsP)

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Compile.Bal (oddTableQ)
open SymPlGH.Decision.Run (SheetCode)
open SymPlGH.Decision.Branch (PrimCert CycCode cycOf)
open SymPlGH.Decision.Compile.Bal.OddPal (oddGens sortK)
open SymPlGH.Decision.Compile.Bal.OddCol (OddLeafRow card_optionLeafRow sortIota leafWordD leafLit encVec litQ litC
  NormMoments NormCExp OddFitsP oddGBP oddGensN)
open SymPlGH.Decision.Compile.Bal.Graded (OddSupplyAtPW)
open SymPlGH.Decision.Compile.Bal.OddCol (printedPeriodOf)
open SymPlGH.Evaluation.Odd.Detectors.Alpha (nativeOddSupplyAt_of_inputsPW)

open SymPlGH.Decision.Loops.Cut (OddLengths PlainLengths)


variable (Lf : ExactFieldPresentation) {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P}
  {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1)

set_option hygiene false in
local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

set_option hygiene false in
local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

variable (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

set_option hygiene false in
local notation "Real" => famUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

set_option hygiene false in
local notation "Bridge" => famBridge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

set_option hygiene false in
local notation "Lifts" => fun (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) =>
  M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
    (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
    (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) (ofLex x)

set_option hygiene false in
local notation "Tlf" =>
  famTwistLines M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀

set_option hygiene false in
local notation "SN" => rnatPlacement Lf M xfer O positive conj keep roots

set_option hygiene false in
local notation "ExtN" => famExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

set_option hygiene false in
local notation "GW" => ReadWords.functor (ReadWords.extRead (Act) (Fm).toShores.read)

set_option hygiene false in
local notation "LawF" => famLifts_anchorLaw M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
  l₀ hl₀ r₀ hr₀ hw h_vv c₀ lxfer

include d l₀ hl₀ r₀ hr₀ h_vv in
/-- **The supply of the sorted odd branch at the datum of a support pair, at the stable length of Step 5**
with the full corner `V` (`V Vᴴ = 1`) of positive rank and the slots `l₀`, `r₀` of the cell of the last pair:
`nativeOddSupplyAt_of_inputsP` at the lifts of the shores, the twist lines of the slot units, the encodings `ey` of the
literals, the native states of the record and the sizes of the datum, within integers `x` whose bound dominates `q`
and whose period is the tag period, given the literal states of the leaf rows on the record words, the sort
encodings, the typed letters with the chart of the tested word, the replica of the cyclic datum, a certificate with
normalized moments and two-power table on at most `x.1` colours whose cyclic palette has at most `oddGensN x.1 x.2.1`
generators, and integers that fit the odd column supply. -/
theorem pairOddSupplyAtPW (lxfer : LocalToFine D period M.X hl hr) (x : SymPlGH.Decision.Compile.Bal.OddInts)
    (cc : CycCode) [NeZero cc.2.2.1] {c' : SheetCode} {w : PrimCert} (L : List ℝ) (hcc : cycOf c' w = some cc)
    (ey : Fin (litQ cc) ≃ Fin q)
    (hs : ∀ ρ : Option (OddLeafRow cc), (SN).StateMem O.sort O.res (.word (recWord rnatRecLetter (leafWordD cc ρ)))
      (Matrix.of fun y (_ : WordIdx (rnatDatum Lf M xfer O).letterDim []) =>
        leafLit cc (sortIota cc) ρ (litIndex (D := rnatDatum Lf M xfer O) rnatRecLetter
          (famEps Lf M xfer O positive conj keep roots ey) (leafWordD cc ρ) y) 0))
    (hq : q ≤ oddTableQ x.1 x.2.1) (hh : C.tagPeriod = x.2.1)
    (hboxed : ∀ y, SymPlGH.Decision.Compile.Boxed (litQ cc ^ sortK cc y) (litQ cc) (sortIota cc y))
    (hiso : ∀ y, SymPlGH.Decision.Compile.fmul (litQ cc) (litQ cc ^ sortK cc y) (litQ cc)
      (SymPlGH.Decision.Compile.fadj (litQ cc ^ sortK cc y) (litQ cc) (sortIota cc y)) (sortIota cc y) =
        SymPlGH.Decision.Compile.fid (litQ cc))
    {P₀ : Presentation (litQ cc) (litQ cc)} {R₀' : ResiduePalette P₀} (Dr : FramedProductData P₀ R₀')
    (T : ThetaData Dr.residuePalette Dr.presentation.field.complexEmbedding)
    (Mi : ComplexMirror Dr.residuePalette Dr.presentation.field.complexEmbedding)
    (ℓ : SymPlGH.Evaluation.Odd.Typed.Letter Dr.residuePalette) (hℓ : ℓ.1 = false)
    (hchart : ∀ u ∈ famNatRec Lf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀
        (List.replicate (2 * 2 ^ (cc.1 + 1)) false),
      ∃ φ ∈ (typedAlphabet Dr.residuePalette Dr.presentation.field.complexEmbedding).homSpan .empty
          (.tensor (.letter ℓ) (.letter ℓ)),
        SymPlGH.Decision.Diagram.flat (C := litC cc) 2 0
          (fun ys _ => star (encVec (GW) (ExtN)
            (famEnc M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ ey)
            (List.replicate (2 * 2 ^ (cc.1 + 1)) false)
            fun r _ => if r = SymPlGH.Decision.Diagram.idx (ys.flatMap (List.replicate (2 ^ (cc.1 + 1)))) then 1
              else 0) ⬝ᵥ u) =
        SymPlGH.Decision.Compile.matFM (dim := fun _ => litQ cc) (X := .empty)
          (Y := (pinLetters T).realization.realize (.tensor (.letter ℓ) (.letter ℓ)))
          ((pinLetters T).realization.chart (.tensor (.letter ℓ) (.letter ℓ)) * φ))
    (q₀ : ℕ) [NeZero q₀] (q₀_eq : q₀ = w.n) {Po : Presentation q₀ q₀} {Ro : ResiduePalette Po}
    (D₀ : FramedProductData Po Ro) {period₀ : ℕ} (C₀ : FramedCyclicPresentation D₀ period₀)
    (raw : C₀.HasFiniteRawType) (N : ℕ) (rts : SymPlGH.Decision.ReplicaDatum.RootsAt D₀.presentation N)
    (even : Even N) (lam : Fin (3 + 1) → ℕ) (detects : SymPlGH.Decision.Arithmetic.DetectsTorsion N lam)
    (coprime : ∀ i, (lam i).Coprime N) (lam_pos : ∀ i, 0 < lam i) (hq₀ : q₀ ^ (3 + 1) = litQ cc)
    (rep : SymPlGH.Decision.ReplicaDatum.MixedReplicaOver D₀ Dr (fun i => lam (Fin.rev i)) hq₀)
    (period_eq : x.2.1 = 2 ^ (cc.1 + 1)) (leaf_len : ∀ ρ, (leafWordD cc ρ).length ≤ x.2.2.1)
    (two_le : 2 ≤ x.2.2.1) (hrank : 0 < r) (hmom : NormMoments w) (hwn : w.n ≤ x.1) (hcexp : NormCExp w)
    (hlen : (oddGens cc).length ≤ oddGensN x.1 x.2.1) (hx : OddFitsP paperLengthsP x)
    (hleafB : x.2.2.1 = 3 * 2 ^ (cc.1 + 1)) (hx1 : 0 < x.1) (hxn : x.1 = w.n) :
    OddSupplyAtPW.{1, 0} x (printedPeriodOf cc.1) c' w L := by
  have hleaf := famSlotLeaves_realized Lf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
    h_vv c₀ cc _ fun ρ => famEncState_mem Lf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
      h_vv c₀ ey (leafWordD cc ρ) (leafLit cc (sortIota cc) ρ) (hs ρ)
  have hX : ∀ b, Fintype.card (M.outerFamily.X b) ≤ oddTableQ x.1 x.2.1 :=
    fun b => (M.card_outerFamily_X_le b).trans hq
  have hk0 := cornerRefFrobenius_k_pos O.res hV hp hrank
  exact nativeOddSupplyAt_of_inputsPW (Bridge) (Real)
    (famUnitReal_atPosition M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) (Lifts)
    (famLifts_fix M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)
    (famHut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) (LawF)
    (famLifts_symm M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
      lxfer (LawF))
    (famLifts_n M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)
    (famLifts_gram M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)
    x c' w L cc hcc (ReadWords.wordRows _) (ReadWords.word_finiteDimensional _)
    (ReadWords.word_unit_ne_of_pos _ hk0)
    (famLifts_selfMate M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)
    (famExt_fullSupport M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) c₀
    (famChartData M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
      (M.conjChart_hom_of_cyclic conj keep roots) c₀) (Fm).pc (Fm).qc
    (famPsi M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
      (M.conjChart_hom_of_cyclic conj keep roots) c₀) (fun a => ⟨toLex a, rfl⟩) (Sum.inl c₀.2) (Sum.inr c₀.1)
    (Tlf) (slotUnit O.res hV) (slotUnit_twist O.res hV h_vv) (sum_slotUnit O.res hV)
    (famEnc M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ ey)
    (famRealMixed Lf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ h_vv hleaf)
    (famLifts_projRule M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
      lxfer)
    (famLiftTuples Lf M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
      lxfer hq hleaf) hh
    (famEnc_rorth M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ ey)
    (famEnc_twist_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀ ey)
    (famEnc_cup_val M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ cc ey)
    hboxed hiso Dr T Mi ℓ hℓ
    (famNatRec Lf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)
    (fun B' hB' v hv => famNatRec_map Lf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀
      B' hB' v hv)
    (fun g e => famNatRec_palette Lf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ h_vv
      hleaf e)
    hchart q₀ q₀_eq D₀ C₀ raw N rts even lam detects coprime lam_pos hq₀ rep
    (fun b => card_famWire_le M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ hq b)
    (fun y => card_famProbe_le M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw hq c₀
      (ofLex y))
    period_eq leaf_len two_le
    (M.card_famShores_le O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv hX) (M.cornerRefFrobenius_k_le_oddTableK O hV hX) hk0
    hmom hwn hcexp
    (card_famLeaves_le M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀ hq cc hlen
      period_eq.symm) hx hleafB hx1 hxn

end SymPlGH.Evaluation.Odd.Record
