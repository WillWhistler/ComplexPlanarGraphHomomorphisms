module

public import SymPlGH.Paper.PlainLengths.SumTop
public import SymPlGH.Evaluation.Odd.Record.OddSheetSupply

/-!
# Theorem 44.4 at the printed lengths of its proof

The supply of the sorted odd branch at every sheet, and the soundness and completeness of its bounded specification
(Theorem 44.4, `sortedOdd_soundComplete` of the library), with presentations by plain words, plain wires of chain
length `2q + 2`, the answer row counted for the two strings of a map together, and the lengths of the plain calculus
as a parameter `Λ : PlainLengths`:

* `nativeOddSupplyAt_of_inputsP`, `pairOddSupplyAtP`, `rnatOddSupplyAtP`, `sortedOdd_supplyP`: the supply of the
  branch within the integers `oddIntsP Λ c` at the bound `oddGBP Λ (oddIntsP Λ c)`;
* `sortedOdd_soundCompleteP`: **the bounded specification of the sorted odd branch with the size bound
  `oddCSizeP Λ (oddIntsP Λ) (oddGBP Λ ∘ oddIntsP Λ)` is sound and complete**, for valid lengths `Λ`;
* `sortedOdd_soundComplete_paper`: the instance at the lengths `paperLengthsP` of Steps 4 and 5 of the proof of
  Theorem 44.4.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
  SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded (OddSupplyAtP)
open SymPlGH.Decision.Compile.Bal.OddCol (OddLeafRow leafWordD leafLit litQ encVec cupLit sortIota NormMoments
  NormCExp OddFitsP oddGBP oddLeafN liftListedData_of_inputsP reqLenP)
open SymPlGH.Decision.Compile.Bal.OddPal (sortK)
open SymPlGH.Evaluation.Odd.Typed (pinLetters)
open SymPlGH.TwoSorted (Presentation ResiduePalette FramedProductData FramedCyclicPresentation)
open SymPlGH.Decision.ReplicaDatum (MixedReplicaOver)
open scoped TensorProduct Matrix

universe u v

variable {Λ : PlainLengths} (hΛ : Λ.Valid) (hMem : Λ.MemValid)
include hΛ hMem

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
/-- **The supply of the sorted odd branch from the column inputs on the native span**: the column inputs at the native
lift detectors from the facts of `D` (`nativeColumnInputs`), the listed data from the column inputs
(`liftListedData_of_inputsP`) and the supply from the listed data (`nativeOddSupplyAtP`), at the bound `oddGBP Λ x` of
the integers `x`. -/
theorem nativeOddSupplyAt_of_inputsP (x : SymPlGH.Decision.Compile.Bal.OddInts) (c : SymPlGH.Decision.Run.SheetCode)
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
      SymPlGH.Decision.Compile.Bal.oddDimP (SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1))
    (hp : ∀ y, Fintype.card (G₀.obj (S (side y)).probe.obj).bim.ι ≤
      SymPlGH.Decision.Compile.Bal.oddDimP (SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1))
    (period_eq : x.2.1 = 2 ^ (cc.1 + 1)) (leaf_len : ∀ ρ, (leafWordD cc ρ).length ≤ x.2.2.1)
    (two_le : 2 ≤ x.2.2.1)
    (hΞ : Fintype.card Ξ ≤ 2 * SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1)
    (hk : F₀.k ≤ SymPlGH.Decision.Compile.Bal.oddTableK (SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1))
    (hk0 : 0 < F₀.k) (hmom : NormMoments w) (hwn : w.n ≤ x.1) (hcexp : NormCExp w)
    (hm : Fintype.card (Option (OddLeafRow cc) × Tl.Gl) ≤ oddLeafN x) (hx : OddFitsP Λ x) :
    OddSupplyAtP.{1, v} Λ x (reqLenP Λ x) (oddGBP Λ x) c w L :=
  (nativeOddSupplyAtP Λ) B U hU X fix hut law symm hn gram x (reqLenP Λ x) (oddGBP Λ x) c w L G₀ rows fin hne mate hΞ hk
    hp
    ((liftListedData_of_inputsP hΛ hMem) B.native (RuN) (XN) (HruN) (FixN) (HutN) (LawN) (SymmN) hn (GramN) x c w L
      (G₀.native act) (fun Y => NativeSpan.rowState (rows Y.obj)) (NativeSpan.finiteDimensional fin)
      (native_selfMate X mate)
      (nativeColumnInputs B U hU X fix hut law symm hn gram x c w cc hcc (rows (𝟙_ C)) hfs c₀ CD₀ pc qc Ψc lifts
        kP kQ Tl e he hsum enc hmix hrule htup hhx hrorth htwist hcup hboxed hiso Dr T Mi ℓ hℓ nat hnat hpal hchart
        q₀ q₀_eq D₀ C₀ raw N roots even lam detects coprime lam_pos hq rep hW hp period_eq leaf_len two_le)
      hk hk0 hΞ hmom hwn hcexp hm hx)

end Native

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Evaluation.Odd.Record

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
  NormMoments NormCExp OddFitsP oddGBP oddGensN reqLenP)
open SymPlGH.Decision.Compile.Bal.Graded (OddSupplyAtP)

open SymPlGH.Decision.Loops.Cut (OddLengths PlainLengths)

variable {Λ : PlainLengths} (hΛ : Λ.Valid) (hMem : Λ.MemValid)
include hΛ hMem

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
/-- **The supply of the sorted odd branch at the datum of a support pair**
with the full corner `V` (`V Vᴴ = 1`) of positive rank and the slots `l₀`, `r₀` of the cell of the last pair:
`nativeOddSupplyAt_of_inputsP` at the lifts of the shores, the twist lines of the slot units, the encodings `ey` of the
literals, the native states of the record and the sizes of the datum, within integers `x` whose bound dominates `q`
and whose period is the tag period, given the literal states of the leaf rows on the record words, the sort
encodings, the typed letters with the chart of the tested word, the replica of the cyclic datum, a certificate with
normalized moments and two-power table on at most `x.1` colours whose cyclic palette has at most `oddGensN x.1 x.2.1`
generators, and integers that fit the odd column supply. -/
theorem pairOddSupplyAtP (lxfer : LocalToFine D period M.X hl hr) (x : SymPlGH.Decision.Compile.Bal.OddInts)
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
    (hlen : (oddGens cc).length ≤ oddGensN x.1 x.2.1) (hx : OddFitsP Λ x) :
    OddSupplyAtP.{1, 0} Λ x (reqLenP Λ x) (oddGBP Λ x) c' w L := by
  have hleaf := famSlotLeaves_realized Lf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
    h_vv c₀ cc _ fun ρ => famEncState_mem Lf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
      h_vv c₀ ey (leafWordD cc ρ) (leafLit cc (sortIota cc) ρ) (hs ρ)
  have hX : ∀ b, Fintype.card (M.outerFamily.X b) ≤ oddTableQ x.1 x.2.1 :=
    fun b => (M.card_outerFamily_X_le b).trans hq
  have hk0 := cornerRefFrobenius_k_pos O.res hV hp hrank
  exact (nativeOddSupplyAt_of_inputsP hΛ hMem) (Bridge) (Real)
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
    (fun b => (card_famWire_le M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ hq b).trans
      (oddTableK_mul_le_oddDimP _))
    (fun y => card_famProbe_le M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw hq c₀
      (ofLex y))
    period_eq leaf_len two_le
    (M.card_famShores_le O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv hX) (M.cornerRefFrobenius_k_le_oddTableK O hV hX) hk0
    hmom hwn hcexp
    (card_famLeaves_le M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀ hq cc hlen
      period_eq.symm) hx

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Detectors.Alpha
open SymPlGH.Decision.Run (SheetCode Denotes)
open SymPlGH.Decision.Branch (PrimaryData PrimCert CertMatches CycCode cycOf nuN primCands primaryCertFull)
open SymPlGH.Decision.Compile.Bal.OddCol (oddIntsP le_oddTableQ_oddIntsP oddIntsP_period oddIntsP_leaf_len
  oddIntsP_two_le oddFitsP_oddIntsP oddIntsP_computable oddGBP_oddIntsP_computable litQ_eq_of_cert cexpTable_hadamard
  sortIota sortIota_boxed sortIota_iso leafWordD encVec litC NormMoments NormCExp oddGBP length_oddGens_le reqLenP
  reqLenP_oddIntsP_computable)
open SymPlGH.Decision.Compile.Bal.Graded (OddSupplyAtP oddGSpec oddMoreW oddMoreW_computable oddCSizeP
  oddCSizeP_computable sortedOdd_soundComplete_of_supplyP)
open SymPlGH.Decision.Arithmetic (sortedLam sortedLam_coprime sortedLam_pos detectsTorsion_sortedLam)
open PlanarCounting.Statement (ExactFieldPresentation)

open SymPlGH.Decision.Loops.Cut (OddLengths PlainLengths paperLengthsP paperLengthsP_valid paperLengthsP_memValid)

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} {P : PrimaryData F B}

set_option hygiene false in
local notation "GWX" => ReadWords.functor (ReadWords.extRead (pairAct X.M X.xfer X.O X.cornerV X.cornerV_mem X.pass_dl
  X.pass_ar X.pass_l1 X.pass_lv X.pass_al X.pass_r1 X.pass_rv X.pass_dr OddRNatDatum.colours_pos X.conj X.keep X.roots
  (oddReplica P) X.finite) (X.M.pairFam X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_dr X.pass_al X.pass_ar X.pass_l1
  X.pass_lv X.pass_r1 X.pass_rv).toShores.read)

set_option hygiene false in
local notation "ExtX" => famExt X.M X.xfer X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_ar X.pass_l1 X.pass_lv
  X.pass_al X.pass_r1 X.pass_rv X.pass_dr OddRNatDatum.colours_pos X.conj X.keep X.roots X.hw X.lastCell

set_option hygiene false in
local notation "EncX" => famEnc X.M X.xfer X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_ar X.pass_l1 X.pass_lv X.pass_al
  X.pass_r1 X.pass_rv X.pass_dr OddRNatDatum.colours_pos X.conj X.keep X.roots X.hw X.lastCell
  (oddRepNum (cc_n_eq hm hcc))

set_option hygiene false in
local notation "NatX" => famNatRec F X.M X.xfer X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_ar X.pass_l1 X.pass_lv
  X.pass_al X.pass_r1 X.pass_rv X.pass_dr OddRNatDatum.colours_pos X.conj X.keep X.roots X.hw X.lastCell

set_option hygiene false in
local notation "Rl" => FramedCyclicPresentation.localPalette (oddReplicaFrame P) (2 ^ P.t)

set_option hygiene false in
local notation "SortX" => oddSortLetter (Rl) (2 ^ (cc.1 + 1)) (oddLeft_dvd hm hcc) (oddRight_dvd hm hcc) (false, 0)

set_option hygiene false in
local notation "T₀" => List.replicate (2 * 2 ^ (cc.1 + 1)) false

set_option hygiene false in
local notation "XF" => (⟨oddReplicaFrame P⟩ : FramedAt (P.n ^ 4))

set_option hygiene false in
local notation "DrX" => (FramedAt.cast hlit (XF)).D

set_option hygiene false in
local notation "ℓX" => castLetter hlit (XF) (localPalette_oddReplica P) (SortX)

set_option hygiene false in
local notation "TX" => castTheta hlit (XF) (localPalette_oddReplica P) (thetaData (oddReplica P)
  OddRNatDatum.colours_pos)

section Lengths

variable {Λ : PlainLengths} (hΛ : Λ.Valid) (hMem : Λ.MemValid)
include hΛ hMem

/-- **The supply of the sorted odd branch at the datum of the odd branch at a sheet**: at a certificate describing the
outcome `P`, with normalized moments and two-power table, whose cyclic datum has at most `c.rows` colours and index
`ν₂(N)`, the support pair of the odd replica supplies the branch within the integers `oddIntsP Λ c` at the bound
`oddGBP Λ (oddIntsP Λ c)` (`pairOddSupplyAtP` at the fields of `X`). -/
theorem rnatOddSupplyAtP (X : OddRNatDatum P) {c : SheetCode} {w : PrimCert} (hm : CertMatches w P)
    {cc : CycCode} [NeZero cc.2.2.1] (hcc : cycOf c w = some cc) (hrows : P.n ≤ c.rows) (ht : P.t = nuN c)
    (hmom : NormMoments w) (hcexp : NormCExp w) (L : List ℝ) :
    OddSupplyAtP.{1, 0} Λ (oddIntsP Λ c) (reqLenP Λ (oddIntsP Λ c)) (oddGBP Λ (oddIntsP Λ c)) c w L := by
  have hq : P.n ^ 4 ≤ SymPlGH.Decision.Compile.Bal.oddTableQ (oddIntsP Λ c).1 (oddIntsP Λ c).2.1 :=
    (le_oddTableQ_oddIntsP Λ) hrows
  have hwt : w.t = nuN c := hm.2.2.2.1.symm.trans ht
  have hlit : P.n ^ 4 = SymPlGH.Decision.Compile.Bal.OddCol.litQ cc := (litQ_eq_of_cert hcc hm).symm
  have hq₀ : P.n ^ (3 + 1) = SymPlGH.Decision.Compile.Bal.OddCol.litQ cc := hlit
  have : NeZero P.n := ⟨P.n_pos.ne'⟩
  have h3 : Nat.Coprime 3 (2 ^ (P.t + 1)) := Nat.Coprime.pow_right _ (by norm_num)
  have hev : Even (2 ^ (P.t + 1)) := Nat.even_pow.mpr ⟨even_two, Nat.succ_ne_zero _⟩
  have hhx : (oddReplica P).tagPeriod = (oddIntsP Λ c).2.1 := by
    show 2 ^ (P.t + 1) = 2 ^ (nuN c + 1)
    rw [ht]
  have hper := (oddIntsP_period Λ) hcc hwt
  have hwn : w.n ≤ (oddIntsP Λ c).1 := hm.2.2.1 ▸ hrows
  exact (pairOddSupplyAtP hΛ hMem) F X.M X.xfer X.d X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_ar X.pass_l1 X.pass_lv
      X.pass_al
    X.pass_r1 X.pass_rv X.pass_dr OddRNatDatum.colours_pos X.conj X.keep X.roots X.lastSlotL X.lastSlotL_spec
    X.lastSlotR X.lastSlotR_spec X.hw X.cornerV_proj X.lastCell X.lxfer (oddIntsP Λ c) cc L hcc
    (oddRepNum (cc_n_eq hm hcc)) (fun ρ => famLeafLit_mem X hm hcc F ρ) hq hhx (sortIota_boxed cc)
    (sortIota_iso (cexpTable_hadamard hcc hm)) (DrX) (TX)
    (castMirror hlit (XF) (localPalette_oddReplica P) (Classical.choice (exists_localComplexMirror (oddReplica P))))
    (ℓX) (castLetter_fst hlit (XF) (localPalette_oddReplica P) (SortX)) (rnat_chart X hm hcc hlit)
    P.n hm.2.2.1 P.frame P.cyclic X.raw P.cyclic.tagPeriod P.cyclic.rootsAt hev
    sortedLam (detectsTorsion_sortedLam P.cyclic.tag_period_positive hev h3) (sortedLam_coprime h3) sortedLam_pos hq₀
    (rnatRep hlit hq₀) hper ((oddIntsP_leaf_len Λ) hcc hwt) ((oddIntsP_two_le Λ) c) X.rank_pos hmom hwn hcexp
    (length_oddGens_le hmom hwn hcc hper.symm) ((oddFitsP_oddIntsP Λ) c)

/-- **The canonical certificate supplies the sorted odd branch**: at a code of the branch
`sortedOdd` denoting a sheet of finite raw type, the certificate of the choices is a candidate passing
the full check at which the branch is supplied within the integers `oddIntsP Λ c` at the bound `oddGBP Λ (oddIntsP Λ
c)`. -/
theorem sortedOdd_supplyP (c : SheetCode) (S : SymPlGH.Assembly.EdgeProblem) (L : List ℝ)
    (hb : SymPlGH.Decision.Branch.branchOf c = .sortedOdd) (hd : Denotes c S) (hS : S.IsSheet) (hF : S.FRT)
    (_ : SymPlGH.Decision.Compile.Bal.Described c S L) :
    ∃ w ∈ primCands c, primaryCertFull c w = true ∧
      OddSupplyAtP.{1, 0} Λ (oddIntsP Λ c) (reqLenP Λ (oddIntsP Λ c)) (oddGBP Λ (oddIntsP Λ c)) c w L := by
  cases S with
  | ordinary P =>
    exact absurd hd.1 (by simp [SymPlGH.Decision.Branch.ordinary_false_of_isSortedB
      (SymPlGH.Decision.Bounded.sorted_of_branch (.inl hb)), SymPlGH.Assembly.EdgeProblem.isOrdinary])
  | sorted F B =>
    obtain ⟨w, hw, hp, hmom, hcexp, P, hm, hn, ht, ⟨X⟩⟩ := exists_oddRNatDatum hb hd hS hF
    obtain ⟨cc, hcc, hcn⟩ := SymPlGH.Decision.Even.Cert.cycOf_n c w
    have : NeZero cc.2.2.1 := ⟨by rw [hcn, ← hm.2.2.1]; exact P.n_pos.ne'⟩
    exact ⟨w, hw, hp, (rnatOddSupplyAtP hΛ hMem) X hm hcc (hn.trans_eq hd.2.1.symm) ht hmom hcexp L⟩

/-- **The bounded specification of the sorted odd branch is sound and complete**: the
specification of the graded odd branch at the integers `oddIntsP Λ` and the bound `oddGBP Λ` (`hsoS`, `hsoC`). -/
theorem sortedOdd_soundCompleteP :
    SymPlGH.Decision.Bounded.BranchSoundBP (fun _ => oddGSpec oddMoreW oddMoreW_computable
        (oddCSizeP Λ (oddIntsP Λ) (fun c => reqLenP Λ (oddIntsP Λ c))
          fun c => oddGBP Λ (oddIntsP Λ c))
        ((oddCSizeP_computable hΛ hMem) (oddIntsP_computable hΛ hMem) (reqLenP_oddIntsP_computable hΛ hMem)
          (oddGBP_oddIntsP_computable hΛ hMem)))
      .sortedOdd ∧
    SymPlGH.Decision.Bounded.BranchCompleteB (fun _ => oddGSpec oddMoreW oddMoreW_computable
        (oddCSizeP Λ (oddIntsP Λ) (fun c => reqLenP Λ (oddIntsP Λ c))
          fun c => oddGBP Λ (oddIntsP Λ c))
        ((oddCSizeP_computable hΛ hMem) (oddIntsP_computable hΛ hMem) (reqLenP_oddIntsP_computable hΛ hMem)
          (oddGBP_oddIntsP_computable hΛ hMem)))
      .sortedOdd :=
  (sortedOdd_soundComplete_of_supplyP hΛ hMem) (oddIntsP_computable hΛ hMem) (reqLenP_oddIntsP_computable hΛ hMem)
      (oddGBP_oddIntsP_computable hΛ hMem)
      (sortedOdd_supplyP
      hΛ hMem)

end Lengths

/-- **Theorem 44.4 at the lengths `paperLengthsP`**: the bounded specification of the sorted odd branch, with the
integers `oddIntsP paperLengthsP` and the size bound `oddGBP paperLengthsP` of the grading part computed from the
lengths of Steps 4 and 5 in plain wires, is sound and complete: generating loops of at most `n_arr = 2k (k² + k² ℓ)`
arrows, grade wires of at most `l_grw = n_arr + (n_arr + 1) k` parts, at most `l_ord = max 2 (ℓ^{k²})` grade wires on
either side of a step, wraps of at most `l_cj = 2 l_grw + 2q + 3` plain wires, the objects of the steps and of the
carried wires of at most `l_rel` plain wires, memberships at the bound `max l_fix (l_cj mg)` (`detD0P_paper_eq`) and
generators of at most `m + 2n + 6` wires. -/
theorem sortedOdd_soundComplete_paper :
    SymPlGH.Decision.Bounded.BranchSoundBP (fun _ => oddGSpec oddMoreW oddMoreW_computable
        (oddCSizeP paperLengthsP (oddIntsP paperLengthsP) (fun c => reqLenP paperLengthsP (oddIntsP paperLengthsP c))
          fun c => oddGBP paperLengthsP (oddIntsP paperLengthsP c))
        (oddCSizeP_computable paperLengthsP_valid paperLengthsP_memValid (oddIntsP_computable paperLengthsP_valid
            paperLengthsP_memValid)
          (reqLenP_oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid)
          (oddGBP_oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid)))
      .sortedOdd ∧
    SymPlGH.Decision.Bounded.BranchCompleteB (fun _ => oddGSpec oddMoreW oddMoreW_computable
        (oddCSizeP paperLengthsP (oddIntsP paperLengthsP) (fun c => reqLenP paperLengthsP (oddIntsP paperLengthsP c))
          fun c => oddGBP paperLengthsP (oddIntsP paperLengthsP c))
        (oddCSizeP_computable paperLengthsP_valid paperLengthsP_memValid (oddIntsP_computable paperLengthsP_valid
            paperLengthsP_memValid)
          (reqLenP_oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid)
          (oddGBP_oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid)))
      .sortedOdd :=
  sortedOdd_soundCompleteP paperLengthsP_valid paperLengthsP_memValid

end SymPlGH.Evaluation.Odd.Record
