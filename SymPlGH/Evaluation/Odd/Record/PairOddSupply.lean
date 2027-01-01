module

public import SymPlGH.Evaluation.Odd.Record.NativeOddSupply
public import SymPlGH.Evaluation.Odd.Record.FamEncodings
public import SymPlGH.Evaluation.Odd.Record.FamEncStates
public import SymPlGH.Evaluation.Odd.Record.FamLeafStates
public import SymPlGH.Evaluation.Odd.Record.FamLiftTuples
public import SymPlGH.Evaluation.Odd.Record.FamNatStates
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftLaws
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamExchSymm
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamCharts
public import SymPlGH.Evaluation.Odd.Record.FamGradingSizes
public import SymPlGH.Evaluation.Odd.Record.FamProbeSize
public import SymPlGH.Evaluation.Odd.Record.FamSizes
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The supply of the sorted odd branch at the datum of a support pair (Section 44)

Section 44 (the table with the detectors, the native states, the
sizes) and Section 43.

* `card_optionLeafRow`: the leaf rows of the column form with the empty state number `1 + 2g + 2h`, `g` the number of
  generators of the cyclic palette and `h` the tag period;
* `card_famLeaves_le`: **the leaves of the table at the datum of a support pair**, one for every leaf row and every
  slot permutation, number at most `(1 + 2g + 2h)·(Q!)²` (Section 44: at most `(Q!)²` slot permutations);
* `pairOddSupplyAt`: **the supply of the sorted odd branch at the datum of a support pair** with a full corner of
  positive rank (`nativeOddSupplyAt_of_inputs` at the lifts, the twist lines, the encodings, the native states and the
  sizes of the datum), given the literal states of the leaf rows, the sort encodings, the typed letters with the
  chart of the tested word, the replica of the cyclic datum and the conditions on the certificate and the integers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open SymPlGH.Decision.Branch SymPlGH.Decision.Compile.Bal.OddPal

/-- **The leaf rows of the column form with the empty state number `1 + 2g + 2h`.** -/
theorem card_optionLeafRow (cc : CycCode) [NeZero cc.2.2.1] :
    Fintype.card (Option (OddLeafRow cc)) = 1 + 2 * (oddGens cc).length + 2 * 2 ^ (cc.1 + 1) := by
  rw [Fintype.card_option, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_bool, ZMod.card]
  ring

end SymPlGH.Decision.Compile.Bal.OddCol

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
  NormMoments NormCExp OddFits oddGB oddGensN)
open SymPlGH.Decision.Compile.Bal.Graded (OddSupplyAt)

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

open scoped Notation.Fm Notation.Act

variable (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

open scoped Notation.Real Notation.Bridge Notation.Lifts Notation.Tlf

set_option hygiene false in
local notation "SN" => rnatPlacement Lf M xfer O positive conj keep roots

open scoped Notation.ExtN Notation.GW_2

set_option hygiene false in
local notation "LawF" => famLifts_anchorLaw M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
  l₀ hl₀ r₀ hr₀ hw h_vv c₀ lxfer

/-! ### The leaves of the table -/

/-- **The leaves of the table at the datum of a support pair number at most `(1 + 2g + 2h)·(Q!)²`** (Section 44), for
`Q ≥ q`, at most `g` generators of the cyclic palette and the tag period `h`: one leaf for every leaf row of the column
form and every slot permutation, of which there are at most `(Q!)²`. -/
theorem card_famGl_le {Q : ℕ} (hq : q ≤ Q) : Fintype.card (Tlf).Gl ≤ Q.factorial ^ 2 :=
  card_slotPerm_le (n := S.outer.slotCount O.sort) fun s =>
    (O.full s).trans_le ((M.card_outerFamily_X_le s).trans hq)

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- The number of leaf rows is bounded by `1 + 2G + 2h` for at most `G` generators and `h = 2 ^ (c +
1)`. -/
theorem leafRows_le {cc : CycCode} {G h : ℕ} (hlen : (oddGens cc).length ≤ G) (hh : 2 ^ (cc.1 + 1) = h) :
    1 + 2 * (oddGens cc).length + 2 * 2 ^ (cc.1 + 1) ≤ 1 + 2 * G + 2 * h :=
  hh ▸ Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hlen) 1) _

/-- The number of family leaves is at most `(1 + 2G + 2h) (Q!)²`. -/
theorem card_famLeaves_le {Q G h : ℕ} (hq : q ≤ Q) (cc : CycCode) [NeZero cc.2.2.1]
    (hlen : (oddGens cc).length ≤ G) (hh : 2 ^ (cc.1 + 1) = h) :
    Fintype.card (Option (OddLeafRow cc) × (Tlf).Gl) ≤ (1 + 2 * G + 2 * h) * Q.factorial ^ 2 :=
  (Fintype.card_prod _ _).trans_le ((congrArg (· * _) (card_optionLeafRow cc)).trans_le
    (Nat.mul_le_mul (leafRows_le hlen hh)
      (card_famGl_le M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀ hq)))

/-! ### The supply -/

include d l₀ hl₀ r₀ hr₀ h_vv in
/-- **The supply of the sorted odd branch at the datum of a support pair** (Section 44 and Theorem 45.2)
with the full corner `V` (`V Vᴴ = 1`) of positive rank and the slots `l₀`, `r₀` of the cell of the last pair:
`nativeOddSupplyAt_of_inputs` at the lifts of the shores, the twist lines of the slot units, the encodings `ey` of the
literals, the native states of the record and the sizes of the datum, within integers `x` whose bound dominates `q`
and whose period is the tag period, given the literal states of the leaf rows on the record words, the sort
encodings, the typed letters with the chart of the tested word, the replica of the cyclic datum, a certificate with
normalized moments and two-power table on at most `x.1` colours whose cyclic palette has at most `oddGensN x.1 x.2.1`
generators, and integers that fit the odd column supply. -/
theorem pairOddSupplyAt (lxfer : LocalToFine D period M.X hl hr) (x : SymPlGH.Decision.Compile.Bal.OddInts)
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
    (hlen : (oddGens cc).length ≤ oddGensN x.1 x.2.1) (hx : OddFits x) :
    OddSupplyAt.{1, 0} x (SymPlGH.Decision.Compile.Bal.OddCol.reqLenLib x) (oddGB x) c' w L := by
  have hleaf := famSlotLeaves_realized Lf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
    h_vv c₀ cc _ fun ρ => famEncState_mem Lf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
      h_vv c₀ ey (leafWordD cc ρ) (leafLit cc (sortIota cc) ρ) (hs ρ)
  have hX : ∀ b, Fintype.card (M.outerFamily.X b) ≤ oddTableQ x.1 x.2.1 :=
    fun b => (M.card_outerFamily_X_le b).trans hq
  have hk0 := cornerRefFrobenius_k_pos O.res hV hp hrank
  exact nativeOddSupplyAt_of_inputs (Bridge) (Real)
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
