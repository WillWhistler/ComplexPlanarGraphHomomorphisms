module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairReads
public import SymPlGH.Evaluation.Odd.Record.Bent.BentVacuumPairConj
public import SymPlGH.Evaluation.Odd.Structure.ShorePairMirror

/-!
# Two letters pass the bent densities at the mirror shore of the cell on the conjugate total-zero pair (Lemma 15.16)

Lemma 15.16 (in its proof, cabling letter by letter, a word in `D` and `D^v` of total
opened grade zero sends `x (x) p_t` to `p_t (x) x`), at the ordinary passages of the padding of the mirror shore at an
outer opening whose last two slots carry the cell, on the range of the conjugate `P̄_DD = ∑ₓ P_x ⊗ P_xᵀ` of the
total-zero pair of the fine strand `D_R`: the total-zero pair of the lifts at the mirror shores.

* `CellWordR.pairBentReadsConj`: the cable of two letters of the bent passage of `c^A`, `c'^A` passes the density of
  the bent state of the compression `ι'ᴴ X ι` literally on the range of `P̄_DD`
  (`FineCodeData.bentCable_pairReadsConj_of_scaled`);
* `cell_pairReadsRConj`: **the cable of two letters of the bent passage of the ordinary passages at the mirror shore
  passes the density of the bent state of the padded map `f⁺` literally on the range of `P̄_DD`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Evaluation.Odd.Detectors (vtens bentCableMat bentState stateCol paddedBent)
open SymPlGH.Evaluation.Odd.Detectors.Density (vecOf)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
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

local notation "Yc" => baseY ShoreCharged (shoreFine M xfer (rightFine M xfer))
local notation "Pc" => baseCar (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))
local notation "passc" => Fine.passesCarrier_word O.res hV hp _
  (jointPass M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O pDL pAR pL1 pLv pAL pR1 pRv pDR)
local notation "Bc" => baseFrameBank (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))
  xfer C positive conj keep roots finite O.sort
local notation "fullc" => Fine.frameAct O.res hV hp (Pc) (passc) (Bc)
local notation "Fdc" => baseFrameData (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))
  xfer C positive conj keep roots
set_option quotPrecheck false in
local notation "hmemc" => fun {u v : Word (ShoreCharged ⊕ Bool)}
  {N : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc v) (S.outer.Tup O.sort × Fine.wordTy Yc u) ℂ}
  (h : N ∈ (Bc).mem u v) => (Fdc).bank_subset_mem O.sort h
local notation "CWR" =>
  CellWordR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

namespace CellWordR

variable {M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw}

variable (lxfer : LocalToFine D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)

include lxfer h_vv in
/-- **The cable of two letters of the bent passage of two cell words of the mirror shore passes the density of the
bent state of the compression of a member literally on the range of the conjugate total-zero pair** (Lemma 15.16,
Steps 1–3, at the full frame). -/
theorem pairBentReadsConj (W W' : CWR) [Nonempty W.K] [Nonempty W'.K]
    {X : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc W'.padRange.base)
      (S.outer.Tup O.sort × Fine.wordTy Yc W.padRange.base) ℂ}
    (hX : X ∈ (Bc).mem W.padRange.base W'.padRange.base)
    {y : FineProbeLabel pair.rightSupport pair.leftSupport true ×
      FineProbeLabel pair.rightSupport pair.leftSupport true → ℂ}
    (hy : (d.totalZeroPair true).map star *ᵥ y = y) :
    successiveCablePassage (bentCableMat (W.cA h_vv) (W'.cA h_vv)) (bentCableMat (W.cA h_vv) (W'.cA h_vv)) *ᵥ
        vtens y (vecOf (vecMulVec (bentState (W'.ιᴴ * X * W.ι)) (star (bentState (W'.ιᴴ * X * W.ι))))) =
      vtens (vecOf (vecMulVec (bentState (W'.ιᴴ * X * W.ι)) (star (bentState (W'.ιᴴ * X * W.ι))))) y :=
  d.bentCable_pairReadsConj_of_scaled true (W.cA h_vv) (W'.cA h_vv) (W.cA_blocks h_vv) (W'.cA_blocks h_vv) W.HW_iso
    W'.HW_iso (W.rangeWire h_vv lxfer) (W'.rangeWire h_vv lxfer) (W.cA_mem h_vv lxfer d) (W'.cA_mem h_vv lxfer d)
    (lxfer.scaledMem_lift (compress_rangeMember_scaledMem (Fd := Fdc) hmemc (cell_slotCount_le O)
      (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv W.padRange W'.padRange hX W.iso W'.iso W.range W'.range)) hy

end CellWordR

variable (lxfer : LocalToFine D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)

include lxfer h_vv in
/-- **Two letters pass the bent densities at the padding of the mirror shore of the cell on the conjugate total-zero
pair** (Lemma 15.16, at the padded passage): for cell words `W i`, `W j` of the mirror shore and a map `f` whose
padded transport is actual over the whole bank, the cable of two letters of the bent passage of the ordinary passages
passes the density of the bent state of `f⁺` literally on the range of `P̄_DD = ∑ₓ P_x ⊗ P_xᵀ` of the fine strand
`D_R`. -/
theorem cell_pairReadsRConj {ι : Type} (W : ι → CWR) {i j : ι} {f : (W i).A ⟶ (W j).A}
    (hf : baseHom (BimCat.bimMonoidalDagger.adjoint (W i).padRange.j ≫ CellWordR.padHom f ≫ (W j).padRange.j) ∈
      (fullc).actual)
    (x : FineProbeLabel pair.rightSupport pair.leftSupport true ×
      FineProbeLabel pair.rightSupport pair.leftSupport true → ℂ) :
    successiveCablePassage
        (Detectors.PaddingPresentations.bentMat
          (cellPaddingR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
          (fun i => (W i).cP) i j)
        (Detectors.PaddingPresentations.bentMat
          (cellPaddingR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
          (fun i => (W i).cP) i j) *ᵥ
        vtens ((d.totalZeroPair true).map star *ᵥ x)
          (vecOf (vecMulVec (stateCol (paddedBent (cellPaddingR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
              conj keep roots l₀ hl₀ r₀ hr₀ hw).toPaddingData f))
            (star (stateCol (paddedBent (cellPaddingR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
              keep roots l₀ hl₀ r₀ hr₀ hw).toPaddingData f))))) =
      vtens (vecOf (vecMulVec (stateCol (paddedBent (cellPaddingR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
              positive conj keep roots l₀ hl₀ r₀ hr₀ hw).toPaddingData f))
            (star (stateCol (paddedBent (cellPaddingR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
              keep roots l₀ hl₀ r₀ hr₀ hw).toPaddingData f)))))
        ((d.totalZeroPair true).map star *ᵥ x) := by
  have hobtain := CellWordR.exists_padMember (W i) (W j) hf
  obtain ⟨X, hX, hXr⟩ := hobtain
  have hy : (d.totalZeroPair true).map star *ᵥ ((d.totalZeroPair true).map star *ᵥ x) =
      (d.totalZeroPair true).map star *ᵥ x := by
    rw [Matrix.mulVec_mulVec, (d.totalZeroPair_map_star_idem true).eq]
  by_cases hKi : Nonempty (W i).K
  · by_cases hKj : Nonempty (W j).K
    · exact Detectors.PaddingPresentations.pairReads_of_frame
        (cellPaddingR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
        (fun i => (W i).cP) ((W i).cA h_vv) ((W j).cA h_vv)
        (Coord.ofMat ((W i).ιᴴ * rangeFrame (W i).padRange)) (Coord.ofMat ((W j).ιᴴ * rangeFrame (W j).padRange))
        ((W i).cA_reduces h_vv) ((W j).cA_reduces h_vv) (CellWordR.compress_readsX hXr)
        ((W i).pairBentReadsConj h_vv lxfer d (W j) hX hy)
    · have : IsEmpty (W j).K := not_nonempty_iff.mp hKj
      funext q
      exact ((isEmpty_of_restrictFrame (W j).padRange (W j).range).false q.1.1.2).elim
  · have : IsEmpty (W i).K := not_nonempty_iff.mp hKi
    funext q
    exact ((isEmpty_of_restrictFrame (W i).padRange (W i).range).false q.1.1.1).elim

end SymPlGH.Evaluation.Odd.Record
