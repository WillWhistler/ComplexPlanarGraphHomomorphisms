module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairReads

/-!
# One letter passes the bent densities of the maps of the whole frame at the two shores of the cell (Lemma 15.16)

Lemma 15.16 (the initial reader: for `d` in the vacuum range `P_0 D`
it is `R(d ⊗ p_t) = p_t ⊗ d`, so the vacuum passes literally), at the ordinary passages of the
paddings of the left shore and of the mirror shore at an outer opening whose last two slots carry the cell, for the maps
whose padded transport is actual over the whole frame bank; Section 15.

* `cell_vacReads`: **the bent passage of the ordinary passages of the left shore passes the density of the bent
  state of the padded map `f⁺` literally on the vacuum range `P_0 D_L`**, for a map whose padded transport is actual
  over the whole bank (a member `X` of the bank carries the frame coordinates, `CellWord.exists_padMember`, and the
  compression `ι'ᴴ X ι` is a scaled member of the fine palette);
* `cell_vacReadsR`: the same at the mirror shore, on the vacuum range `P_0 D_R`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Evaluation.Odd.Detectors (bentCableMat bentState stateCol paddedBent)
open SymPlGH.Evaluation.Odd.Detectors.Density (tens tens' vecOf)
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
local notation "CW" => CellWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
local notation "CWR" =>
  CellWordR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
local notation "Padc" =>
  cellPadding M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
local notation "PadcR" =>
  cellPaddingR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

variable (lxfer : LocalToFine D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)

set_option maxHeartbeats 400000 in
include lxfer h_vv in
/-- **One letter passes the bent densities at the padding of the left shore of the cell** (Lemma 15.16, at
(2)): for cell words `W i`, `W j` and a map `f` whose padded transport is actual over the whole bank, the bent passage
of the ordinary passages (2) passes the density of the bent state of `f⁺` literally on the vacuum range `P_0 D_L` of
the fine strand. -/
theorem cell_vacReads {ι : Type} (W : ι → CW) {i j : ι} {f : (W i).A ⟶ (W j).A}
    (hf : baseHom (BimCat.bimMonoidalDagger.adjoint (W i).padRange.j ≫ CellWord.padHom f ≫ (W j).padRange.j) ∈
      (fullc).actual)
    (x : FineProbeLabel pair.rightSupport pair.leftSupport false → ℂ) :
    Detectors.PaddingPresentations.bentMat (Padc) (fun i => (W i).cP) i j *ᵥ
        tens (d.vacuumProj false *ᵥ x)
          (vecOf (vecMulVec (stateCol (paddedBent (Padc).toPaddingData f))
            (star (stateCol (paddedBent (Padc).toPaddingData f))))) =
      tens' (vecOf (vecMulVec (stateCol (paddedBent (Padc).toPaddingData f))
          (star (stateCol (paddedBent (Padc).toPaddingData f)))))
        (d.vacuumProj false *ᵥ x) := by
  obtain ⟨X, hX, hXr⟩ := CellWord.exists_padMember (W i) (W j) hf
  have hy : d.vacuumProj false *ᵥ (d.vacuumProj false *ᵥ x) = d.vacuumProj false *ᵥ x := by
    rw [Matrix.mulVec_mulVec, (d.vacuumProj_idem false).eq]
  by_cases hKi : Nonempty (W i).K
  · by_cases hKj : Nonempty (W j).K
    · exact Detectors.PaddingPresentations.bentMat_reads_of_frame (Padc) (fun i => (W i).cP)
        ((W i).cA h_vv) ((W j).cA h_vv)
        (Coord.ofMat ((W i).ιᴴ * rangeFrame (W i).padRange)) (Coord.ofMat ((W j).ιᴴ * rangeFrame (W j).padRange))
        ((W i).cA_reduces h_vv) ((W j).cA_reduces h_vv) (CellWord.compress_readsX hXr)
        (d.bentCable_reads_of_scaled false ((W i).cA h_vv) ((W j).cA h_vv) ((W i).cA_blocks h_vv)
          ((W j).cA_blocks h_vv) (W i).HW_iso (W j).HW_iso ((W i).rangeWire h_vv lxfer) ((W j).rangeWire h_vv lxfer)
          ((W i).cA_mem h_vv lxfer d) ((W j).cA_mem h_vv lxfer d)
          (lxfer.scaledMem_lift (compress_rangeMember_scaledMem (Fd := Fdc) hmemc (cell_slotCount_le O)
            (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv (W i).padRange (W j).padRange hX (W i).iso (W j).iso
            (W i).range (W j).range)) hy)
    · have : IsEmpty (W j).K := not_nonempty_iff.mp hKj
      funext q
      exact ((isEmpty_of_restrictFrame (W j).padRange (W j).range).false q.1.1.2).elim
  · have : IsEmpty (W i).K := not_nonempty_iff.mp hKi
    funext q
    exact ((isEmpty_of_restrictFrame (W i).padRange (W i).range).false q.1.1.1).elim

set_option maxHeartbeats 400000 in
include lxfer h_vv in
/-- **One letter passes the bent densities at the padding of the mirror shore of the cell** (Lemma 15.16, at
(2); the mirror statement): the same on the vacuum range `P_0 D_R` of the fine strand. -/
theorem cell_vacReadsR {ι : Type} (W : ι → CWR) {i j : ι} {f : (W i).A ⟶ (W j).A}
    (hf : baseHom (BimCat.bimMonoidalDagger.adjoint (W i).padRange.j ≫ CellWordR.padHom f ≫ (W j).padRange.j) ∈
      (fullc).actual)
    (x : FineProbeLabel pair.rightSupport pair.leftSupport true → ℂ) :
    Detectors.PaddingPresentations.bentMat (PadcR) (fun i => (W i).cP) i j *ᵥ
        tens (d.vacuumProj true *ᵥ x)
          (vecOf (vecMulVec (stateCol (paddedBent (PadcR).toPaddingData f))
            (star (stateCol (paddedBent (PadcR).toPaddingData f))))) =
      tens' (vecOf (vecMulVec (stateCol (paddedBent (PadcR).toPaddingData f))
          (star (stateCol (paddedBent (PadcR).toPaddingData f)))))
        (d.vacuumProj true *ᵥ x) := by
  obtain ⟨X, hX, hXr⟩ := CellWordR.exists_padMember (W i) (W j) hf
  have hy : d.vacuumProj true *ᵥ (d.vacuumProj true *ᵥ x) = d.vacuumProj true *ᵥ x := by
    rw [Matrix.mulVec_mulVec, (d.vacuumProj_idem true).eq]
  by_cases hKi : Nonempty (W i).K
  · by_cases hKj : Nonempty (W j).K
    · exact Detectors.PaddingPresentations.bentMat_reads_of_frame (PadcR) (fun i => (W i).cP)
        ((W i).cA h_vv) ((W j).cA h_vv)
        (Coord.ofMat ((W i).ιᴴ * rangeFrame (W i).padRange)) (Coord.ofMat ((W j).ιᴴ * rangeFrame (W j).padRange))
        ((W i).cA_reduces h_vv) ((W j).cA_reduces h_vv) (CellWordR.compress_readsX hXr)
        (d.bentCable_reads_of_scaled true ((W i).cA h_vv) ((W j).cA h_vv) ((W i).cA_blocks h_vv)
          ((W j).cA_blocks h_vv) (W i).HW_iso (W j).HW_iso ((W i).rangeWire h_vv lxfer) ((W j).rangeWire h_vv lxfer)
          ((W i).cA_mem h_vv lxfer d) ((W j).cA_mem h_vv lxfer d)
          (lxfer.scaledMem_lift (compress_rangeMember_scaledMem (Fd := Fdc) hmemc (cell_slotCount_le O)
            (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv (W i).padRange (W j).padRange hX (W i).iso (W j).iso
            (W i).range (W j).range)) hy)
    · have : IsEmpty (W j).K := not_nonempty_iff.mp hKj
      funext q
      exact ((isEmpty_of_restrictFrame (W j).padRange (W j).range).false q.1.1.2).elim
  · have : IsEmpty (W i).K := not_nonempty_iff.mp hKi
    funext q
    exact ((isEmpty_of_restrictFrame (W i).padRange (W i).range).false q.1.1.1).elim

end SymPlGH.Evaluation.Odd.Record
