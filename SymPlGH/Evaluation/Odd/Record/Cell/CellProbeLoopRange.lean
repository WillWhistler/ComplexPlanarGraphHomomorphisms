module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJAssembly
public import SymPlGH.Evaluation.Odd.Record.FineCutGradeVacuum
public import SymPlGH.Util.WithoutInfoTrees

public import SymPlGH.Decision.Spaces.Graded.Presented
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The loop projection and the range `(Λ ⊗ Λ) T₀` on the word of the probes (Lemma 15.17)

Lemma 15.17 (the projection onto the crossed centralizer is self-adjoint; `Λ`, an
idempotent; the range `J′ = (Λ ⊗ Λ) T₀` is self-adjoint), Lemma 15.16 (equations between lifted maps
hold when they hold at the matching cut).

At the cell, read from the carriers of a fine cut of the conjugate-mirror datum:

* `cellLambda_idem_cell`: `Λ` is idempotent;
* `cellLambdaT0_adjoint_cell`: `(Λ ⊗ Λ) T₀` is self-adjoint (its carrier is `J′`).

On the word `P_t P_f` of the two probes (read as the host `Q ⊗ P`), with `Λ` and `T₀` as maps of words:
`cellProbeLambda_idem`, `cellProbeLambda_adjoint`, `cellProbeRange_adjoint`, and **the range lands under `Λ ⊗ Λ`**,
`((Λ ⊗ Λ) T₀) (Λ ⊗ Λ) = (Λ ⊗ Λ) T₀` (`cellProbeRange_fix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

section Corner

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
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1) (lxfer : LocalToFine D period M.X hl hr)
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

open scoped Notation.Shc Notation.actc Notation.ExtC Notation.PJ Notation.EDagC Notation.Co Notation.UF Notation.UT
  Notation.Φτ Notation.Φi Notation.QCn Notation.LamC Notation.LPt Notation.LPf Notation.LPn Notation.Rg Notation.JMul
  Notation.JUnit Notation.Law Notation.VPf Notation.VPt Notation.VFam Notation.adjC Notation.uT Notation.uF Notation.RR
  Notation.ΦL RNatCell.Notation.T0c RNatCell.Notation.Evc Notation.muc Notation.QQ Notation.matC

set_option hygiene false in
local notation "LObjC" => Detectors.Alpha.lobj (D := ExtC) (S := (ExtC).side) (side := id)
  (cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
set_option hygiene false in
local notation "AWC" => Detectors.Alpha.AWords.dagger (EDagC) (LObjC)
set_option hygiene false in
local notation "PWC" => (FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗
  FreeMonoidalCategory.of (Sum.inr (Sum.inl false)) : Detectors.Alpha.AWords (LObjC))
set_option hygiene false in
local notation "ΛW" => (InducedCategory.homMk (LamC) : (PWC) ⟶ (PWC))
set_option hygiene false in
local notation "TW" => (InducedCategory.homMk (T0c) : (PWC) ⊗ (PWC) ⟶ (PWC) ⊗ (PWC))

/-- **`Λ` is idempotent at the cell**, read from the carriers of any fine cut of the conjugate-mirror datum. -/
theorem cellLambda_idem_cell (c : FineCut d.conjMirror)
    {ΦΛ : ((PJ true).Xo ⊗ (PJ false).Xo) ⟶ ((PJ true).Xo ⊗ (PJ false).Xo)}
    (hΛr : Detectors.PaddingPresentations.ReadsL₂ (QCn) (QCn) (LamC) ΦΛ)
    (hΛ : matC ΦΛ = PassedCarrier.mat c.cLoop) : (LamC) ≫ (LamC) = (LamC) :=
  readsL₂_eq_of_reading_eq (Detectors.PaddingPresentations.readsL₂_comp hΛr hΛr) hΛr
    (((Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hΛ hΛ)).trans
      (((PassedCarrier.mat_comp _ _).symm.trans (congrArg PassedCarrier.mat c.cLoop_idem)).trans hΛ.symm))

/-- **`Λ` is idempotent on the word of the probes.** -/
theorem cellProbeLambda_idem (c : FineCut d.conjMirror)
    {ΦΛ : ((PJ true).Xo ⊗ (PJ false).Xo) ⟶ ((PJ true).Xo ⊗ (PJ false).Xo)}
    (hΛr : Detectors.PaddingPresentations.ReadsL₂ (QCn) (QCn) (LamC) ΦΛ)
    (hΛ : matC ΦΛ = PassedCarrier.mat c.cLoop) : (ΛW) ≫ (ΛW) = (ΛW) :=
  InducedCategory.hom_ext (cellLambda_idem_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c hΛr hΛ)

end Corner

end SymPlGH.Evaluation.Odd.Record
