module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutOf
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJEndCutActual
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossActual
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLetterPasses
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJEndCutNatural
public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCutPass
public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCutPassMaps
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJT0Reads
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacPassCov
public import SymPlGH.Evaluation.Odd.Record.Cut.CutJDiagCut
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The end cut through the passage of the vacuum at the cell (Lemma 15.17)

Lemma 15.17 (`b (Z ⊗ 1) w = Σ_i p_i ⊗ p_i`; the last expression specifies the controlled
cup; `P_t(x) = t_1 · κ(t_2, x)`), Lemma 15.17 (the position conditions use the copied uniform control of Z on the
two sides of each letter with the actions of B).

At the cell, the end cut is written through the structure of the host and the passage of the vacuum, without block
units:

* `cellCutCup`: the controlled cup of the centre on the pair of host letters, `k² d_B (Λ E_v ⊗ E_v) μ^* η`;
* `cellEndCutPass`: **the end cut** `x ↦ t_1 κ(t_2, x)`, the cup before the letter, its second leg moved past the
  letter by the passage of the vacuum, then the two host products;
* `cellEndCutPass_readsOf`: **with the laws of an end cut for the end cut through the passage of a fine cut, `D` is
  read from it** (`CellEndCutReadsOf`); `cellEndCut_vacOf`: it then fixes the vacuum;
* `cellCutCup_actual`, `cellEndCutPass_actual`: they are actual (the scale `k² d_B` is a nonzero value of the field,
  `cellCutCup_scale_field`); `cJCutRangeOf_actual`: the cut range by an actual end-cut map is actual.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Fine.FineCut

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Fine

without_info_trees
variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d)

/-- **The controlled cup of the centre on the carriers** with a scale `s`: `s (Λ E_v ⊗ E_v) μ^* η`. -/
def cCutCup (s : ℂ) : c.cw .empty ⟶ c.cHost ⊗ c.cHost :=
  s • (c.cHostUnit ≫ PassedCarrier.adj c.cHostMul ≫ ((c.cVacE ≫ c.cLoop) ⊗ₘ c.cVacE))

/-- **The end cut through the passage of the vacuum on the carriers**: `x ↦ t_1 κ(t_2, x)`. -/
def cEndCutPass (s : ℂ) : c.cHost ⟶ c.cHost :=
  (λ_ c.cHost).inv ≫ (c.cCutCup s ▷ c.cHost) ≫ (α_ c.cHost c.cHost c.cHost).hom ≫ (c.cHost ◁ c.cCutPass) ≫
    (α_ c.cHost c.cHost c.cHost).inv ≫ (c.cHostMul ▷ c.cHost) ≫ c.cHostMul

/-- **The end cut through the passage of the vacuum at the fine cut** with a scale `s`. -/
abbrev endCutPassW (s : ℂ) : c.strands.hostObj ⟶ c.strands.hostObj := c.vacuum.endCutPass s

/-- **The end cut through the passage at the fine cut opens the carrier end cut through the passage.** -/
theorem opens_endCutPassW (s : ℂ) : c.Op (c.endCutPassW s) (c.cEndCutPass s) := by
  unfold endCutPassW CutVacuumCentre.endCutPass CutVacuumCentre.cutCup cEndCutPass cCutCup
  have ht := (c.opens_hostUnit.comp (c.opens_hostMul.adjoint.comp
    ((c.opens_vacE.comp c.opens_loop).tensor c.opens_vacE))).smul s
  have hh := (Opens.leftUnitor_inv _).comp ((ht.whiskerRight _).comp ((Opens.associator _ _ _).comp
    ((c.opens_cutPass.whiskerLeft _).comp ((Opens.associator_inv _ _ _).comp
      ((c.opens_hostMul.whiskerRight _).comp c.opens_hostMul)))))
  exact hh

end SymPlGH.Evaluation.Odd.Fine.FineCut

namespace SymPlGH.Evaluation.Odd.Record



open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker


without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.EDagC

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Real_cellJ

without_info_trees
open scoped Notation.Retr

without_info_trees
open scoped Notation.URet

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped Notation.PLift

without_info_trees
open scoped Notation.PFam

without_info_trees
open scoped Notation.Co

without_info_trees
open scoped Notation.CrossE

without_info_trees
open scoped Notation.muC

without_info_trees
open scoped Notation.etaC

without_info_trees
open scoped Notation.Incl_cellJ

without_info_trees
open scoped Notation.Law

without_info_trees
open scoped Notation.Symm

without_info_trees
open scoped Notation.Rg

without_info_trees
open scoped Notation.dBc

without_info_trees
open scoped Notation.JUnitC

without_info_trees
open scoped Notation.JMulC

without_info_trees
open scoped Notation.RawC

without_info_trees
open scoped Notation.DC

without_info_trees
open scoped Notation.hLr

without_info_trees
open scoped Notation.hLc

without_info_trees
open scoped Notation.PJ

without_info_trees
open scoped Notation.UF

without_info_trees
open scoped Notation.UT

without_info_trees
open scoped Notation.Φτ

without_info_trees
open scoped Notation.Φi

without_info_trees
open scoped Notation.QCn

without_info_trees
open scoped Notation.QC2

without_info_trees
open scoped Notation.LamC

without_info_trees
open scoped Notation.ΦRg

without_info_trees
open scoped Notation.LPt

without_info_trees
open scoped Notation.LPf

without_info_trees
open scoped Notation.LPn

without_info_trees
open scoped Notation.ΦHM

without_info_trees
open scoped Notation.Ev

without_info_trees
open scoped Notation.PXo

without_info_trees
open scoped Notation.UPr_2

without_info_trees
open scoped Notation.EActC

without_info_trees
open scoped Notation.VPass

without_info_trees
open scoped Notation.JCR

without_info_trees
open scoped Notation.QP

without_info_trees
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

/-- **The controlled cup of the centre carried to the pair of host letters** (Lemma 15.17:
`b (Z ⊗ 1) w = Σ_i p_i ⊗ p_i`),
on the host: `k² d_B (Λ E_v ⊗ E_v) μ^* η`, with `Λ ι = ι Z` on the vacuum. -/
def cellCutCup : 𝟙_ _ ⟶ (Co) ⊗ (Co) :=
  (cellJk M d ^ 2 * ((dBc : ℝ) : ℂ)) • ((etaC) ≫ (EDagC).adjoint (muC) ≫ (((Ev) ≫ (LamC)) ⊗ₘ (Ev)))

/-- **The end cut of the host letter through the passage of the vacuum** (Lemma 15.17):
`x ↦ Σ_i p_i κ(p_i, x)`, the controlled cup of the centre before the letter, its second leg moved past the letter by
the passage of the vacuum, then the two host products. -/
def cellEndCutPass : (Co) ⟶ (Co) :=
  (λ_ (Co)).inv ≫ ((cellCutCup M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer hVe hpe hVz) ▷ (Co)) ≫ (α_ (Co) (Co) (Co)).hom ≫ ((Co) ◁ (VPass)) ≫ (α_ (Co) (Co) (Co)).inv ≫
    ((muC) ▷ (Co)) ≫ (muC)

/-- The scale `k² d_B` of the controlled cup is the value of a nonzero element of the field. -/
theorem cellCutCup_scale_field : ∃ t : D.presentation.field.K, t ≠ 0 ∧
    D.presentation.field.complexEmbedding t = cellJk M d ^ 2 * ((dBc : ℝ) : ℂ) := by
  obtain ⟨tk, htk0, htk⟩ := cellJk_sq_field M d
  have hpos := Structure.RangeCentre.dB_pos (cellHostRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
    keep roots d l₀ hl₀ r₀ hr₀ hw (Law) (Symm))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (dBc : ℝ) = m := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by
    intro h0
    have h' : (dBc : ℝ) = 0 := by rw [hm, h0, Nat.cast_zero]
    exact absurd h' hpos.ne'
  have hmK : (m : D.presentation.field.K) ≠ 0 := by
    intro h0
    have e := congrArg D.presentation.field.complexEmbedding h0
    rw [map_natCast, map_zero] at e
    exact hm0 (by exact_mod_cast e)
  refine ⟨tk * (m : D.presentation.field.K), mul_ne_zero htk0 hmK, ?_⟩
  rw [map_mul, map_natCast, htk, hm, pow_two]
  push_cast
  rfl

set_option maxHeartbeats 1000000 in
/-- **The controlled cup of the centre is actual.** -/
theorem cellCutCup_actual : cellCutCup M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw h_vv lxfer hVe hpe hVz ∈ (EActC).actual := by
  have hm := cellJHostMul_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw hVe hpe hVz
  have hu := cellJHostUnit_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw
  have he : (Ev) ∈ (EActC).actual :=
    Detectors.Alpha.actual_tensorHom (EActC)
      (cellVacE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true)
      (cellVacE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw false)
  have hl := cellLambda_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer hVe hpe hVz
  have h0 : (etaC) ≫ (EDagC).adjoint (muC) ≫ (((Ev) ≫ (LamC)) ⊗ₘ (Ev)) ∈ (EActC).actual :=
    (EActC).comp_mem hu ((EActC).comp_mem ((EActC).adjoint_mem hm)
      (Detectors.Alpha.actual_tensorHom (EActC) ((EActC).comp_mem he hl) he))
  refine (cellCutCup_scale_field M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer).elim fun t ht => ?_
  have hsm : ∀ {X Y : ReadWords.Words (ReadWords.extRead (actc) (Shc).read)} {g : X ⟶ Y}, g ∈ (EActC).actual →
      (cellJk M d ^ 2 * ((dBc : ℝ) : ℂ)) • g ∈ (EActC).actual := fun hg => by
    rw [← ht.2]
    exact cellExtAct_fieldSmul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw t ht.1 hg
  exact hsm h0

/-- **The end cut through the passage of the vacuum is actual** (Lemma 15.17: one actual orthogonal projection). -/
theorem cellEndCutPass_actual : cellEndCutPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
    l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz ∈ (EActC).actual :=
  Structure.pass_pinch_actual (EActC)
    (cellCutCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer hVe hpe hVz)
    (cellJVacPass_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer)
    (cellJHostMul_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
      hpe hVz)

/-- **The cut range by an actual end-cut map is actual** (Lemma 15.17). -/
theorem cJCutRangeOf_actual (Dm : (Co) ⟶ (Co)) (hD : Dm ∈ (EActC).actual) : (JCR Dm) ∈ (EActC).actual := by
  have hi := cellJIncl_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    hVe hpe hVz
  have hR := cJRange_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer hVe hpe hVz
  unfold cJCutRangeOf cJCutRangeYOf
  exact (EActC).comp_mem ((EActC).adjoint_mem hi) ((EActC).comp_mem ((EActC).comp_mem hi ((EActC).comp_mem
    ((EActC).comp_mem (Detectors.Alpha.actual_tensorHom (EActC) hD hD) hR) ((EActC).adjoint_mem hi))) hi)

/-! ### The reading of the end cut through the passage -/

set_option maxHeartbeats 4000000 in
/-- The coordinates of the inverse left unitor of the host pair are those of the carrier. -/
theorem coord_leftUnitor_inv (c : FineCut d.conjMirror) :
    SymPlGH.Evaluation.Frames.Coord.mat (λ_ (PXo)).inv = PassedCarrier.mat (λ_ c.cHost).inv := rfl

set_option maxHeartbeats 4000000 in
/-- The coordinates of the associator of the host triple are those of the carrier. -/
theorem coord_associator_hom (c : FineCut d.conjMirror) :
    SymPlGH.Evaluation.Frames.Coord.mat (α_ (PXo) (PXo) (PXo)).hom = PassedCarrier.mat (α_ c.cHost c.cHost
      c.cHost).hom := rfl

set_option maxHeartbeats 4000000 in
/-- The coordinates of the inverse associator of the host triple are those of the carrier. -/
theorem coord_associator_inv (c : FineCut d.conjMirror) :
    SymPlGH.Evaluation.Frames.Coord.mat (α_ (PXo) (PXo) (PXo)).inv = PassedCarrier.mat (α_ c.cHost c.cHost
      c.cHost).inv := rfl

set_option maxHeartbeats 4000000 in
/-- The identity of the coordinates of the host is the identity of the carrier. -/
theorem coord_one (c : FineCut d.conjMirror) :
    (1 : Matrix (PXo).ι (PXo).ι ℂ) = (1 : Matrix c.cHost.Y c.cHost.Y ℂ) := rfl

set_option maxHeartbeats 4000000 in
/-- The coordinates of a controlled cup of read parts are those of the carrier cup of their carriers. -/
theorem coord_cupShape (c : FineCut d.conjMirror) {s : ℂ} {ΦU : 𝟙_ SymPlGH.Evaluation.Frames.Coord ⟶ PXo}
    {ΦM : (PXo) ⊗ (PXo) ⟶ PXo} {ΦE ΦL : (PXo) ⟶ PXo} {uc : c.cw .empty ⟶ c.cHost}
    {mc : c.cHost ⊗ c.cHost ⟶ c.cHost} {ec lc : c.cHost ⟶ c.cHost}
    (hU : SymPlGH.Evaluation.Frames.Coord.mat ΦU = PassedCarrier.mat uc) (hM : SymPlGH.Evaluation.Frames.Coord.mat ΦM
      = PassedCarrier.mat mc)
    (hE : SymPlGH.Evaluation.Frames.Coord.mat ΦE = PassedCarrier.mat ec) (hL : SymPlGH.Evaluation.Frames.Coord.mat ΦL
      = PassedCarrier.mat lc) :
    SymPlGH.Evaluation.Frames.Coord.mat (s • (ΦU ≫ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint ΦM ≫ ((ΦE ≫ ΦL) ⊗ₘ
      ΦE))) =
      PassedCarrier.mat (s • (uc ≫ PassedCarrier.adj mc ≫ ((ec ≫ lc) ⊗ₘ ec))) := by
  have hEL : SymPlGH.Evaluation.Frames.Coord.mat (ΦE ≫ ΦL) = PassedCarrier.mat (ec ≫ lc) :=
    ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hL hE)).trans (PassedCarrier.mat_comp _
      _).symm
  have hT : SymPlGH.Evaluation.Frames.Coord.mat ((ΦE ≫ ΦL) ⊗ₘ ΦE) = PassedCarrier.mat ((ec ≫ lc) ⊗ₘ ec) :=
    ((SymPlGH.Evaluation.Frames.Coord.mat_tensorHom _ _).trans (congrArg₂ (fun a b => a ⊗ₖ b) hEL hE)).trans
      (PassedCarrier.mat_tensorHom _ _).symm
  have hA : SymPlGH.Evaluation.Frames.Coord.mat (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint ΦM) =
    PassedCarrier.mat (PassedCarrier.adj mc) :=
    (congrArg Matrix.conjTranspose hM).trans (PassedCarrier.mat_adj mc).symm
  have h2 : SymPlGH.Evaluation.Frames.Coord.mat (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint ΦM ≫ ((ΦE ≫ ΦL) ⊗ₘ
    ΦE)) =
      PassedCarrier.mat (PassedCarrier.adj mc ≫ ((ec ≫ lc) ⊗ₘ ec)) :=
    ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hT hA)).trans (PassedCarrier.mat_comp _
      _).symm
  have h3 : SymPlGH.Evaluation.Frames.Coord.mat (ΦU ≫ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint ΦM ≫ ((ΦE ≫ ΦL)
    ⊗ₘ ΦE)) =
      PassedCarrier.mat (uc ≫ PassedCarrier.adj mc ≫ ((ec ≫ lc) ⊗ₘ ec)) :=
    ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul h2 hU)).trans (PassedCarrier.mat_comp _
      _).symm
  exact ((SymPlGH.Evaluation.Frames.Coord.mat_smul _ _).trans (congrArg (s • ·) h3)).trans (PassedCarrier.mat_smul _
    _).symm

set_option maxHeartbeats 4000000 in
/-- The coordinates of an end cut through a passage of read parts are those of the carrier end cut of their
carriers. -/
theorem coord_passShape (c : FineCut d.conjMirror) {Φt : 𝟙_ SymPlGH.Evaluation.Frames.Coord ⟶ (PXo) ⊗ (PXo)}
    {ΦP : (PXo) ⊗ (PXo) ⟶ (PXo) ⊗ (PXo)} {ΦM : (PXo) ⊗ (PXo) ⟶ PXo} {tc : c.cw .empty ⟶ c.cHost ⊗ c.cHost}
    {pc : c.cHost ⊗ c.cHost ⟶ c.cHost ⊗ c.cHost} {mc : c.cHost ⊗ c.cHost ⟶ c.cHost}
    (ht : SymPlGH.Evaluation.Frames.Coord.mat Φt = PassedCarrier.mat tc) (hP : SymPlGH.Evaluation.Frames.Coord.mat ΦP
      = PassedCarrier.mat pc)
    (hM : SymPlGH.Evaluation.Frames.Coord.mat ΦM = PassedCarrier.mat mc) :
    SymPlGH.Evaluation.Frames.Coord.mat ((λ_ (PXo)).inv ≫ (Φt ▷ (PXo)) ≫ (α_ (PXo) (PXo) (PXo)).hom ≫ ((PXo) ◁ ΦP) ≫
      (α_ (PXo) (PXo) (PXo)).inv ≫ (ΦM ▷ (PXo)) ≫ ΦM) =
      PassedCarrier.mat ((λ_ c.cHost).inv ≫ (tc ▷ c.cHost) ≫ (α_ c.cHost c.cHost c.cHost).hom ≫ (c.cHost ◁ pc) ≫
        (α_ c.cHost c.cHost c.cHost).inv ≫ (mc ▷ c.cHost) ≫ mc) := by
  have one := coord_one M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw c
  have w1 : SymPlGH.Evaluation.Frames.Coord.mat (Φt ▷ (PXo)) = PassedCarrier.mat (tc ▷ c.cHost) :=
    ((SymPlGH.Evaluation.Frames.Coord.mat_whiskerRight _ _).trans (congrArg₂ (fun a b => a ⊗ₖ b) ht one)).trans
      (PassedCarrier.mat_whiskerRight _ _).symm
  have w2 : SymPlGH.Evaluation.Frames.Coord.mat ((PXo) ◁ ΦP) = PassedCarrier.mat (c.cHost ◁ pc) :=
    ((SymPlGH.Evaluation.Frames.Coord.mat_whiskerLeft _ _).trans (congrArg₂ (fun a b => a ⊗ₖ b) one hP)).trans
      (PassedCarrier.mat_whiskerLeft _ _).symm
  have w3 : SymPlGH.Evaluation.Frames.Coord.mat (ΦM ▷ (PXo)) = PassedCarrier.mat (mc ▷ c.cHost) :=
    ((SymPlGH.Evaluation.Frames.Coord.mat_whiskerRight _ _).trans (congrArg₂ (fun a b => a ⊗ₖ b) hM one)).trans
      (PassedCarrier.mat_whiskerRight _ _).symm
  have l1 := coord_leftUnitor_inv M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw c
  have a1 := coord_associator_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw c
  have a2 := coord_associator_inv M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw c
  have k5 := ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hM w3)).trans
    (PassedCarrier.mat_comp _ _).symm
  have k4 := ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul k5 a2)).trans
    (PassedCarrier.mat_comp _ _).symm
  have k3 := ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul k4 w2)).trans
    (PassedCarrier.mat_comp _ _).symm
  have k2 := ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul k3 a1)).trans
    (PassedCarrier.mat_comp _ _).symm
  have k1 := ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul k2 w1)).trans
    (PassedCarrier.mat_comp _ _).symm
  exact ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul k1 l1)).trans
    (PassedCarrier.mat_comp _ _).symm

set_option maxHeartbeats 4000000 in
/-- **The end cut through the passage of the vacuum is read with the coordinates of the carrier end cut through the
passage** of any fine cut of the conjugate-mirror datum, from the readings of the passages of the vacuum lifts. -/
theorem cellEndCutPass_reads (c : FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer) :
    ∃ ΦD : (PXo) ⟶ (PXo), Detectors.PaddingPresentations.ReadsL₂ (QCn) (QCn)
      (cellEndCutPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
        lxfer hVe hpe hVz) ΦD ∧
      SymPlGH.Evaluation.Frames.Coord.mat ΦD =
        PassedCarrier.mat (c.cEndCutPass (cellJk M d ^ 2 * ((dBc : ℝ) : ℂ))) := by
  have hU := cellHostUnit_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have cU := cellHostUnit_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw c
  have hM := cellHostMul_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw hVe hpe hVz
  have cM := cellHostMul_coord_conj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw c
  have hE := cellJVacE_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
  have cE := cellJVacEΦ_coord_conj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw c
  have hL := hLr hv
  have cL := hLc c
  have hP := cellJVacPass_reads_cCutPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀ r₀ hr₀ hw h_vv lxfer c rfl rfl rfl rfl hv.tt hv.tf hv.ft hv.ff
  have ht := Detectors.PaddingPresentations.readsL₂_smul (cellJk M d ^ 2 * ((dBc : ℝ) : ℂ))
    (Detectors.PaddingPresentations.readsL₂_comp hU (Detectors.PaddingPresentations.readsL₂_comp
      (Detectors.PaddingPresentations.readsL₂_adjoint hM)
      (Detectors.PaddingPresentations.readsL₂_tensor (Detectors.PaddingPresentations.readsL₂_comp hE hL) hE)))
  have hD := Detectors.PaddingPresentations.readsL₂_comp
    (Fine.readsL₂_leftUnitor_inv (QCn) (PJ true).left_cancel (PJ true).right_cancel)
    (Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_whiskerRight (QCn) ht)
      (Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_assoc (QCn) (QCn) (QCn))
        (Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_whiskerLeft (QCn) hP)
          (Detectors.PaddingPresentations.readsL₂_comp
            (Detectors.PaddingPresentations.readsL₂_assoc_inv (QCn) (QCn) (QCn))
            (Detectors.PaddingPresentations.readsL₂_comp
              (Detectors.PaddingPresentations.readsL₂_whiskerRight (QCn) hM) hM)))))
  refine ⟨_, hD, ?_⟩
  unfold Fine.FineCut.cEndCutPass Fine.FineCut.cCutCup
  exact coord_passShape M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀ r₀ hr₀ hw c (coord_cupShape M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀ r₀ hr₀ hw c cU cM cE cL)
    (SymPlGH.Evaluation.Frames.Coord.mat_ofMat (X := (QCn).Xo ⊗ (QCn).Xo) (Y := (QCn).Xo ⊗ (QCn).Xo) _) cM

/-! ### Naturality of the end cut through the passage -/

set_option maxHeartbeats 1000000 in
/-- **The controlled cup of the centre is natural for the passages of a host letter**: the unit, the adjoint product,
the vacuum and `Λ` slide past by their squares. -/
theorem cellCutCup_objNatural (b : Bool) :
    Detectors.ObjNatural (Passage.ofUnit ((ExtC).letter b)) ((QP b).tensorLeft (QP b))
      (cellCutCup M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
        hVe hpe hVz) := by
  have hu := cellJHostUnit_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw b
  have hc := (cellJHostMul_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀ hr₀ hw hVe hpe hVz b).adjoint
  have he := cellJVacE_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw b
  have hl := cellLambda_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz b
  exact Detectors.ObjNatural.smul' _ (hu.comp (hc.comp (Detectors.ObjNatural.tensor (he.comp hl) he)))

set_option maxHeartbeats 1000000 in
/-- **The end cut through the passage of the vacuum is natural for the passages of a host letter** (Lemma 15.17):
slide past the cup, the passage of the vacuum by the braid relation, and the two host products. -/
theorem cellEndCutPass_objNatural (b : Bool) :
    Detectors.ObjNatural (QP b) (QP b)
      (cellEndCutPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
        lxfer hVe hpe hVz) := by
  have ht := cellCutCup_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz b
  have hP := cellJVacPass_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw h_vv lxfer b
  have hm := cellJHostMul_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw hVe hpe hVz b
  exact (Detectors.ObjNatural.leftUnitor_inv (QP b)).comp ((Detectors.ObjNatural.whiskerRight (QP b) ht).comp
    ((Detectors.ObjNatural.associator (QP b) (QP b) (QP b)).comp ((Detectors.ObjNatural.whiskerLeft (QP b) hP).comp
      ((Detectors.ObjNatural.associator_inv (QP b) (QP b) (QP b)).comp
        ((Detectors.ObjNatural.whiskerRight (QP b) hm).comp hm)))))

set_option maxHeartbeats 1000000 in
/-- **The end cuts through the passage on the word of two host letters are natural for its passages.** -/
theorem cellEndCutPassPair_objNatural (b : Bool) :
    Detectors.ObjNatural ((QP b).tensorLeft (QP b)) ((QP b).tensorLeft (QP b))
      (cellEndCutPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
        lxfer hVe hpe hVz ⊗ₘ cellEndCutPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
        l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz) :=
  Detectors.ObjNatural.tensor
    (cellEndCutPass_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw h_vv lxfer hVe hpe hVz b)
    (cellEndCutPass_objNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw h_vv lxfer hVe hpe hVz b)

/-! ### The end cut through the passage read from complete block units of a fine cut -/

set_option maxHeartbeats 1000000 in
/-- **The end cut through the passage of the vacuum is read from the end cut through the passage of a fine cut**
(Lemma 15.17): its reading has the coordinates of the carrier map opened by the end cut through the
passage of the fine cut, which carries the laws of an end cut. -/
theorem cellEndCutPass_readsOf (c : FineCut d.conjMirror)
    (hl : c.vacuum.EndCutLaws (c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ))))
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer) (hdB : (dBc : ℝ) = c.vacuum.V.dB) :
    CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw c
      (cellEndCutPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
        lxfer hVe hpe hVz) (c.endCutPassW ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ)))
      (c.cEndCutPass ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ))) := by
  obtain ⟨ΦD, hr, hc⟩ := cellEndCutPass_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
    l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c hv
  have hs : cellJk M d ^ 2 * ((dBc : ℝ) : ℂ) = (c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ) := by
    have hk : cellJk M d ^ 2 = (c.vacuum.k : ℂ) ^ 2 := cellJk_sq_vacuum M d.conjMirror c
    rw [hk, hdB]
  refine ⟨hl, c.opens_endCutPassW _, ΦD, hr, ?_⟩
  rw [hc, hs]

set_option maxHeartbeats 1000000 in
/-- **An end-cut map read from an end cut of a fine cut fixing the vacuum fixes the vacuum** (`hvac`, Lemma 15.17). -/
theorem cellEndCut_vacOf (c : FineCut d.conjMirror) {Dm : (Co) ⟶ (Co)} {Dw : c.strands.hostObj ⟶ c.strands.hostObj}
    {Dc : c.cHost ⟶ c.cHost}
    (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw c
      Dm Dw Dc) (hW : c.vacuum.V.e ≫ Dw = c.vacuum.V.e) : (Ev) ≫ Dm = (Ev) := by
  obtain ⟨ΦD, hr, hc⟩ := h.read
  have hE := cellJVacE_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
  have cE := cellJVacEΦ_coord_conj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw c
  have hfix : c.cVacE ≫ Dc = c.cVacE := by
    have h1 := c.opens_vacE.comp h.opens
    have h1' : c.Op c.vacuum.V.e (c.cVacE ≫ Dc) := (congrArg (fun f => c.Op f (c.cVacE ≫ Dc)) hW).mp h1
    exact Opens.unique c.r_pos h1' c.opens_vacE
  exact readsL₂_eq_of_reading_eq (Detectors.PaddingPresentations.readsL₂_comp hE hr) hE
    (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hc cE)).trans
      (((PassedCarrier.mat_comp _ _).symm.trans (congrArg PassedCarrier.mat hfix)).trans cE.symm))

end SymPlGH.Evaluation.Odd.Record
