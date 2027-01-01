module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLambdaLoop
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJAssembly
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The projection onto the crossed commutant at the cell is crossed-central (Lemma 15.17)

Lemma 15.17 (the loop projection, made of the separability tensor, the two
actions and the passage), Lemma 15.17 (its range `L` is the crossed commutant of the vacuum), Lemma 15.17 (equations
between lifted maps hold at the matching cut).

* `FineCut.cLoop_crossed_whisker`, `FineCut.cLoop_crossed_whisker_unscaled`: at a fine cut the range of the loop
  projection of the whole host is crossed-central (`CutVacuumCentre.whole_loopProjH_crossed`), opened on the carriers,
  with and without the scale of the vacuum; `FineCut.mat_cLoop_crossed`, `FineCut.coord_mat_cLoop_crossed`: the same
  as matrices of the carriers and of coordinates;
* `passConj_eq_cable`, `vacOfIsos_idem`: the passage of a vacuum of isometric letters conjugated back to the host is
  the cable between the vacuum projections, and the vacuum is idempotent; `cellJVacPassΦ_eq`, `cellJVacEΦ_idem` at the
  cell;
* `cellLambda_crossed`: **after `Λ` on the second letter, the vacuum of the host of the cell acting on the left by the
  product of the host equals the vacuum passed through the host and acting on the right**, read from the carriers of
  any fine cut of the conjugate-mirror datum (`FineCut.coord_crossed_of_mat`).
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

without_info_trees
variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

section Coords

without_info_trees
variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] (dg : MonoidalDagger C)

/-- The dagger of a tensor product is the tensor product of the daggers. -/
theorem adjoint_tensorHom_crossed {A B A' B' : C} (f : A ⟶ B) (g : A' ⟶ B') :
    dg.adjoint (f ⊗ₘ g) = dg.adjoint f ⊗ₘ dg.adjoint g := by
  rw [MonoidalCategory.tensorHom_def, dg.adjoint_comp, dg.adjoint_whiskerRight, dg.adjoint_whiskerLeft,
    MonoidalCategory.tensorHom_def']

/-- **The passage of a vacuum of isometric letters, conjugated back to the host, is the cable between the vacuum
projections**: with `e = u^* u`, the cable of the passages `(u_x ⊗ 1) τ (1 ⊗ u_x^*)` conjugated by `u = u_t ⊗ u_f` is
`(e ⊗ 1)` followed by the cable of the `τ` and by `(1 ⊗ e)`, when each vacuum passes its passage through the second
letter. -/
theorem passConj_eq_cable {Xt Xf Yt Yf : C} (ut : Yt ⟶ Xt) (uf : Yf ⟶ Xf)
    (hut : ut ≫ dg.adjoint ut = 𝟙 Yt) (huf : uf ≫ dg.adjoint uf = 𝟙 Yf)
    (τtt : Xt ⊗ Xt ⟶ Xt ⊗ Xt) (τtf : Xt ⊗ Xf ⟶ Xf ⊗ Xt) (τft : Xf ⊗ Xt ⟶ Xt ⊗ Xf) (τff : Xf ⊗ Xf ⟶ Xf ⊗ Xf)
    (htf : ((dg.adjoint ut ≫ ut) ▷ Xf) ≫ τtf = τtf ≫ (Xf ◁ (dg.adjoint ut ≫ ut)))
    (hff : ((dg.adjoint uf ≫ uf) ▷ Xf) ≫ τff = τff ≫ (Xf ◁ (dg.adjoint uf ≫ uf))) :
    (dg.adjoint (ut ⊗ₘ uf) ▷ (Xt ⊗ Xf)) ≫
        passTensorLeftCoord (passCableCoord ((ut ▷ Xt) ≫ τtt ≫ (Xt ◁ dg.adjoint ut))
            ((ut ▷ Xf) ≫ τtf ≫ (Xf ◁ dg.adjoint ut)))
          (passCableCoord ((uf ▷ Xt) ≫ τft ≫ (Xt ◁ dg.adjoint uf)) ((uf ▷ Xf) ≫ τff ≫ (Xf ◁ dg.adjoint uf))) ≫
        ((Xt ⊗ Xf) ◁ (ut ⊗ₘ uf)) =
      (((dg.adjoint ut ≫ ut) ⊗ₘ (dg.adjoint uf ≫ uf)) ▷ (Xt ⊗ Xf)) ≫
        passTensorLeftCoord (passCableCoord τtt τtf) (passCableCoord τft τff) ≫
        ((Xt ⊗ Xf) ◁ ((dg.adjoint ut ≫ ut) ⊗ₘ (dg.adjoint uf ≫ uf))) := by
  have aut : (dg.adjoint ut ≫ ut) ≫ dg.adjoint ut = dg.adjoint ut := by rw [Category.assoc, hut, Category.comp_id]
  have auf : (dg.adjoint uf ≫ uf) ≫ dg.adjoint uf = dg.adjoint uf := by rw [Category.assoc, huf, Category.comp_id]
  rw [passCableCoord_conj ut (dg.adjoint ut) τtt τtf htf aut, passCableCoord_conj uf (dg.adjoint uf) τft τff hff auf,
    passTensorLeftCoord_conj]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.comp_whiskerRight_assoc, adjoint_tensorHom_crossed,
    MonoidalCategory.tensorHom_comp_tensorHom]

/-- **The vacuum of isometric letters is idempotent.** -/
theorem vacOfIsos_idem {Xt Xf Yt Yf : C} (ut : Yt ⟶ Xt) (uf : Yf ⟶ Xf)
    (hut : ut ≫ dg.adjoint ut = 𝟙 Yt) (huf : uf ≫ dg.adjoint uf = 𝟙 Yf) :
    ((dg.adjoint ut ≫ ut) ⊗ₘ (dg.adjoint uf ≫ uf)) ≫ ((dg.adjoint ut ≫ ut) ⊗ₘ (dg.adjoint uf ≫ uf)) =
      (dg.adjoint ut ≫ ut) ⊗ₘ (dg.adjoint uf ≫ uf) := by
  rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, Category.assoc, reassoc_of% hut, reassoc_of% huf]

end Coords

namespace FineCut


without_info_trees
open scoped Record.RNatCell.Notation.CX

without_info_trees
variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- **The loop projection on the carriers is crossed-central** (Lemma 15.17), opened from the fine cut. -/
theorem cLoop_crossed_whisker :
    (c.cHost ◁ c.cLoop) ≫ c.cCutLeft = (c.cHost ◁ c.cLoop) ≫ c.cCutPass ≫ c.cCutRight :=
  Opens.eq c.r_pos ((c.opens_loop.whiskerLeft c.strands.hostObj).comp c.opens_cutLeft)
    ((c.opens_loop.whiskerLeft c.strands.hostObj).comp (c.opens_cutPass.comp c.opens_cutRight))
    c.vacuum.whole_loopProjH_crossed

/-- **The loop projection on the carriers is crossed-central, without the scale of the vacuum.** -/
theorem cLoop_crossed_whisker_unscaled :
    (c.cHost ◁ c.cLoop) ≫ (c.cVacE ⊗ₘ 𝟙 c.cHost) ≫ c.cHostMul =
      (c.cHost ◁ c.cLoop) ≫ c.cCutPass ≫ (𝟙 c.cHost ⊗ₘ c.cVacE) ≫ c.cHostMul := by
  have hk : (c.vacuum.k : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one c.vacuum.k_mul
  have h := c.cLoop_crossed_whisker
  unfold FineCut.cCutLeft FineCut.cCutRight at h
  simp only [Linear.comp_smul] at h
  exact smul_right_injective _ hk h

/-- **A crossed law of coordinate maps from its matrices**: with the passage `(e ⊗ 1) c (1 ⊗ e)` and `e` idempotent,
the crossed law after `Λ` follows from the identity of the matrices of `Λ`, `e`, the product and the cable. -/
theorem coord_crossed_of_mat {Q : Coord} (L E Mu Pp Cab : _) (L' E' Mu' : _)
    (hVp : Pp = (E ▷ Q) ≫ Cab ≫ (Q ◁ E)) (hEi : E ≫ E = E) (hL : L = L') (hE : E = E') (hMu : Mu = Mu')
    (key : Coord.mat (Mu' : Q ⊗ Q ⟶ Q) * ((Coord.mat (E' : Q ⟶ Q) ⊗ₖ (1 : Matrix Q.ι Q.ι ℂ)) *
        ((1 : Matrix Q.ι Q.ι ℂ) ⊗ₖ Coord.mat (L' : Q ⟶ Q))) =
      Coord.mat Mu' * (((1 : Matrix Q.ι Q.ι ℂ) ⊗ₖ Coord.mat E') * (Coord.mat (Cab : Q ⊗ Q ⟶ Q ⊗ Q) *
        ((Coord.mat E' ⊗ₖ (1 : Matrix Q.ι Q.ι ℂ)) * ((1 : Matrix Q.ι Q.ι ℂ) ⊗ₖ Coord.mat L'))))) :
    Coord.mat ((Q ◁ L) ≫ (E ▷ Q) ≫ Mu) = Coord.mat ((Q ◁ L) ≫ (Pp : Q ⊗ Q ⟶ Q ⊗ Q) ≫ (Q ◁ E) ≫ Mu) := by
  subst hVp hL hE hMu
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hEi]
  simp only [Coord.mat_comp, Coord.mat_whiskerLeft, Coord.mat_whiskerRight, Matrix.mul_assoc]
  exact key

/-- **The loop projection is crossed-central, as matrices of the carriers.** -/
theorem mat_cLoop_crossed :
    PassedCarrier.mat c.cHostMul * ((PassedCarrier.mat c.cVacE ⊗ₖ (1 : Matrix c.cHost.Y c.cHost.Y ℂ)) *
        ((1 : Matrix c.cHost.Y c.cHost.Y ℂ) ⊗ₖ PassedCarrier.mat c.cLoop)) =
      PassedCarrier.mat c.cHostMul * (((1 : Matrix c.cHost.Y c.cHost.Y ℂ) ⊗ₖ PassedCarrier.mat c.cVacE) *
        (PassedCarrier.mat c.cHostCable * ((PassedCarrier.mat c.cVacE ⊗ₖ (1 : Matrix c.cHost.Y c.cHost.Y ℂ)) *
          ((1 : Matrix c.cHost.Y c.cHost.Y ℂ) ⊗ₖ PassedCarrier.mat c.cLoop)))) := by
  have h := congrArg PassedCarrier.mat c.cLoop_crossed_whisker_unscaled
  simp only [FineCut.cCutPass, PassedCarrier.mat_comp, PassedCarrier.mat_tensorHom, PassedCarrier.mat_whiskerLeft,
    PassedCarrier.mat_id, Matrix.mul_assoc] at h
  exact h


/-- The matrix of the vacuum projection in coordinates is the matrix of the passed vacuum
    projection. -/
theorem mat_coordVacE : Coord.mat (coordVacE (d := d)) = PassedCarrier.mat c.cVacE := rfl

/-- The matrix of the host multiplication in coordinates is the matrix of the passed host
    multiplication. -/
theorem mat_coordHostMul : Coord.mat (coordHostMul (d := d)) = PassedCarrier.mat c.cHostMul := rfl

/-- The matrix of the host cable in coordinates is the matrix of the passed host cable. -/
theorem mat_coordHostCable : Coord.mat (coordHostCable (d := d)) = PassedCarrier.mat c.cHostCable := rfl

/-- **The loop projection is crossed-central, as matrices of coordinates.** -/
theorem coord_mat_cLoop_crossed :
    Coord.mat (coordHostMul (d := d)) * ((Coord.mat (coordVacE (d := d)) ⊗ₖ
        (1 : Matrix ((CX true) ⊗ (CX false)).ι ((CX true) ⊗ (CX false)).ι ℂ)) *
        ((1 : Matrix ((CX true) ⊗ (CX false)).ι ((CX true) ⊗ (CX false)).ι ℂ) ⊗ₖ
          Coord.mat (Coord.ofMat (X := (CX true) ⊗ (CX false)) (Y := (CX true) ⊗ (CX false))
            (PassedCarrier.mat c.cLoop)))) =
      Coord.mat (coordHostMul (d := d)) * (((1 : Matrix ((CX true) ⊗ (CX false)).ι ((CX true) ⊗ (CX false)).ι ℂ) ⊗ₖ
          Coord.mat (coordVacE (d := d))) * (Coord.mat (coordHostCable (d := d)) *
        ((Coord.mat (coordVacE (d := d)) ⊗ₖ (1 : Matrix ((CX true) ⊗ (CX false)).ι ((CX true) ⊗ (CX false)).ι ℂ)) *
          ((1 : Matrix ((CX true) ⊗ (CX false)).ι ((CX true) ⊗ (CX false)).ι ℂ) ⊗ₖ
            Coord.mat (Coord.ofMat (X := (CX true) ⊗ (CX false)) (Y := (CX true) ⊗ (CX false))
              (PassedCarrier.mat c.cLoop)))))) := by
  rw [c.mat_coordVacE, c.mat_coordHostMul, c.mat_coordHostCable]
  exact c.mat_cLoop_crossed

end FineCut

end SymPlGH.Evaluation.Odd.Fine

set_option backward.isDefEq.respectTransparency.types false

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
open scoped Notation.Pre

without_info_trees
open scoped Notation.LetM

without_info_trees
open scoped Notation.PJ

without_info_trees
open scoped Notation.LetH

without_info_trees
open scoped RNatCell.Notation.VL

without_info_trees
open scoped Notation.XoC

without_info_trees
open scoped Notation.PX

without_info_trees
open scoped Notation.adjC

without_info_trees
open scoped RNatCell.Notation.UVF

without_info_trees
open scoped RNatCell.Notation.UVT

without_info_trees
open scoped Notation.VPf

without_info_trees
open scoped Notation.VPt

without_info_trees
open scoped Notation.VFam

without_info_trees
open scoped Notation.QC

without_info_trees
open scoped Notation.UPr

without_info_trees
open scoped Notation.Ev

without_info_trees
open scoped RNatCell.Notation.Vp

without_info_trees
open scoped RNatCell.Notation.Lam

without_info_trees
open scoped RNatCell.Notation.kk

without_info_trees
open scoped Notation.EtaΦ

without_info_trees
open scoped Notation.MulΦ

without_info_trees
open scoped Notation.uT

without_info_trees
open scoped Notation.uF

without_info_trees
open scoped Notation.τc

without_info_trees
open scoped Notation.RR

without_info_trees
open scoped Notation.ΦL

without_info_trees
open scoped Notation.VpΦ

without_info_trees
open scoped Notation.EΦ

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

/-- **The reading of the passage of the vacuum through the host** is the host cable of the exchanges between the
vacuum projections. -/
theorem cellJVacPassΦ_eq :
    VpΦ = ((EΦ) ▷ (QC).Xo) ≫ Fine.FineCut.coordHostCable (d := d.conjMirror) ≫ ((QC).Xo ◁ (EΦ)) := by
  have r := Fine.passConj_eq_cable SymPlGH.Evaluation.Frames.Coord.dagger (uT) (uF)
    (cellVacUρ_iso_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellVacUρ_iso_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (τc true true) (τc true false) (τc false true) (τc false false)
    (cellVac_exch_pass_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellVac_exch_pass_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw)
  exact r

/-- **The vacuum of the host in the padded coordinates is idempotent.** -/
theorem cellJVacEΦ_idem : (EΦ) ≫ (EΦ) = EΦ := by
  have r := Fine.vacOfIsos_idem SymPlGH.Evaluation.Frames.Coord.dagger (uT) (uF)
    (cellVacUρ_iso_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellVacUρ_iso_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
  exact r

/-- **The projection `Λ` onto the crossed commutant of the host at the cell is crossed-central**
(Lemma 15.17): after `Λ`
on the second letter, the vacuum acting on the left by the product of the host equals the vacuum passed through the
host and acting on the right; read from the carriers of any fine cut of the conjugate-mirror datum. -/
theorem cellLambda_crossed (c : Fine.FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer) :
    ((Co) ◁ (Lam)) ≫ ((Ev) ▷ (Co)) ≫ (muC) = ((Co) ◁ (Lam)) ≫ (Vp) ≫ ((Co) ◁ (Ev)) ≫ (muC) := by
  have hΛ := cellJLambda_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer hVe hpe hVz hv
  have hE := cellJVacE_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
  have hM := cellHostMul_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw hVe hpe hVz
  have hP := cellJVacPass_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer hv.tt hv.tf hv.ft hv.ff
  have hL := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_whiskerLeft (QC) hΛ)
    (Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_whiskerRight (QC) hE) hM)
  have hR := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_whiskerLeft (QC) hΛ)
    (Detectors.PaddingPresentations.readsL₂_comp hP (Detectors.PaddingPresentations.readsL₂_comp
      (Detectors.PaddingPresentations.readsL₂_whiskerLeft (QC) hE) hM))
  refine readsL₂_eq_of_reading_eq hL hR ?_
  have hVp := cellJVacPassΦ_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw
  have hEi := cellJVacEΦ_idem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
  have hΦ := cellLambdaΦ_eq_cLoop M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw c rfl rfl rfl rfl
  have hEq := cellJVacEΦ_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
  have hMq := cellHostMulΦ_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
  have r := Fine.FineCut.coord_crossed_of_mat (Q := (QC).Xo) (ΦL) (EΦ) (MulΦ) (VpΦ)
    (Fine.FineCut.coordHostCable (d := d.conjMirror)) _ _ _ hVp hEi hΦ hEq hMq
    c.coord_mat_cLoop_crossed
  exact r

end SymPlGH.Evaluation.Odd.Record
