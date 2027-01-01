module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLambdaReads
public import SymPlGH.Evaluation.Odd.Record.FineCutScales
public import SymPlGH.Evaluation.Odd.Fine.ConjugateMirror
public import SymPlGH.Evaluation.Odd.Fine.LambdaLoop
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJScales
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reading of Λ at the cell is the loop projection of a fine cut on the carriers (Section 15)

Lemma 15.17 (the loop projection `x ↦ w₁ · κ(w₂ ⊗ x)` of the vacuum on the host),
Lemma 15.17 (equations between lifted maps hold at the matching cut), Lemma 15.16
(the corner values of the passages of the lifts).

* `FineCut.coord_cLoop`: the loop projection `cLoop` of a fine cut on the carriers, as a map of coordinates, is
  `s_R s_L` times `loopShape` of the column of ones, the vacuum projections, the twisted COPY product and the cable of
  the exchanges of the fine datum;
* `cellLambdaΦ_eq_cLoop`: **the reading of Λ at the matching cut is the loop projection of any fine cut of the fine
  datum with the conjugate mirror** (`d.conjMirror`), when the passages of the vacuum lifts through the probes are
  read as the exchanges of that datum compressed by the coordinate isometries of the lifts.
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record
open scoped Kronecker

without_info_trees
variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut


without_info_trees
open scoped Record.RNatCell.Notation.CX

without_info_trees
variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- The exchange of two fine strands as a map of coordinates. -/
abbrev coordExch (x y : Bool) : (CX x) ⊗ (CX y) ⟶ (CX y) ⊗ (CX x) :=
  Coord.ofMat (X := (CX x) ⊗ (CX y)) (Y := (CX y) ⊗ (CX x)) (d.exch x y)

/-- The vacuum of the host as a map of coordinates. -/
abbrev coordVacE : (CX true) ⊗ (CX false) ⟶ (CX true) ⊗ (CX false) :=
  Coord.ofMat (X := (CX true)) (Y := (CX true)) (d.vacuumProj true) ⊗ₘ
    Coord.ofMat (X := (CX false)) (Y := (CX false)) (d.vacuumProj false)

/-- The unit of the host as a map of coordinates. -/
abbrev coordHostUnit : 𝟙_ Coord ⟶ (CX true) ⊗ (CX false) :=
  (λ_ (𝟙_ Coord)).inv ≫ (Coord.ofMat (X := 𝟙_ Coord) (Y := (CX true)) (onesCol (FineProbeLabel S T true)) ⊗ₘ
    Coord.ofMat (X := 𝟙_ Coord) (Y := (CX false)) (onesCol (FineProbeLabel S T false)))

/-- The twisted COPY product of the host as a map of coordinates. -/
abbrev coordHostMul :
    ((CX true) ⊗ (CX false)) ⊗ ((CX true) ⊗ (CX false)) ⟶ (CX true) ⊗ (CX false) :=
  Fine.twist ((CX true)) ((CX false)) (coordExch (d := d) false true) ≫
    (Coord.ofMat (X := (CX true) ⊗ (CX true)) (Y := (CX true)) (coordinateCopy (C := FineProbeLabel S T true))ᴴ ⊗ₘ
      Coord.ofMat (X := (CX false) ⊗ (CX false)) (Y := (CX false))
        (coordinateCopy (C := FineProbeLabel S T false))ᴴ)

/-- The host cable of the exchanges as a map of coordinates. -/
abbrev coordHostCable :
    ((CX true) ⊗ (CX false)) ⊗ ((CX true) ⊗ (CX false)) ⟶
      ((CX true) ⊗ (CX false)) ⊗ ((CX true) ⊗ (CX false)) :=
  passTensorLeftCoord (passCableCoord (coordExch (d := d) true true) (coordExch (d := d) true false))
    (passCableCoord (coordExch (d := d) false true) (coordExch (d := d) false false))

/-- **The loop projection of a fine cut on the carriers, as a map of coordinates**: `s_R s_L` times the loop shape of
the column of ones, the vacuum projections, the twisted COPY product and the cable of the exchanges. -/
theorem coord_cLoop :
    Coord.ofMat (X := (CX true) ⊗ (CX false)) (Y := (CX true) ⊗ (CX false))
        (PassedCarrier.mat c.cLoop) =
      ((c.strands.KR.s : ℂ) * (c.strands.KL.s : ℂ)) • loopShape Coord.dagger (coordHostUnit (S := S) (T := T))
        (coordVacE (d := d)) (coordHostMul (d := d)) (coordHostCable (d := d)) := by
  rw [c.cLoop_eq]
  rfl

end FineCut

/-- The range projection of a coordinate isometry into `X ⊗ 1` followed by the right unitor, when its range projection
is the right-unitor conjugate of `Q`, is `Q`. -/
theorem coord_rangeProj_rightUnitor_one {Xc Y : Coord} {u : Y ⟶ Xc ⊗ 𝟙_ Coord} {Q : Xc ⟶ Xc}
    (h : Coord.dagger.adjoint u ≫ u = (ρ_ Xc).hom ≫ Q ≫ (ρ_ Xc).inv) :
    Coord.dagger.adjoint (u ≫ (ρ_ Xc).hom) ≫ (u ≫ (ρ_ Xc).hom) = Q := by
  rw [Coord.dagger.adjoint_comp, Coord.dagger.adjoint_rightUnitor, Category.assoc,
    ← Category.assoc (Coord.dagger.adjoint u), h]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

/-- A coordinate isometry into `X ⊗ 1` followed by the right unitor is an isometry. -/
theorem coord_iso_rightUnitor_one {Xc Y : Coord} {u : Y ⟶ Xc ⊗ 𝟙_ Coord} (h : u ≫ Coord.dagger.adjoint u = 𝟙 Y) :
    (u ≫ (ρ_ Xc).hom) ≫ Coord.dagger.adjoint (u ≫ (ρ_ Xc).hom) = 𝟙 Y := by
  rw [Coord.dagger.adjoint_comp, Coord.dagger.adjoint_rightUnitor]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact h

/-- A projection given by a matrix passes a passage given by a matrix when the matrices commute so. -/
theorem coord_whisker_pass {A B : Coord} {P : A ⟶ A} {Q : Matrix A.ι A.ι ℂ} (hP : P = Coord.ofMat Q)
    {N : Matrix (B.ι × A.ι) (A.ι × B.ι) ℂ} (h : N * (Q ⊗ₖ (1 : Matrix B.ι B.ι ℂ)) = ((1 : Matrix B.ι B.ι ℂ) ⊗ₖ Q) * N) :
    (P ▷ B) ≫ Coord.ofMat (X := A ⊗ B) (Y := B ⊗ A) N = Coord.ofMat (X := A ⊗ B) (Y := B ⊗ A) N ≫ (B ◁ P) := by
  subst hP
  exact Coord.hom_ext h

/-- **The reindexed reading of a passage through the first power of a letter** is the passage read through the right
unitor: `(u ⊗ 1) T′ (1 ⊗ u^*) = ((u ρ) ⊗ 1) T (1 ⊗ (u ρ)^*)` for `T′` the reindexing of `T` by `Y ≅ Y × 1`. -/
theorem coord_letter_reindex {A Y Z : Coord} (U : Y ⟶ A ⊗ 𝟙_ Coord) (T : Matrix (Z.ι × A.ι) (A.ι × Z.ι) ℂ) :
    (U ▷ Z) ≫ Coord.ofMat (X := (A ⊗ 𝟙_ Coord) ⊗ Z) (Y := Z ⊗ (A ⊗ 𝟙_ Coord))
        (Coord.permMatrix (Equiv.prodCongr (Equiv.refl Z.ι) (Equiv.prodPUnit A.ι).symm) * T *
          Coord.permMatrix (Equiv.prodCongr (Equiv.prodPUnit A.ι).symm (Equiv.refl Z.ι)).symm) ≫
        (Z ◁ Coord.dagger.adjoint U) =
      ((U ≫ (ρ_ A).hom) ▷ Z) ≫ Coord.ofMat (X := A ⊗ Z) (Y := Z ⊗ A) T ≫
        (Z ◁ Coord.dagger.adjoint (U ≫ (ρ_ A).hom)) := by
  have e : Coord.ofMat (X := (A ⊗ 𝟙_ Coord) ⊗ Z) (Y := Z ⊗ (A ⊗ 𝟙_ Coord))
      (Coord.permMatrix (Equiv.prodCongr (Equiv.refl Z.ι) (Equiv.prodPUnit A.ι).symm) * T *
        Coord.permMatrix (Equiv.prodCongr (Equiv.prodPUnit A.ι).symm (Equiv.refl Z.ι)).symm) =
      ((ρ_ A).hom ▷ Z) ≫ Coord.ofMat (X := A ⊗ Z) (Y := Z ⊗ A) T ≫ (Z ◁ (ρ_ A).inv) := by
    apply Coord.hom_ext
    rw [Coord.mat_comp, Coord.mat_comp, Coord.mat_whiskerRight, Coord.mat_whiskerLeft, Coord.mat_rightUnitor_hom,
      Coord.mat_rightUnitor_inv, Coord.mat_ofMat, Coord.mat_ofMat, Coord.one_kronecker_permMatrix,
      Coord.permMatrix_kronecker_one, Equiv.prodCongr_symm, Equiv.symm_symm, Equiv.refl_symm, Matrix.mul_assoc]
  rw [e, Coord.dagger.adjoint_comp, Coord.dagger.adjoint_rightUnitor, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]

/-- The loop shape is a function of its four ingredients. -/
theorem loopShape_congr {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (dg : MonoidalDagger C) {Xc : C} {η η' : 𝟙_ C ⟶ Xc} {e e' : Xc ⟶ Xc} {μ μ' : Xc ⊗ Xc ⟶ Xc}
    (cab : Xc ⊗ Xc ⟶ Xc ⊗ Xc) (h₁ : η = η') (h₂ : e = e') (h₃ : μ = μ') :
    loopShape dg η e μ cab = loopShape dg η' e' μ' cab := by
  subst h₁ h₂ h₃
  rfl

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
open scoped Notation.CXc

without_info_trees
open scoped Notation.RR_2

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

/-! ### The vacuum coordinates -/

/-- The range projection of the coordinate isometry of the vacuum lift of the left probe is the right-unitor
conjugate of the vacuum projection. -/
theorem cellVacU_false_proj' : adjC (UVF) ≫ (UVF) = (ρ_ (PJ false).Xo).hom ≫
    SymPlGH.Evaluation.Frames.Coord.ofMat (X := (PJ false).Xo) (Y := (PJ false).Xo) (d.vacuumProj false) ≫
      (ρ_ (PJ false).Xo).inv :=
  cellVacU_false_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw

/-- The range projection of the coordinate isometry of the vacuum lift of the mirror probe is the right-unitor
conjugate of the vacuum projection. -/
theorem cellVacU_true_proj' : adjC (UVT) ≫ (UVT) = (ρ_ (PJ true).Xo).hom ≫
    SymPlGH.Evaluation.Frames.Coord.ofMat (X := (PJ true).Xo) (Y := (PJ true).Xo) (d.vacuumProj true) ≫
      (ρ_ (PJ true).Xo).inv :=
  cellVacU_true_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw

/-- **The vacuum of the left probe in the padded coordinates is the vacuum projection.** -/
theorem cellVacE_coord_false :
    adjC (uF) ≫ (uF) = SymPlGH.Evaluation.Frames.Coord.ofMat (X := (PJ false).Xo) (Y := (PJ false).Xo)
      (d.vacuumProj false) :=
  Fine.coord_rangeProj_rightUnitor_one (Xc := (PJ false).Xo) (u := UVF)
    (cellVacU_false_proj' M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)

/-- **The vacuum of the mirror probe in the padded coordinates is the vacuum projection.** -/
theorem cellVacE_coord_true :
    adjC (uT) ≫ (uT) = SymPlGH.Evaluation.Frames.Coord.ofMat (X := (PJ true).Xo) (Y := (PJ true).Xo)
      (d.vacuumProj true) :=
  Fine.coord_rangeProj_rightUnitor_one (Xc := (PJ true).Xo) (u := UVT)
    (cellVacU_true_proj' M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)

/-- The coordinate isometry of the vacuum lift of the left probe, followed by the right unitor, is an isometry. -/
theorem cellVacUρ_iso_false : (uF) ≫ adjC (uF) = 𝟙 _ :=
  Fine.coord_iso_rightUnitor_one (Xc := (PJ false).Xo) (u := UVF)
    (cellVacU_false_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)

/-- The coordinate isometry of the vacuum lift of the mirror probe, followed by the right unitor, is an isometry. -/
theorem cellVacUρ_iso_true : (uT) ≫ adjC (uT) = 𝟙 _ :=
  Fine.coord_iso_rightUnitor_one (Xc := (PJ true).Xo) (u := UVT)
    (cellVacU_true_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)

/-- The vacuum of the mirror probe passes the exchange of the mirror probe through the left probe. -/
theorem cellVac_exch_pass_true :
    ((adjC (uT) ≫ (uT)) ▷ (PJ false).Xo) ≫ (τc true false) = (τc true false) ≫ ((PJ false).Xo ◁ (adjC (uT) ≫ (uT))) :=
  Fine.coord_whisker_pass (A := (PJ true).Xo) (B := (PJ false).Xo)
    (cellVacE_coord_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (d.conjMirror.exch_vacuumProj_passing true false)

/-- The vacuum of the left probe passes the self-exchange of the left probe. -/
theorem cellVac_exch_pass_false :
    ((adjC (uF) ≫ (uF)) ▷ (PJ false).Xo) ≫ (τc false false) =
      (τc false false) ≫ ((PJ false).Xo ◁ (adjC (uF) ≫ (uF))) :=
  Fine.coord_whisker_pass (A := (PJ false).Xo) (B := (PJ false).Xo)
    (cellVacE_coord_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (d.conjMirror.exch_vacuumProj_passing false false)

/-! ### The reading of Λ is the loop projection of a fine cut -/

/-- The unit of the host in the padded coordinates is the unit of the host of the fine datum. -/
theorem cellJEtaΦ_eq : EtaΦ = Fine.FineCut.coordHostUnit (S := pair.rightSupport) (T := pair.leftSupport) := by
  change (λ_ (𝟙_ SymPlGH.Evaluation.Frames.Coord)).inv ≫
      ((𝟙 _ ≫ SymPlGH.Evaluation.Frames.Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Y := CXc true)
          (onesCol (FineProbeLabel pair.rightSupport pair.leftSupport true)) ≫ adjC (𝟙 (CXc true))) ⊗ₘ
        (𝟙 _ ≫ SymPlGH.Evaluation.Frames.Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Y := CXc false)
          (onesCol (FineProbeLabel pair.rightSupport pair.leftSupport false)) ≫ adjC (𝟙 (CXc false)))) = _
  rw [SymPlGH.Evaluation.Frames.Coord.dagger.adjoint_id, SymPlGH.Evaluation.Frames.Coord.dagger.adjoint_id,
    Category.comp_id, Category.comp_id, Category.id_comp, Category.id_comp]

/-- The product of the host in the padded coordinates is the twisted COPY product of the fine datum with the conjugate
mirror. -/
theorem cellHostMulΦ_eq : MulΦ = Fine.FineCut.coordHostMul (d := d.conjMirror) := by
  change Fine.twist (CXc true) (CXc false)
        (SymPlGH.Evaluation.Frames.Coord.ofMat (X := (CXc false) ⊗ (CXc true)) (Y := (CXc true) ⊗ (CXc false))
          (d.conjMirror.exch false true)) ≫
      ((((𝟙 (CXc true)) ⊗ₘ (𝟙 (CXc true))) ≫
          SymPlGH.Evaluation.Frames.Coord.ofMat (X := (CXc true) ⊗ (CXc true)) (Y := CXc true)
            (coordinateCopy (C := FineProbeLabel pair.rightSupport pair.leftSupport true))ᴴ ≫ adjC (𝟙 (CXc true))) ⊗ₘ
        (((𝟙 (CXc false)) ⊗ₘ (𝟙 (CXc false))) ≫
          SymPlGH.Evaluation.Frames.Coord.ofMat (X := (CXc false) ⊗ (CXc false)) (Y := CXc false)
            (coordinateCopy (C := FineProbeLabel pair.rightSupport pair.leftSupport false))ᴴ ≫
            adjC (𝟙 (CXc false)))) = _
  rw [SymPlGH.Evaluation.Frames.Coord.dagger.adjoint_id, SymPlGH.Evaluation.Frames.Coord.dagger.adjoint_id,
    MonoidalCategory.id_tensorHom_id, MonoidalCategory.id_tensorHom_id, Category.comp_id, Category.comp_id,
    Category.id_comp, Category.id_comp]

/-- The vacuum of the host in the padded coordinates is the vacuum of the fine datum. -/
theorem cellJVacEΦ_eq : (adjC (uT) ≫ (uT)) ⊗ₘ (adjC (uF) ≫ (uF)) = Fine.FineCut.coordVacE (d := d.conjMirror) :=
  congrArg₂ (· ⊗ₘ ·)
    (cellVacE_coord_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellVacE_coord_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)

without_info_trees
variable (c : Fine.FineCut d.conjMirror)

/-- The reading of Λ with the exchanges of the fine datum is `k²` times the loop shape of the readings. -/
theorem cellLambdaΦ_eq_loopShape :
    cellLambdaΦ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        (RR true true (uT)) (RR true false (uT)) (RR false true (uF)) (RR false false (uF)) =
      (kk) • Fine.loopShape SymPlGH.Evaluation.Frames.Coord.dagger (EtaΦ) ((adjC (uT) ≫ (uT)) ⊗ₘ (adjC (uF) ≫ (uF)))
        (MulΦ) (Fine.FineCut.coordHostCable (d := d.conjMirror)) :=
  Fine.lambdaShape_eq_loopShape SymPlGH.Evaluation.Frames.Coord.dagger (Xt := (PJ true).Xo) (Xf := (PJ false).Xo)
    (uT) (uF)
    (cellVacUρ_iso_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellVacUρ_iso_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (τc true true) (τc true false) (τc false true) (τc false false)
    (cellVac_exch_pass_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellVac_exch_pass_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw) (kk) (EtaΦ) (MulΦ)

/-- `k²` times the loop shape of the readings is the loop projection of the fine cut. -/
theorem cellLoopShape_eq_cLoop :
    (kk) • Fine.loopShape SymPlGH.Evaluation.Frames.Coord.dagger (EtaΦ) ((adjC (uT) ≫ (uT)) ⊗ₘ (adjC (uF) ≫ (uF)))
        (MulΦ) (Fine.FineCut.coordHostCable (d := d.conjMirror)) =
      SymPlGH.Evaluation.Frames.Coord.ofMat (X := (QC).Xo) (Y := (QC).Xo) (PassedCarrier.mat c.cLoop) :=
  (congrArg (fun L => (kk) • L) (Fine.loopShape_congr SymPlGH.Evaluation.Frames.Coord.dagger
    (Fine.FineCut.coordHostCable (d := d.conjMirror))
    (cellJEtaΦ_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (cellJVacEΦ_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellHostMulΦ_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))).trans
  ((congrArg (fun a : ℂ => a • Fine.loopShape SymPlGH.Evaluation.Frames.Coord.dagger
      (Fine.FineCut.coordHostUnit (S := pair.rightSupport) (T := pair.leftSupport))
      (Fine.FineCut.coordVacE (d := d.conjMirror)) (Fine.FineCut.coordHostMul (d := d.conjMirror))
      (Fine.FineCut.coordHostCable (d := d.conjMirror)))
      ((sq (cellJk M d)).symm.trans (cellJk_sq M d.conjMirror c))).trans c.coord_cLoop.symm)

/-- **The reading of Λ at the matching cut is the loop projection of a fine cut of the fine datum with the conjugate
mirror** (Lemma 15.17), when the passages of the vacuum lifts through the probes are read as the
exchanges of that datum compressed by the coordinate isometries of the lifts (Section 15). -/
theorem cellLambdaΦ_eq_cLoop
    {Rtt : (VPt).Xo ⊗ (PJ true).Xo ⟶ (PJ true).Xo ⊗ (VPt).Xo}
    {Rtf : (VPt).Xo ⊗ (PJ false).Xo ⟶ (PJ false).Xo ⊗ (VPt).Xo}
    {Rft : (VPf).Xo ⊗ (PJ true).Xo ⟶ (PJ true).Xo ⊗ (VPf).Xo}
    {Rff : (VPf).Xo ⊗ (PJ false).Xo ⟶ (PJ false).Xo ⊗ (VPf).Xo}
    (htt : Rtt = RR true true (uT)) (htf : Rtf = RR true false (uT)) (hft : Rft = RR false true (uF))
    (hff : Rff = RR false false (uF)) :
    cellLambdaΦ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw Rtt Rtf Rft
        Rff =
      SymPlGH.Evaluation.Frames.Coord.ofMat (X := (QC).Xo) (Y := (QC).Xo) (PassedCarrier.mat c.cLoop) := by
  subst htt htf hft hff
  exact (cellLambdaΦ_eq_loopShape M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw).trans (cellLoopShape_eq_cLoop M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
      hl₀ r₀ hr₀ hw c)

end SymPlGH.Evaluation.Odd.Record
