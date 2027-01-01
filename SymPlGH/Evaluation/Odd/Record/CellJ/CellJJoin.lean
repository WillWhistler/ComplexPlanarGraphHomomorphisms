module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostReads
public import SymPlGH.Evaluation.Odd.Record.FineCutCarriers
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJScales
public import SymPlGH.Evaluation.Odd.Fine.ConjugateMirror
public import SymPlGH.Evaluation.Odd.Record.CodeAtomConj
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The readings of the comparison code at the cell as the coordinates of the fine carriers (Section 15)

See Section 15.

At the mirror shores the coordinates are conjugate; the total-zero pair of the
lifts is `P̄_DD`.

* `cellPadCopy_true`, `cellPadCopy_false`: the product of each probe read through its coordinates is the coordinate
  COPY;
* `cellHostMul_coord`, `cellHostMul_coord_conj`: **the reading of the host product is the coordinate image of the
  host product of the fine carriers**, at every fine cut of a datum with the mixed exchange of `d`, in particular of
  the conjugate-mirror datum `d.conjMirror`;
* `cellLiftRange_true`, `cellLiftRange_false`: the range projection of the reading of each total-zero lift is the
  coordinate `P_DD`;
* `cellT0_coord`, `cellT0_coord_conj`: **the reading of the total-zero projection of two host letters is the
  coordinate image of the total-zero projection of the fine carriers** (`P̄_DD = P_DD`, `totalZeroPair_map_star`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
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

open scoped Notation.PJ Notation.ΦHM Notation.UF Notation.UT Notation.Φτ Notation.Φi

/-- The coordinates of an adjoint are the conjugate transpose. -/
theorem coord_dagger_mat {X Y : SymPlGH.Evaluation.Frames.Coord} (f : X ⟶ Y) :
    SymPlGH.Evaluation.Frames.Coord.mat (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint f) =
      (SymPlGH.Evaluation.Frames.Coord.mat f)ᴴ := rfl

/-- The range projection of an isometry read through the right unitor of its second factor. -/
theorem coord_rangeProj_rightUnitor {W Y : SymPlGH.Evaluation.Frames.Coord} (u : W ⟶ Y ⊗ (Y ⊗ 𝟙_
    SymPlGH.Evaluation.Frames.Coord)) (Q : Y ⊗ Y ⟶ Y ⊗ Y)
    (h : SymPlGH.Evaluation.Frames.Coord.dagger.adjoint u ≫ u = (Y ◁ (ρ_ Y).hom) ≫ Q ≫ (Y ◁ (ρ_ Y).inv)) :
    SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (u ≫ (Y ◁ (ρ_ Y).hom)) ≫ (u ≫ (Y ◁ (ρ_ Y).hom)) = Q := by
  rw [SymPlGH.Evaluation.Odd.Detectors.LiftDagger.adjoint_comp',
      SymPlGH.Evaluation.Odd.Detectors.LiftDagger.adjoint_whiskerLeft',
      SymPlGH.Evaluation.Odd.Detectors.LiftDagger.adjoint_rightUnitor_hom, Category.assoc,
    ← Category.assoc (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint u), h]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

/-- The range projection of a tensor of two maps followed by the adjoint of a unitary. -/
theorem coord_rangeProj_tensor {V V' T T' Z : SymPlGH.Evaluation.Frames.Coord} (v : V ⟶ T) (w : V' ⟶ T') (τ : Z ⟶ T ⊗
    T') :
    SymPlGH.Evaluation.Frames.Coord.dagger.adjoint ((v ⊗ₘ w) ≫ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint τ) ≫ ((v
        ⊗ₘ w) ≫ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint τ) =
      τ ≫ ((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint v ≫ v) ⊗ₘ (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint w
          ≫ w)) ≫ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint τ := by
  rw [SymPlGH.Evaluation.Odd.Detectors.LiftDagger.adjoint_comp', Fine.adjoint_tensorHom',
      SymPlGH.Evaluation.Frames.Coord.dagger.adjoint_adjoint, Category.assoc,
    ← Category.assoc (_ ⊗ₘ _), MonoidalCategory.tensorHom_comp_tensorHom]

/-- The range projection of an isometry into the coordinates of the square of a probe, read through the right
unitor of the second factor. -/
theorem power_two_rangeProj {C' : Type*} [Category C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
    [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'}
    {κ : Detectors.PadCoordReading d'} {Mp Hp : C'} {act : ActualClass d'} {Dc : ChainData d' act}
    (s : Dc.ProbeSide) (Pr : Detectors.PaddingPresentations κ Mp Hp s.probe.obj) {W : SymPlGH.Evaluation.Frames.Coord}
    (u : W ⟶ (Detectors.PaddingPresentations.power s Pr 2).Xo) (Q : Pr.Xo ⊗ Pr.Xo ⟶ Pr.Xo ⊗ Pr.Xo)
    (h : SymPlGH.Evaluation.Frames.Coord.dagger.adjoint u ≫ u = (Pr.Xo ◁ (ρ_ Pr.Xo).hom) ≫ Q ≫ (Pr.Xo ◁ (ρ_
        Pr.Xo).inv)) :
    SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (u ≫ (Pr.Xo ◁ (ρ_ Pr.Xo).hom)) ≫ (u ≫ (Pr.Xo ◁ (ρ_ Pr.Xo).hom)) = Q
        :=
  coord_rangeProj_rightUnitor u Q h

/-- The range projection of the pair of isometries into the squares of two probes, followed by the adjoint of a
unitary. -/
theorem power_two_rangeProj_pair {C' : Type*} [Category C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
    [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'}
    {κ : Detectors.PadCoordReading d'} {Mp Hp : C'} {act : ActualClass d'} {Dc : ChainData d' act}
    (s s' : Dc.ProbeSide) (Pr : Detectors.PaddingPresentations κ Mp Hp s.probe.obj)
    (Pr' : Detectors.PaddingPresentations κ Mp Hp s'.probe.obj) {W W' Z : SymPlGH.Evaluation.Frames.Coord}
    (u : W ⟶ (Detectors.PaddingPresentations.power s Pr 2).Xo)
    (u' : W' ⟶ (Detectors.PaddingPresentations.power s' Pr' 2).Xo)
    (τ : Z ⟶ (Pr.Xo ⊗ Pr.Xo) ⊗ (Pr'.Xo ⊗ Pr'.Xo)) (Q : Pr.Xo ⊗ Pr.Xo ⟶ Pr.Xo ⊗ Pr.Xo)
    (Q' : Pr'.Xo ⊗ Pr'.Xo ⟶ Pr'.Xo ⊗ Pr'.Xo)
    (h : SymPlGH.Evaluation.Frames.Coord.dagger.adjoint u ≫ u = (Pr.Xo ◁ (ρ_ Pr.Xo).hom) ≫ Q ≫ (Pr.Xo ◁ (ρ_ Pr.Xo).inv))
    (h' : SymPlGH.Evaluation.Frames.Coord.dagger.adjoint u' ≫ u' = (Pr'.Xo ◁ (ρ_ Pr'.Xo).hom) ≫ Q' ≫ (Pr'.Xo ◁ (ρ_
        Pr'.Xo).inv)) :
    SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (((u ≫ (Pr.Xo ◁ (ρ_ Pr.Xo).hom)) ⊗ₘ (u' ≫ (Pr'.Xo ◁ (ρ_
        Pr'.Xo).hom))) ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint τ) ≫
      (((u ≫ (Pr.Xo ◁ (ρ_ Pr.Xo).hom)) ⊗ₘ (u' ≫ (Pr'.Xo ◁ (ρ_ Pr'.Xo).hom))) ≫
          SymPlGH.Evaluation.Frames.Coord.dagger.adjoint τ) =
      τ ≫ (Q ⊗ₘ Q') ≫ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint τ := by
  rw [coord_rangeProj_tensor, power_two_rangeProj s Pr u Q h, power_two_rangeProj s' Pr' u' Q' h']

/-- `P_DD` of the mirror probe in the padded coordinates of its square, through the right unitor. -/
theorem cellLiftΦ_true_eq : cellLiftΦ_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀ r₀ hr₀ hw =
    ((PJ true).Xo ◁ (ρ_ (PJ true).Xo).hom) ≫ SymPlGH.Evaluation.Frames.Coord.ofMat (X := (PJ true).Xo ⊗ (PJ true).Xo)
        (Y := (PJ true).Xo ⊗ (PJ true).Xo) (M.rightPDD d).P ≫
      ((PJ true).Xo ◁ (ρ_ (PJ true).Xo).inv) := rfl

/-- `P_DD` of the left probe in the padded coordinates of its square, through the right unitor. -/
theorem cellLiftΦ_false_eq : cellLiftΦ_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
    l₀ hl₀ r₀ hr₀ hw =
    ((PJ false).Xo ◁ (ρ_ (PJ false).Xo).hom) ≫ SymPlGH.Evaluation.Frames.Coord.ofMat (X := (PJ false).Xo ⊗ (PJ
        false).Xo) (Y := (PJ false).Xo ⊗ (PJ false).Xo) (M.leftPDD d).P ≫
      ((PJ false).Xo ◁ (ρ_ (PJ false).Xo).inv) := rfl

/-- The range projection of the coordinate isometry of the mirror lift, through the right unitor. -/
theorem cellLiftU_true_proj' :
    SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (UT) ≫ (UT) =
      ((PJ true).Xo ◁ (ρ_ (PJ true).Xo).hom) ≫ SymPlGH.Evaluation.Frames.Coord.ofMat (X := (PJ true).Xo ⊗ (PJ true).Xo)
          (Y := (PJ true).Xo ⊗ (PJ true).Xo) (M.rightPDD d).P ≫
        ((PJ true).Xo ◁ (ρ_ (PJ true).Xo).inv) :=
  (cellLiftU_true_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw).trans (cellLiftΦ_true_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw)

/-- The range projection of the coordinate isometry of the left lift, through the right unitor. -/
theorem cellLiftU_false_proj' :
    SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (UF) ≫ (UF) =
      ((PJ false).Xo ◁ (ρ_ (PJ false).Xo).hom) ≫ SymPlGH.Evaluation.Frames.Coord.ofMat (X := (PJ false).Xo ⊗ (PJ
          false).Xo) (Y := (PJ false).Xo ⊗ (PJ false).Xo) (M.leftPDD d).P ≫
        ((PJ false).Xo ◁ (ρ_ (PJ false).Xo).inv) :=
  (cellLiftU_false_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw).trans (cellLiftΦ_false_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw)

/-- **The total-zero projection of the pair of host letters, read at the cell, is the coordinate image of the
total-zero projection of the fine carriers** of every fine datum with the same mixed exchange and the same total-zero
pairs (Lemma 15.17; Mirror 954: the mirror pair is `P̄_DD`, which is `P_DD` by `totalZeroPair_map_star`). -/
theorem cellT0_coord {d₀ : FineCodeData M.X S.charts.right S.charts.left}
    (hx : d₀.exch false true = d.exch false true) (ht : d₀.totalZeroPair true = d.totalZeroPair true)
    (hf : d₀.totalZeroPair false = d.totalZeroPair false) (c : FineCut d₀) :
    SymPlGH.Evaluation.Frames.Coord.mat ((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ≫ (Φi) :
      ((PJ true).Xo ⊗ (PJ false).Xo) ⊗ ((PJ true).Xo ⊗ (PJ false).Xo) ⟶
        ((PJ true).Xo ⊗ (PJ false).Xo) ⊗ ((PJ true).Xo ⊗ (PJ false).Xo))) = PassedCarrier.mat c.cTotalZero := by
  have hR : (M.rightPDD d).P = d.totalZeroPair true := d.totalZeroPair_map_star true
  have hL : (M.leftPDD d).P = d.totalZeroPair false := rfl
  refine (congrArg SymPlGH.Evaluation.Frames.Coord.mat (power_two_rangeProj_pair _ _ (PJ true) (PJ false) (UT) (UF)
    (twist (PJ true).Xo (PJ false).Xo (Φτ)) _ _ (cellLiftU_true_proj' M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) (cellLiftU_false_proj' M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
        pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))).trans ?_
  simp only [Fine.twist, FineCut.cTotalZero, FineCut.cTwist, FineCut.cPair, FineCut.cExch, cellΦτ_mat,
      SymPlGH.Evaluation.Frames.Coord.mat_comp,
    SymPlGH.Evaluation.Frames.Coord.mat_tensorHom, SymPlGH.Evaluation.Frames.Coord.mat_associator_hom,
        SymPlGH.Evaluation.Frames.Coord.mat_associator_inv, SymPlGH.Evaluation.Frames.Coord.mat_ofMat,
        SymPlGH.Evaluation.Frames.Coord.mat_id, coord_dagger_mat,
    PassedCarrier.mat_comp, PassedCarrier.mat_tensorHom, PassedCarrier.mat_associator_hom,
    PassedCarrier.mat_associator_inv, PassedCarrier.mat_ofMat, PassedCarrier.mat_id, PassedCarrier.mat_adj, hx, ht,
    hf, hR, hL]
  rfl

/-- The total-zero projection at the conjugate-mirror fine cut (Lemma 15.16, Mirror 954). -/
theorem cellT0_coord_conj (c : FineCut d.conjMirror) :
    SymPlGH.Evaluation.Frames.Coord.mat ((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ≫ (Φi) :
      ((PJ true).Xo ⊗ (PJ false).Xo) ⊗ ((PJ true).Xo ⊗ (PJ false).Xo) ⟶
        ((PJ true).Xo ⊗ (PJ false).Xo) ⊗ ((PJ true).Xo ⊗ (PJ false).Xo))) = PassedCarrier.mat c.cTotalZero :=
  cellT0_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      d.conjMirror_exch_ft (d.conjMirror_totalZeroPair true) (d.conjMirror_totalZeroPair false) c

/-- The product of the probe `true` read through its coordinates at the matching cut is the coordinate COPY. -/
theorem cellPadCopy_true :
    ((cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true ⊗ₘ
        cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true) ≫
      SymPlGH.Evaluation.Frames.Coord.ofMat (X := cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
          conj keep roots l₀ hl₀ r₀ hr₀ hw true ⊗ cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
          conj keep roots l₀ hl₀ r₀ hr₀ hw true) (Y := cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
          positive conj keep roots l₀ hl₀ r₀ hr₀ hw true) (coordinateCopy (C := (cellPadXo M xfer O hV hp pDL pAR pL1
          pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true).ι))ᴴ ≫
      SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
          conj keep roots l₀ hl₀ r₀ hr₀ hw true)) =
    (SymPlGH.Evaluation.Frames.Coord.ofMat (X := cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
        keep roots l₀ hl₀ r₀ hr₀ hw true ⊗ cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots l₀ hl₀ r₀ hr₀ hw true) (Y := cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots l₀ hl₀ r₀ hr₀ hw true) (coordinateCopy (C := (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots l₀ hl₀ r₀ hr₀ hw true).ι))ᴴ :
      (cellPadJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true).Xo ⊗
          (cellPadJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true).Xo ⟶
          (cellPadJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true).Xo)
          := by
  apply SymPlGH.Evaluation.Frames.Coord.hom_ext
  show (1 : Matrix (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      true).ι (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      true).ι ℂ)ᴴ * (coordinateCopy (C := (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots l₀ hl₀ r₀ hr₀ hw true).ι))ᴴ *
      ((1 : Matrix (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
          true).ι (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
          true).ι ℂ) ⊗ₖ (1 : Matrix (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
          l₀ hl₀ r₀ hr₀ hw true).ι (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
          l₀ hl₀ r₀ hr₀ hw true).ι ℂ)) = (coordinateCopy (C := (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
          pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true).ι))ᴴ
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]

/-- The product of the probe `false` read through its coordinates at the matching cut is the coordinate COPY. -/
theorem cellPadCopy_false :
    ((cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false ⊗ₘ
        cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false) ≫
      SymPlGH.Evaluation.Frames.Coord.ofMat (X := cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
          conj keep roots l₀ hl₀ r₀ hr₀ hw false ⊗ cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
          conj keep roots l₀ hl₀ r₀ hr₀ hw false) (Y := cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
          positive conj keep roots l₀ hl₀ r₀ hr₀ hw false) (coordinateCopy (C := (cellPadXo M xfer O hV hp pDL pAR pL1
          pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false).ι))ᴴ ≫
      SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (cellPadX M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
          conj keep roots l₀ hl₀ r₀ hr₀ hw false)) =
    (SymPlGH.Evaluation.Frames.Coord.ofMat (X := cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
        keep roots l₀ hl₀ r₀ hr₀ hw false ⊗ cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots l₀ hl₀ r₀ hr₀ hw false) (Y := cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots l₀ hl₀ r₀ hr₀ hw false) (coordinateCopy (C := (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots l₀ hl₀ r₀ hr₀ hw false).ι))ᴴ :
      (cellPadJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false).Xo ⊗
          (cellPadJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false).Xo
          ⟶ (cellPadJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
          false).Xo) := by
  apply SymPlGH.Evaluation.Frames.Coord.hom_ext
  show (1 : Matrix (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      false).ι (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      false).ι ℂ)ᴴ * (coordinateCopy (C := (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots l₀ hl₀ r₀ hr₀ hw false).ι))ᴴ *
      ((1 : Matrix (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
          false).ι (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
          false).ι ℂ) ⊗ₖ (1 : Matrix (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
          l₀ hl₀ r₀ hr₀ hw false).ι (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
          l₀ hl₀ r₀ hr₀ hw false).ι ℂ)) = (coordinateCopy (C := (cellPadXo M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
          pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false).ι))ᴴ
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]


set_option maxHeartbeats 1200000 in
/-- **The reading of the host product is the coordinate image of the host product of the fine carriers.** -/
theorem cellHostMul_coord {d₀ : FineCodeData M.X S.charts.right S.charts.left}
    (hx : d₀.exch false true = d.exch false true) (c : FineCut d₀) :
    SymPlGH.Evaluation.Frames.Coord.mat ((ΦHM) : ((PJ true).Xo ⊗ (PJ false).Xo) ⊗ ((PJ true).Xo ⊗ (PJ false).Xo) ⟶
      (PJ true).Xo ⊗ (PJ false).Xo) = PassedCarrier.mat c.cHostMul := by
  rw [cellPadCopy_true, cellPadCopy_false]
  simp only [Fine.twist, FineCut.cHostMul, FineCut.cTwist, FineCut.cMul, FineCut.cExch,
      SymPlGH.Evaluation.Frames.Coord.mat_comp,
    SymPlGH.Evaluation.Frames.Coord.mat_tensorHom, SymPlGH.Evaluation.Frames.Coord.mat_associator_hom,
        SymPlGH.Evaluation.Frames.Coord.mat_associator_inv, SymPlGH.Evaluation.Frames.Coord.mat_ofMat,
    PassedCarrier.mat_comp, PassedCarrier.mat_tensorHom, PassedCarrier.mat_associator_hom,
    PassedCarrier.mat_associator_inv, PassedCarrier.mat_ofMat, hx]
  rfl

/-- **The reading of the host product is the coordinate image of the host product of the conjugate-mirror fine
carriers** (Lemma 15.16, Mirror 954). -/
theorem cellHostMul_coord_conj (c : FineCut d.conjMirror) :
    SymPlGH.Evaluation.Frames.Coord.mat ((ΦHM) : ((PJ true).Xo ⊗ (PJ false).Xo) ⊗ ((PJ true).Xo ⊗ (PJ false).Xo) ⟶
      (PJ true).Xo ⊗ (PJ false).Xo) = PassedCarrier.mat c.cHostMul :=
  cellHostMul_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    d.conjMirror_exch_ft c

end SymPlGH.Evaluation.Odd.Record
