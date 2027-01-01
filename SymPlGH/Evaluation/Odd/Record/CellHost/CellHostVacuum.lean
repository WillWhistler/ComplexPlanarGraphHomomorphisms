module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJointCorner
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacPass
public import SymPlGH.Evaluation.Odd.Structure.RangeFrobeniusSplit
public import SymPlGH.Evaluation.Odd.Structure.ShoreTwistVacuum
public import SymPlGH.Evaluation.Odd.Detectors.JointSide

@[expose] public section

attribute [local simp] Function.swap

/-!
# The vacua of the two descended probes on the corners of a cell (Section 15)

Lemma 15.17 (the vacua `D_0`, `A_0` of the two probes) and Section 15
(the vacuum projections commute with t; on the corners the vacua are the cuts of the opened vacua, where the cut
mixed exchange passes them).

At the cell `c` of a support pair, over the chain datum `cellPairChain` of the cell with its corner data:

* `probeFineIncl_descend`: through the inclusion of `e Z` into the descended probe, the descent of a map of `D` is the
  cut of a map of `Z` intertwined with it (Section 15);
* `BimCat.eq_zero_of_comp_adj`: a map of bimodules whose Gram vanishes is zero;
* `cellIncA_vac`, `cellIncB_vac`: on the corners `e calA`, `e calD` the vacua of the two descended probes are the cuts
  of the opened vacua.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

section ProbeFineDescend

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs} {he : A.EvNorm}
  {G : X.SeedData} {Z : FrobeniusAlgebra d} {k : X.DF.obj ⟶ Z.obj} {e : 𝟙_ C ⟶ 𝟙_ C}
  {SD : CentralSplit X.DF} {SP : CentralSplit (X.toFrobeniusP' he)} {SZ : CentralSplit Z}

/-- **The corner of a descended map** (Section 15: `eP = Pe = e calA`): through the inclusion of `e Z` into the
descended probe, the descent of a map `g` of `D` is the cut of a map `h` of `Z` with `g k = k h`. -/
theorem probeFineIncl_descend (hk : k ≫ d.adjoint k = 𝟙 X.DF.obj) (hkr : d.adjoint k ≫ k = unitLeft G.p Z.obj)
    (hpe : G.p ≫ e = e) (rD : d.adjoint SD.j ≫ SD.j = unitLeft e X.DF.obj)
    (rP : d.adjoint SP.j ≫ SP.j = unitLeft e X.P) (rZ : d.adjoint SZ.j ≫ SZ.j = unitLeft e Z.obj)
    {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g) {h : Z.obj ⟶ Z.obj} (hgh : g ≫ k = k ≫ h) :
    probeFineIncl he G SD SP SZ (k := k) ≫ X.descend g = SZ.cut h ≫ probeFineIncl he G SD SP SZ (k := k) := by
  have hcut := probeFineIso_cut hk hkr hpe rD rP rZ hg hgh
  have hiso := probeFineIso_iso hk hkr hpe rD rP rZ
  have hco := probeFineIso_coiso hk hkr hpe rD rP rZ
  have hjP : SP.j ≫ X.descend g = SP.cut (X.descend g) ≫ SP.j := (CentralSplit.cut_comp_j rP (X.descend g)).symm
  have hΦ : d.adjoint (probeFineIso he G SD SP SZ (k := k)) ≫ SP.cut (X.descend g) =
      SZ.cut h ≫ d.adjoint (probeFineIso he G SD SP SZ (k := k)) := by
    calc d.adjoint (probeFineIso he G SD SP SZ (k := k)) ≫ SP.cut (X.descend g)
        = d.adjoint (probeFineIso he G SD SP SZ (k := k)) ≫ (SP.cut (X.descend g) ≫
            probeFineIso he G SD SP SZ (k := k)) ≫ d.adjoint (probeFineIso he G SD SP SZ (k := k)) := by
          rw [Category.assoc, hiso, Category.comp_id]
      _ = (d.adjoint (probeFineIso he G SD SP SZ (k := k)) ≫ probeFineIso he G SD SP SZ (k := k)) ≫
            SZ.cut h ≫ d.adjoint (probeFineIso he G SD SP SZ (k := k)) := by
          rw [hcut]; simp only [Category.assoc]
      _ = SZ.cut h ≫ d.adjoint (probeFineIso he G SD SP SZ (k := k)) := by rw [hco, Category.id_comp]
  unfold probeFineIncl
  exact (Category.assoc _ _ _).trans ((congrArg (d.adjoint (probeFineIso he G SD SP SZ (k := k)) ≫ ·) hjP).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ SP.j) hΦ).trans (Category.assoc _ _ _))))

end ProbeFineDescend

namespace BimCat

open scoped ComplexOrder

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **A map of bimodules whose Gram vanishes is zero.** -/
theorem eq_zero_of_comp_adj {X Y : BimCat F} (f : X ⟶ Y) (h : f ≫ adj f = 0) : f = 0 := by
  apply mat_injective
  have h' : Matrix.conjTranspose (mat f) * mat f = 0 := congrArg mat h
  rw [Matrix.conjTranspose_mul_self_eq_zero.mp h', mat_zero]

end BimCat

end SymPlGH.Evaluation.Odd.Chains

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
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))

variable {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV c : Matrix (Fin r) (Fin r) ℂ))

/-- **On the corner `e calA`, the vacuum of the left probe is the cut of the opened vacuum** of `D_L`. -/
theorem cellIncA_vac :
    cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz ≫
        M.leftSide.probeVac (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv
          (M.outerFamily.sort_slotAt true c.2) =
      (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz).cut
          (M.leftSide.vacOpen (M.leftVacuum d) O hV hp pDL) ≫
        cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz :=
  probeFineIncl_descend (cellSL M O hV hp pDL pAR pL1 pLv pAL c).H.kiso
    (cellSL M O hV hp pDL pAR pL1 pLv pAL c).H.krange
    (M.cellPos_shorePos_left O hV hp pDL pAR pL1 pLv c) (M.cellSplitDLeft_range O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
    (M.cellSplitLeft_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
    (M.leftSide.vacCut_hostComm (M.leftVacuum d) O hV hp _ pDL pAR pL1 pLv _)
    (CentralSplit.cut_comp_j (S := M.leftSide.vacSplit O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true c.2)) (cellSL M O hV hp pDL pAR pL1 pLv pAL c).H.krange
      (M.leftSide.vacA (M.leftVacuum d) O hV hp _ pDL pAR pL1 pLv _))

/-- **On the corner `e calD`, the vacuum of the mirror probe is the cut of the opened vacuum** of `D_R`. -/
theorem cellIncB_vac :
    cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz ≫
        M.rightSide.probeVac (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv
          (M.outerFamily.sort_slotAt false c.1) =
      (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv c hVe hpe hVz).cut
          (M.rightSide.vacOpen (M.rightVacuum d) O hV hp pDR) ≫
        cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz :=
  probeFineIncl_descend (cellSR M O hV hp pAR pAL pR1 pRv pDR c).H.kiso
    (cellSR M O hV hp pAR pAL pR1 pRv pDR c).H.krange
    (M.cellPos_shorePos_right O hV hp pDR pAL pR1 pRv c) (M.cellSplitDRight_range O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
    (M.cellSplitRight_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
    (M.rightSide.vacCut_hostComm (M.rightVacuum d) O hV hp _ pDR pAL pR1 pRv _)
    (CentralSplit.cut_comp_j (S := M.rightSide.vacSplit O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1
      pRv (M.outerFamily.sort_slotAt false c.1)) (cellSR M O hV hp pAR pAL pR1 pRv pDR c).H.krange
      (M.rightSide.vacA (M.rightVacuum d) O hV hp _ pDR pAL pR1 pRv _))

end SymPlGH.Evaluation.Odd.Record
