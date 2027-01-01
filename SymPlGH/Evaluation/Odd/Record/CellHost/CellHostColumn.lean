module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMul
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLambdaLoop
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCode
public import SymPlGH.Evaluation.Odd.Record.PadCoordUnique
public import SymPlGH.Evaluation.Odd.Fine.CentreColumnConj
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host of the cell read at the matching cut and carried to a fine cut (Section 15)

Lemma 15.17 (the graded-simple blocks `B_i` of the vacuum `B = C_0` all have one
dimension `d_B`), Lemma 15.17 (`m (1 ⊗ Z) m^* = d_B⁻¹ 1_B`), Lemma 15.17 (the twisted vacuum
`C_0 = A_0 ⊗_τ D_0` of the two vacua), Section 15 (an equation between such lifted maps holds when it holds at the
matching cut), Section 15 (the passages of the lifts; the corner values of their passages through the
probes).

At the cell of the last pair of slots, the twisted vacuum of the whole lift (`cellLastHostN`, the native twist) is read
at the matching cut by the presentations `VPt ⊗ VPf` of the letters of the two vacuum lifts:

* `FineCut.exch_vacuumProj_both`: the exchange of the left strand through the right one passes both vacua;
* `cellHostColumn_hom`: the centre column of the host of the cell is `d_B⁻¹` (`cellHostRange`, Lemma 15.17);
* `cellNative_hom`, `cellHostNMul_hom`, `cellHostNUnit_hom`, `cellHostNSelf_hom`: the native twist is the passage of
  the vacuum lift of the left probe through the mirror probe compressed to the letter of the other lift; the product,
  the unit and the self-passage of the host are the compressions of the twisted product, the unit and the cable of the
  passages of the vacuum lifts through the probes;
* `cellHostNMul_reads`, `cellHostNUnit_reads`: the readings of the product and of the unit;
* `cellHostMulΦ_conj`, `cellHostUnitΦ_conj`, `cellHostSelfΦ_conj`, `cellHostColumn_coord`: with the passages of the
  lifts read as the exchanges of a fine cut of the conjugate-mirror datum, the readings are the compressed carrier
  maps, and the reading of the column, carried to the host letters, is `(s_R s_L)²` times the carrier column `X₀`.
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SymPlGH.Evaluation.Odd.Fine.FineCut

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record
open scoped Kronecker

without_info_trees
variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

/-- **The exchange of the left strand through the right one passes both vacuum projections** (Lemma 13.3). -/
theorem exch_vacuumProj_both (d : FineCodeData X CR CL) :
    d.exch false true * (d.vacuumProj false ⊗ₖ d.vacuumProj true) =
      (d.vacuumProj true ⊗ₖ d.vacuumProj false) * d.exch false true := by
  have h1 := d.exch_vacuumProj_passing false true
  have h2 := d.exch_vacuumProj false true
  have e0 : (d.vacuumProj false ⊗ₖ d.vacuumProj true) =
      (d.vacuumProj false ⊗ₖ (1 : Matrix (FineProbeLabel S T true) (FineProbeLabel S T true) ℂ)) *
      ((1 : Matrix (FineProbeLabel S T false) (FineProbeLabel S T false) ℂ) ⊗ₖ d.vacuumProj true) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have e1 : ((1 : Matrix (FineProbeLabel S T true) (FineProbeLabel S T true) ℂ) ⊗ₖ d.vacuumProj false) *
      (d.vacuumProj true ⊗ₖ (1 : Matrix (FineProbeLabel S T false) (FineProbeLabel S T false) ℂ)) =
      (d.vacuumProj true ⊗ₖ d.vacuumProj false) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [e0, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, e1]

end SymPlGH.Evaluation.Odd.Fine.FineCut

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
open scoped Notation.Lifts_cellJ

without_info_trees
open scoped Notation.Fix_cellJ

without_info_trees
open scoped Notation.Vac

without_info_trees
open scoped Notation.IncC

without_info_trees
open scoped Notation.HostN

without_info_trees
open scoped Notation.HostR

without_info_trees
open scoped Notation.dBc

without_info_trees
open scoped Notation.Hh

without_info_trees
open scoped Notation.VQ

without_info_trees
open scoped Notation.PMul

without_info_trees
open scoped Notation.PUn

without_info_trees
open scoped Notation.Strand

without_info_trees
open scoped Notation.kV

without_info_trees
open scoped Notation.kV'

without_info_trees
open scoped Notation.VIn

without_info_trees
open scoped Notation.VCab

without_info_trees
open scoped Notation.NatC

without_info_trees
open scoped Notation.PMulC

without_info_trees
open scoped Notation.PUnC

without_info_trees
open scoped Notation.MulX

without_info_trees
open scoped Notation.UnX

without_info_trees
open scoped Notation.incT

without_info_trees
open scoped Notation.incF

without_info_trees
open scoped Notation.VIΦ

without_info_trees
open scoped Notation.VIr

without_info_trees
open scoped Notation.RR_2

without_info_trees
open scoped Notation.CXc

without_info_trees
open scoped Notation.uV

without_info_trees
open scoped Notation.EV

without_info_trees
open scoped Notation.isoT

without_info_trees
open scoped Notation.isoF

without_info_trees
open scoped Notation.MXV

without_info_trees
open scoped Notation.SXV

without_info_trees
open scoped Notation.ΦMV

without_info_trees
open scoped Notation.ΦUV

without_info_trees
open scoped Notation.ΦSV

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

/-! ### The host of the cell in the words -/

/-- **The centre column of the host of the cell is `d_B⁻¹`** (Lemma 15.17), in the category of the words. -/
theorem cellHostColumn_hom :
    Fine.centreColumn (EDagC) (HostN).mul.hom (HostN).unit.hom (HostN).self.map.hom =
      (((dBc : ℝ) : ℂ))⁻¹ • 𝟙 (Hh) :=
  congrArg InducedCategory.Hom.hom (HostR).centre_column

/-- **The native twist is the compressed passage of the vacuum lift of the left probe through the mirror probe**
(Section 15): the strand of the lift passes the inclusion of the letter of the other lift into its probe. -/
theorem cellNative_hom :
    ((Strand false).pass (FreeMonoidalCategory.of (Sum.inr (Sum.inr true)))).hom =
      (((Lifts) false).range ◁ (IncC) true) ≫
        ((Strand false).pass (FreeMonoidalCategory.of (Sum.inr (Sum.inl true)))).hom ≫
        ((EDagC).adjoint ((IncC) true) ▷ ((Lifts) false).range) := by
  have hn := congrArg InducedCategory.Hom.hom (((Vac) true).ιW_natural (Real) (Retr) (URet) (Fix) (Hut) (Law) false)
  have hi := cellLastι_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    true
  simp only [InducedCategory.comp_hom, Detectors.Alpha.AWords.whiskerLeft_hom,
    Detectors.Alpha.AWords.whiskerRight_hom] at hn
  exact Fine.passage_eq_of_natural (EDagC) _ hi _ _ hn

/-- **The product of the host of the cell** is `k` times the twisted product, through the native twist, of the
compressed products of the two probes. -/
theorem cellHostNMul_hom :
    (HostN).mul.hom = (kV) • (Fine.twist ((Lifts) true).range ((Lifts) false).range
      ((Strand false).pass (FreeMonoidalCategory.of (Sum.inr (Sum.inr true)))).hom ≫
      ((((IncC) true ⊗ₘ (IncC) true) ≫ (PMul true) ≫ (EDagC).adjoint ((IncC) true)) ⊗ₘ
        (((IncC) false ⊗ₘ (IncC) false) ≫ (PMul false) ≫ (EDagC).adjoint ((IncC) false)))) :=
  congrArg InducedCategory.Hom.hom (Detectors.Alpha.liftHost_mul_eq (D := ExtC) (S := (ExtC).side)
    (side := id) (Real) (Retr) (Lifts) (URet) (Fix) (Hut) (Law) (Vac) (Symm))

/-- **The unit of the host of the cell** is `k′` times the tensor of the compressed units of the two probes. -/
theorem cellHostNUnit_hom :
    (HostN).unit.hom = (kV') • ((λ_ (𝟙_ _)).inv ≫
      (((PUn true) ≫ (EDagC).adjoint ((IncC) true)) ⊗ₘ ((PUn false) ≫ (EDagC).adjoint ((IncC) false)))) :=
  congrArg InducedCategory.Hom.hom (Detectors.Alpha.liftHost_unit_eq (D := ExtC) (S := (ExtC).side)
    (side := id) (Real) (Retr) (Lifts) (URet) (Fix) (Hut) (Law) (Vac) (Symm))

/-- The letters of the two vacuum lifts in the host form an isometry. -/
theorem cellJVacIncl_iso : (VIn) ≫ (EDagC).adjoint (VIn) = 𝟙 _ :=
  ((congrArg ((VIn) ≫ ·) (Fine.adjoint_tensorHom_conj (EDagC) ((IncC) true) ((IncC) false))).trans
    (tensorHom_comp_tensorHom _ _ _ _)).trans ((congrArg₂ (· ⊗ₘ ·)
      (cellLastι_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true)
      (cellLastι_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        false)).trans (MonoidalCategory.id_tensorHom_id _ _))

/-- **The self-passage of the host of the cell is the compressed passage of the vacuum through the host**: the
strands of the two lifts pass the inclusions of the letters of the lifts into their probes (Section 15). -/
theorem cellHostNSelf_hom :
    (HostN).self.map.hom = ((Hh) ◁ (VIn)) ≫ (VCab).map ≫ ((EDagC).adjoint (VIn) ▷ (Hh)) := by
  have hnat := SymPlGH.Decision.Spaces.Pair.DetectorPassage.cable_natural (X := Strand true) (Y := Strand false)
    (SymPlGH.Decision.Spaces.Pair.DetectorPassage.natural_tensorHom
      (((Vac) true).ιW_natural (Real) (Retr) (URet) (Fix) (Hut) (Law) true)
      (((Vac) false).ιW_natural (Real) (Retr) (URet) (Fix) (Hut) (Law) true))
    (SymPlGH.Decision.Spaces.Pair.DetectorPassage.natural_tensorHom
      (((Vac) true).ιW_natural (Real) (Retr) (URet) (Fix) (Hut) (Law) false)
      (((Vac) false).ιW_natural (Real) (Retr) (URet) (Fix) (Hut) (Law) false))
  have hn := congrArg InducedCategory.Hom.hom hnat
  simp only [InducedCategory.comp_hom, Detectors.Alpha.AWords.whiskerLeft_hom,
    Detectors.Alpha.AWords.whiskerRight_hom, Detectors.Alpha.AWords.tensorHom_hom] at hn
  exact Fine.passage_eq_of_natural (EDagC) _
    (cellJVacIncl_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) _ _ hn

/-! ### The readings of the host of the cell -/

/-- **The product of the host of the cell is read** as `k` times the twisted product, through the compressed
reading `Rft` of the passage of the vacuum lift of the left probe through the mirror probe, of the compressed COPY
products. -/
theorem cellHostNMul_reads {Rft : (VPf).Xo ⊗ (PJ true).Xo ⟶ (PJ true).Xo ⊗ (VPf).Xo}
    (hft : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VPf) (PJ true))
      (Detectors.PaddingPresentations.tensor (PJ true) (VPf)) ((VFam).letters false (.inr (.inl true))).map Rft) :
    Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VQ) (VQ)) (VQ) (HostN).mul.hom
      ((kV) • (Fine.twist (VPt).Xo (VPf).Xo (((VPf).Xo ◁ (uT)) ≫ Rft ≫ (adjC (uT) ▷ (VPf).Xo)) ≫
        ((((uT) ⊗ₘ (uT)) ≫ (MulX true) ≫ adjC (uT)) ⊗ₘ (((uF) ⊗ₘ (uF)) ≫ (MulX false) ≫ adjC (uF))))) := by
  have hN0 := Detectors.PaddingPresentations.readsL₂_comp
    (Detectors.PaddingPresentations.readsL₂_whiskerLeft (VPf) incT)
    (Detectors.PaddingPresentations.readsL₂_comp hft
      (Detectors.PaddingPresentations.readsL₂_whiskerRight (VPf) (Detectors.PaddingPresentations.readsL₂_adjoint incT)))
  have hN := (congrArg (fun φ => Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VPf)
      (VPt)) (Detectors.PaddingPresentations.tensor (VPt) (VPf)) φ
      (((VPf).Xo ◁ (uT)) ≫ Rft ≫ (adjC (uT) ▷ (VPf).Xo)))
    (cellNative_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)).mpr hN0
  have hT := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_tensor incT incT)
    (Detectors.PaddingPresentations.readsL₂_comp
      (cellPadJ_mul_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      (Detectors.PaddingPresentations.readsL₂_adjoint incT))
  have hF := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_tensor incF incF)
    (Detectors.PaddingPresentations.readsL₂_comp
      (cellPadJ_mul_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw)
      (Detectors.PaddingPresentations.readsL₂_adjoint incF))
  exact (congrArg (fun φ => Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VQ) (VQ))
      (VQ) φ ((kV) • (Fine.twist (VPt).Xo (VPf).Xo (((VPf).Xo ◁ (uT)) ≫ Rft ≫ (adjC (uT) ▷ (VPf).Xo)) ≫
        ((((uT) ⊗ₘ (uT)) ≫ (MulX true) ≫ adjC (uT)) ⊗ₘ (((uF) ⊗ₘ (uF)) ≫ (MulX false) ≫ adjC (uF))))))
    (cellHostNMul_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)).mpr (Detectors.PaddingPresentations.readsL₂_smul _ (readsL₂_twistedMul hN hT hF))

/-- **The unit of the host of the cell is read** as `k′` times the tensor of the compressed columns of ones. -/
theorem cellHostNUnit_reads :
    Detectors.PaddingPresentations.ReadsL₂ (UPr true) (VQ) (HostN).unit.hom
      ((kV') • ((λ_ (UPr true).Xo).inv ≫ (((UnX true) ≫ adjC (uT)) ⊗ₘ ((UnX false) ≫ adjC (uF))))) := by
  refine (congrArg (fun φ => Detectors.PaddingPresentations.ReadsL₂ (UPr true) (VQ) φ
      ((kV') • ((λ_ (UPr true).Xo).inv ≫ (((UnX true) ≫ adjC (uT)) ⊗ₘ ((UnX false) ≫ adjC (uF))))))
    (cellHostNUnit_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)).mpr ?_
  exact Detectors.PaddingPresentations.readsL₂_smul _ (readsL₂_twistedUnit (PJ true).left_cancel (PJ true).right_cancel
    (Detectors.PaddingPresentations.readsL₂_comp
      (cellPadJ_unit_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw)
      (Detectors.PaddingPresentations.readsL₂_adjoint incT))
    (Detectors.PaddingPresentations.readsL₂_comp
      (cellPadJ_unit_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw)
      (Detectors.PaddingPresentations.readsL₂_adjoint incF)))


/-! ### The column on the carriers of a fine cut -/

/-- The vacuum of the host in the padded coordinates is the vacuum of the fine datum with the conjugate mirror. -/
theorem cellVacEV_eq : (EV) = Fine.FineCut.coordVacE (d := d.conjMirror) :=
  ((congrArg (· ≫ (uV)) (Fine.adjoint_tensorHom_conj SymPlGH.Evaluation.Frames.Coord.dagger (uT) (uF))).trans
    (tensorHom_comp_tensorHom _ _ _ _)).trans
    (cellJVacEΦ_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)

/-- **The exchange of the left probe through the mirror probe passes the two vacua** (Lemma 13.3). -/
theorem cellExch_vac :
    ((adjC (uF) ≫ (uF)) ⊗ₘ (adjC (uT) ≫ (uT))) ≫ (τc false true) =
      (τc false true) ≫ ((adjC (uT) ≫ (uT)) ⊗ₘ (adjC (uF) ≫ (uF))) := by
  have eT := cellVacE_coord_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw
  have eF := cellVacE_coord_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw
  have hk : (SymPlGH.Evaluation.Frames.Coord.ofMat (X := CXc false) (Y := CXc false) (d.conjMirror.vacuumProj false) ⊗ₘ
        SymPlGH.Evaluation.Frames.Coord.ofMat (X := CXc true) (Y := CXc true) (d.conjMirror.vacuumProj true)) ≫
        (τc false true) =
      (τc false true) ≫
        (SymPlGH.Evaluation.Frames.Coord.ofMat (X := CXc true) (Y := CXc true) (d.conjMirror.vacuumProj true) ⊗ₘ
          SymPlGH.Evaluation.Frames.Coord.ofMat (X := CXc false) (Y := CXc false) (d.conjMirror.vacuumProj false)) :=
    SymPlGH.Evaluation.Frames.Coord.hom_ext (Fine.FineCut.exch_vacuumProj_both d.conjMirror)
  exact ((congrArg₂ (fun a b => (a ⊗ₘ b) ≫ (τc false true)) eF eT).trans hk).trans
    (congrArg₂ (fun a b => (τc false true) ≫ (a ⊗ₘ b)) eT eF).symm

/-- The COPY product of the mirror probe in the padded coordinates. -/
theorem cellMulX_eq_true : (MulX true) = SymPlGH.Evaluation.Frames.Coord.ofMat (X := (CXc true) ⊗ (CXc true))
    (Y := CXc true) (coordinateCopy (C := FineProbeLabel pair.rightSupport pair.leftSupport true))ᴴ := by
  change (((𝟙 (CXc true)) ⊗ₘ (𝟙 (CXc true))) ≫
      SymPlGH.Evaluation.Frames.Coord.ofMat (X := (CXc true) ⊗ (CXc true)) (Y := CXc true)
        (coordinateCopy (C := FineProbeLabel pair.rightSupport pair.leftSupport true))ᴴ ≫ adjC (𝟙 (CXc true))) = _
  rw [SymPlGH.Evaluation.Frames.Coord.dagger.adjoint_id, MonoidalCategory.id_tensorHom_id, Category.comp_id,
    Category.id_comp]

/-- The COPY product of the left probe in the padded coordinates. -/
theorem cellMulX_eq_false : (MulX false) = SymPlGH.Evaluation.Frames.Coord.ofMat (X := (CXc false) ⊗ (CXc false))
    (Y := CXc false) (coordinateCopy (C := FineProbeLabel pair.rightSupport pair.leftSupport false))ᴴ := by
  change (((𝟙 (CXc false)) ⊗ₘ (𝟙 (CXc false))) ≫
      SymPlGH.Evaluation.Frames.Coord.ofMat (X := (CXc false) ⊗ (CXc false)) (Y := CXc false)
        (coordinateCopy (C := FineProbeLabel pair.rightSupport pair.leftSupport false))ᴴ ≫ adjC (𝟙 (CXc false))) = _
  rw [SymPlGH.Evaluation.Frames.Coord.dagger.adjoint_id, MonoidalCategory.id_tensorHom_id, Category.comp_id,
    Category.id_comp]

/-- The tensor of the coordinate isometries of the two vacuum lifts is an isometry. -/
theorem cellVacUV_iso : (uV) ≫ adjC (uV) = 𝟙 _ :=
  ((congrArg ((uV) ≫ ·) (Fine.adjoint_tensorHom_conj SymPlGH.Evaluation.Frames.Coord.dagger (uT) (uF))).trans
    (tensorHom_comp_tensorHom _ _ _ _)).trans ((congrArg₂ (· ⊗ₘ ·) isoT isoF).trans
      (MonoidalCategory.id_tensorHom_id _ _))

/-- The vacuum of the host in the padded coordinates is idempotent. -/
theorem cellVacEV_idem : (EV) ≫ (EV) = (EV) :=
  (Category.assoc _ _ _).trans (congrArg (adjC (uV) ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (uV)) (cellVacUV_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
      hl₀ r₀ hr₀ hw)).trans (Category.id_comp _))))

/-- **The reading of the product of the host of the cell is the compressed twisted COPY product**, cut by the vacuum. -/
theorem cellHostMulΦ_conj : (ΦMV) = (kV) • (((uV) ⊗ₘ (uV)) ≫ (MXV) ≫ adjC (uV)) :=
  congrArg ((kV) • ·) ((congrArg (fun t => Fine.twist (VPt).Xo (VPf).Xo t ≫
      ((((uT) ⊗ₘ (uT)) ≫ (MulX true) ≫ adjC (uT)) ⊗ₘ (((uF) ⊗ₘ (uF)) ≫ (MulX false) ≫ adjC (uF))))
    (Fine.whisker_passage_conj (uT) (uF) (τc false true) (adjC (uT)) (adjC (uF)))).trans
    (Fine.conj_twistedProduct SymPlGH.Evaluation.Frames.Coord.dagger (uT) (uF) isoT isoF (τc false true)
      (cellExch_vac M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) _ _))

/-- The reading of the unit of the host of the cell is the compressed unit of the host. -/
theorem cellHostUnitΦ_conj : (ΦUV) = (kV') • ((EtaΦ) ≫ adjC (uV)) :=
  congrArg ((kV') • ·) (((congrArg ((λ_ (UPr true).Xo).inv ≫ ·)
    (tensorHom_comp_tensorHom (UnX true) (UnX false) (adjC (uT)) (adjC (uF))).symm).trans
    (Category.assoc _ _ _).symm).trans
    (congrArg ((EtaΦ) ≫ ·) (Fine.adjoint_tensorHom_conj SymPlGH.Evaluation.Frames.Coord.dagger (uT) (uF)).symm))

/-- **The reading of the self-passage of the host of the cell is the compressed cable of the exchanges**, cut by the
vacuum. -/
theorem cellHostSelfΦ_conj : (ΦSV) = ((uV) ⊗ₘ (uV)) ≫ (SXV) ≫ (adjC (uV) ⊗ₘ adjC (uV)) := by
  have hc := Fine.cable_conj SymPlGH.Evaluation.Frames.Coord.dagger (uT) (uF) isoT isoF (τc true true) (τc true false)
    (τc false true) (τc false false)
    (cellVac_exch_pass_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellVac_exch_pass_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw)
  have ha := (Fine.adjoint_tensorHom_conj SymPlGH.Evaluation.Frames.Coord.dagger (uT) (uF)).symm
  exact ((congrArg (fun t => ((VQ).Xo ◁ (VIΦ)) ≫ t ≫ (adjC (VIΦ) ▷ (VQ).Xo)) (hc.trans (congrArg (fun z =>
      ((uV) ▷ ((PJ true).Xo ⊗ (PJ false).Xo)) ≫ Fine.FineCut.coordHostCable (d := d.conjMirror) ≫
        (((PJ true).Xo ⊗ (PJ false).Xo) ◁ z)) ha))).trans
    (Fine.whisker_passage_conj (uV) (uV) _ _ _)).trans (Fine.conj_cut SymPlGH.Evaluation.Frames.Coord.dagger (uV)
    (cellVacUV_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) _)

/-- The product of the scales of the host of the cell and of its unit is one. -/
theorem cellJk_mul_k' : (kV) * (kV') = 1 := by
  have h1 := Detectors.Alpha.rangeClosure_k_mul_k'
    (inv_pos.mpr (Nat.cast_pos.mpr (cellVacScale_pos M d true)) : (0 : ℝ) < (((cellVacScale M d true : ℕ) : ℝ))⁻¹)
  have h2 := Detectors.Alpha.rangeClosure_k_mul_k'
    (inv_pos.mpr (Nat.cast_pos.mpr (cellVacScale_pos M d false)) : (0 : ℝ) < (((cellVacScale M d false : ℕ) : ℝ))⁻¹)
  change (RangeClosure.k (((cellVacScale M d true : ℕ) : ℝ))⁻¹ *
      RangeClosure.k (((cellVacScale M d false : ℕ) : ℝ))⁻¹) *
    (kV') = 1
  linear_combination (RangeClosure.k (((cellVacScale M d false : ℕ) : ℝ))⁻¹ *
    RangeClosure.k' (((cellVacScale M d false : ℕ) : ℝ))⁻¹) * h1 + h2

/-- The scale of the host of the cell is real. -/
theorem cellJk_conj : (starRingEnd ℂ) (kV) = (kV) := by
  change (starRingEnd ℂ) (RangeClosure.k (((cellVacScale M d true : ℕ) : ℝ))⁻¹ *
      RangeClosure.k (((cellVacScale M d false : ℕ) : ℝ))⁻¹) =
    RangeClosure.k (((cellVacScale M d true : ℕ) : ℝ))⁻¹ * RangeClosure.k (((cellVacScale M d false : ℕ) : ℝ))⁻¹
  rw [map_mul, RangeClosure.k, RangeClosure.k, Complex.conj_ofReal, Complex.conj_ofReal]

set_option maxHeartbeats 600000 in
/-- **The reading of the centre column of the host of the cell, carried to the host letters, is `(s_R s_L)²` times the
carrier column `X₀`** of a fine cut of the conjugate-mirror datum, when the passages of the vacuum lifts through the
probes are read as the compressed exchanges of that datum. -/
theorem cellHostColumn_coord (c : Fine.FineCut d.conjMirror) :
    adjC (uV) ≫ Fine.centreColumn SymPlGH.Evaluation.Frames.Coord.dagger (ΦMV) (ΦUV) (ΦSV) ≫ (uV) =
      ((c.strands.KR.s : ℂ) * (c.strands.KL.s : ℂ)) ^ 2 •
        SymPlGH.Evaluation.Frames.Coord.ofMat (X := (QC).Xo) (Y := (QC).Xo) (PassedCarrier.mat c.cX0) := by
  have hiso := cellVacUV_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
  have hE := cellVacEV_idem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
  have hEE : ((EV) ⊗ₘ (EV)) ≫ ((EV) ⊗ₘ (EV)) = (EV) ⊗ₘ (EV) :=
    (tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·) hE hE)
  have hM1 : ((EV) ⊗ₘ (EV)) ≫ (MXV) = (MXV) :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hEE)
  have hM2 : (MXV) ≫ (EV) = (MXV) :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hE)))
  have hS1 : ((EV) ⊗ₘ (EV)) ≫ (SXV) = (SXV) :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hEE)
  have hS2 : (SXV) ≫ ((EV) ⊗ₘ (EV)) = (SXV) :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hEE)))
  have hmul : Fine.twist (PJ true).Xo (PJ false).Xo (τc false true) ≫ ((MulX true) ⊗ₘ (MulX false)) =
      Fine.FineCut.coordHostMul (d := d.conjMirror) :=
    congrArg (Fine.twist (PJ true).Xo (PJ false).Xo (τc false true) ≫ ·)
      (congrArg₂ (· ⊗ₘ ·) (cellMulX_eq_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
        hl₀ r₀ hr₀ hw) (cellMulX_eq_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
          r₀ hr₀ hw))
  have hX : Fine.centreColumn SymPlGH.Evaluation.Frames.Coord.dagger (MXV) (EtaΦ) (SXV) =
      SymPlGH.Evaluation.Frames.Coord.ofMat (X := (QC).Xo) (Y := (QC).Xo) (PassedCarrier.mat c.cX0) :=
    ((congrArg₂ (fun (E : (QC).Xo ⟶ (QC).Xo) (m : (QC).Xo ⊗ (QC).Xo ⟶ (QC).Xo) =>
        Fine.centreColumn SymPlGH.Evaluation.Frames.Coord.dagger ((E ⊗ₘ E) ≫ m ≫ E) (EtaΦ)
          ((E ⊗ₘ E) ≫ Fine.FineCut.coordHostCable (d := d.conjMirror) ≫ (E ⊗ₘ E)))
      (cellVacEV_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      hmul).trans (congrArg (fun η => Fine.centreColumn SymPlGH.Evaluation.Frames.Coord.dagger
        ((Fine.FineCut.coordVacE (d := d.conjMirror) ⊗ₘ Fine.FineCut.coordVacE (d := d.conjMirror)) ≫
          Fine.FineCut.coordHostMul (d := d.conjMirror) ≫ Fine.FineCut.coordVacE (d := d.conjMirror)) η
        ((Fine.FineCut.coordVacE (d := d.conjMirror) ⊗ₘ Fine.FineCut.coordVacE (d := d.conjMirror)) ≫
          Fine.FineCut.coordHostCable (d := d.conjMirror) ≫
            (Fine.FineCut.coordVacE (d := d.conjMirror) ⊗ₘ Fine.FineCut.coordVacE (d := d.conjMirror))))
      (cellJEtaΦ_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw))).trans
      rfl
  have hk := cellJk_mul_k' M d
  have hcj := cellJk_conj M d
  have hsq : (kV) ^ 2 = (c.strands.KR.s : ℂ) * (c.strands.KL.s : ℂ) := cellJk_sq M d.conjMirror c
  have hsc : (starRingEnd ℂ) (kV) * (kV) * ((kV') * (starRingEnd ℂ) (kV) * (kV) * (kV)) =
      ((c.strands.KR.s : ℂ) * (c.strands.KL.s : ℂ)) ^ 2 := by
    rw [hcj]
    linear_combination (kV) ^ 4 * hk + ((kV) ^ 2 + (c.strands.KR.s : ℂ) * (c.strands.KL.s : ℂ)) * hsq
  have e1 := (congrArg₂ (fun m η => Fine.centreColumn SymPlGH.Evaluation.Frames.Coord.dagger m η (ΦSV))
    (cellHostMulΦ_conj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellHostUnitΦ_conj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw)).trans ((congrArg (Fine.centreColumn SymPlGH.Evaluation.Frames.Coord.dagger
        ((kV) • (((uV) ⊗ₘ (uV)) ≫ (MXV) ≫ adjC (uV))) ((kV') • ((EtaΦ) ≫ adjC (uV))))
      (cellHostSelfΦ_conj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw)).trans (Fine.centreColumn_smul _ _ _ _ _ _))
  exact ((congrArg (fun z => adjC (uV) ≫ z ≫ (uV)) e1).trans (Fine.comp_smul_comp _ _ _ _)).trans
    (congrArg₂ (· • ·) hsc ((Fine.conj_centreColumn SymPlGH.Evaluation.Frames.Coord.dagger (uV) hiso _ _ _ hM1 hM2 hS1
      hS2).trans hX))


end SymPlGH.Evaluation.Odd.Record
