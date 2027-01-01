module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChart
public import SymPlGH.Evaluation.Odd.Fine.ShoreHostOpen
public import SymPlGH.Evaluation.Odd.Fine.LabelOpening
public import SymPlGH.Evaluation.Odd.Fine.SHostLaws
public import SymPlGH.Evaluation.Odd.Chains.PsiCorner
public import SymPlGH.Evaluation.Odd.Structure.ShoreVacuum
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chart of the host letters of the cell carries the unit to the cut coevaluation (Section 15)

Lemma 15.16 (`G` is an algebra isomorphism from the fine host `C := D_R ⊗ D_L`, with
the unit `η ⊗ η`, onto `Z`), Section 15 (the realized units, cut by the position;
`C := S Sᵛ = e F_A(V) F_A(V)ᵛ e`).

At the cell of the last pair of slots, with the corner data of the cell:

* `cellJC_unit_adj_iB`, `cellJC_unit_adj_iA`: the units of the two probes read through the adjoints of their corners
  are the units of the corners;
* `cellJCB_unit_j`, `cellJCA_unit_j`: the units of the corners split into the fine host cut by the position;
* `cellFineUnit_eq`: **the unit of the fine host is the product `η ⊗ η` of the units of `F(D_R)` and `F(D_L)`**;
* `cellJHostChart_unit`: **the chart of the host letters on the pad, followed by the inclusion of the pad into
  `W Wᵛ`, carries the product of the units of the two probes to a multiple of the coevaluation of `W` cut by the
  position on both sides**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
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
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

open scoped Notation.ExtC Notation.JC RNatCell.Notation.SplR RNatCell.Notation.SplL RNatCell.Notation.HostR_HostL_etc

section Generic

variable {K : Type*} [Category K] [MonoidalCategory K]

/-- Two states moved by a closed arrow `z`: their product is moved by `z ≫ z`. -/
theorem leftUnitor_inv_tensor_comp {X X' : K} (z : 𝟙_ K ⟶ 𝟙_ K) (a : 𝟙_ K ⟶ X) (b : 𝟙_ K ⟶ X') :
    (λ_ (𝟙_ K)).inv ≫ ((z ≫ a) ⊗ₘ (z ≫ b)) = (z ≫ z) ≫ (λ_ (𝟙_ K)).inv ≫ (a ⊗ₘ b) := by
  have k1 : (λ_ (𝟙_ K)).inv ≫ (z ▷ 𝟙_ K) = z ≫ (λ_ (𝟙_ K)).inv := by
    rw [unitors_inv_equal, rightUnitor_inv_naturality]
  have k2 : (λ_ (𝟙_ K)).inv ≫ (𝟙_ K ◁ z) = z ≫ (λ_ (𝟙_ K)).inv := (leftUnitor_inv_naturality z).symm
  rw [← MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_def z z, Category.assoc,
    ← Category.assoc _ (z ▷ 𝟙_ K), k1, Category.assoc, ← Category.assoc _ (𝟙_ K ◁ z), k2]
  simp only [Category.assoc]

end Generic

section JointCornerUnits

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type} {read : L → BimCat F}
  {act : ActualClass (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F)))}
  {D : ChainData (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) act} (J : D.JointCorner)

/-- The unit of the mirror probe read through the adjoint of its corner is the unit of the corner. -/
theorem JointCorner.unit_adj_iB :
    D.Q.unit.hom ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint J.iB = J.B.unit := by
  have h1 : unitLeft J.e.hom (Words.real read D.Q.obj) ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint J.iB =
      (BimCat.bimMonoidalDagger (F := F)).adjoint J.iB := by
    rw [← J.iB_range, Category.assoc, J.iB_iso, Category.comp_id]
  rw [← h1, ← Category.assoc, ← J.iB_unit, Category.assoc, J.iB_iso, Category.comp_id]

/-- The unit of the left probe read through the adjoint of its corner is the unit of the corner. -/
theorem JointCorner.unit_adj_iA :
    D.P.unit.hom ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint J.iA = J.A.unit := by
  have h1 : unitLeft J.e.hom (Words.real read D.P.obj) ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint J.iA =
      (BimCat.bimMonoidalDagger (F := F)).adjoint J.iA := by
    rw [← J.iA_range, Category.assoc, J.iA_iso, Category.comp_id]
  rw [← h1, ← Category.assoc, ← J.iA_unit, Category.assoc, J.iA_iso, Category.comp_id]

end JointCornerUnits

/-! ### The units of the probes through the corners -/

/-- The unit of the mirror probe read through the adjoint of its corner is the unit of the corner. -/
theorem cellJC_unit_adj_iB : (ExtC).Q.unit.hom ≫ BimCat.adj (JC).iB = (JC).B.unit :=
  JointCorner.unit_adj_iB (JC)

/-- The unit of the left probe read through the adjoint of its corner is the unit of the corner. -/
theorem cellJC_unit_adj_iA : (ExtC).P.unit.hom ≫ BimCat.adj (JC).iA = (JC).A.unit :=
  JointCorner.unit_adj_iA (JC)

/-- The unit of the mirror corner splits into the unit of `F(D_R)` moved by the position of the cell. -/
theorem cellJCB_unit_j : (JC).B.unit ≫ (SplR).j = (uC) ≫ (HostR).cA.unit := by
  have hr := M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz
  have e : (JC).B.unit ≫ (SplR).j = (HostR).cA.unit ≫ (BimCat.adj (SplR).j ≫ (SplR).j) := Category.assoc _ _ _
  rw [e, hr]
  exact comp_lact_of_unit _ _

/-- The unit of the left corner splits into the unit of `F(D_L)` moved by the position of the cell. -/
theorem cellJCA_unit_j : (JC).A.unit ≫ (SplL).j = (uC) ≫ (HostL).cA.unit := by
  have hr := M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz
  have e : (JC).A.unit ≫ (SplL).j = (HostL).cA.unit ≫ (BimCat.adj (SplL).j ≫ (SplL).j) := Category.assoc _ _ _
  rw [e, hr]
  exact comp_lact_of_unit _ _

/-! ### The unit of the fine host -/

/-- **The unit of the fine host is the product of the units of `F(D_R)` and `F(D_L)`.** -/
theorem cellFineUnit_eq :
    (λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫ ((HostR).cA.unit ⊗ₘ (HostL).cA.unit) =
      M.cellFineUnit O hV hp pDL pDR := by
  have π : SHostPasses O.res (V := V) M.DR M.DL := by
    constructor <;> repeat' first | exact pDR | exact pDL | exact passesCarrier_unitC O.res hV hp |
      apply passesCarrier_tensor O.res hV hp
  have h := hostUnitOf_eq_hostUnit O.res hV hp (hom_onesCol M.rightSide.D M.rightSide.D_rowUnit)
    (hom_onesCol M.leftSide.D M.leftSide.D_rowUnit) M.fineHostUnit_hom π onesCol_prod_eq_chain
  rw [M.rightSide.shoreHost_cA_unit O hV hp _ pDR pAL pR1 pRv _,
    M.leftSide.shoreHost_cA_unit O hV hp _ pDL pAR pL1 pLv _, MonoidalCategory.tensorHom_def]
  exact h.symm

section BimGeneric

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The Gram of a state moved by a self-adjoint idempotent closed arrow and followed by an isometry. -/
theorem gram_moved_state {S W : BimCat F} (e : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)) (u : 𝟙_ (BimCat F) ⟶ S)
    (I : S ⟶ W) (hI : I ≫ BimCat.adj I = 𝟙 _) (he : BimCat.adj e = e) (hidem : e ≫ e = e) (k : ℂ)
    (hu : u ≫ BimCat.adj u = k • e) : (e ≫ u ≫ I) ≫ BimCat.adj (e ≫ u ≫ I) = k • e := by
  rw [BimCat.adj_comp_bim', BimCat.adj_comp_bim', he]
  simp only [Category.assoc]
  rw [reassoc_of% hI, reassoc_of% hu, Linear.smul_comp, Linear.comp_smul, hidem, hidem]

/-- A map ending in the range projection of an isometry with two-sided range `e` absorbs `e` on the right. -/
theorem range_ract {X Y W : BimCat F} (e : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)) (hidem : e ≫ e = e) (g : X ⟶ W)
    (I : Y ⟶ W) (hr : BimCat.adj I ≫ I = lact e W ≫ ract e W) :
    ((g ≫ BimCat.adj I) ≫ I) ≫ ract e W = (g ≫ BimCat.adj I) ≫ I := by
  simp only [Category.assoc]
  rw [reassoc_of% hr, hr, ract_comp, hidem]

end BimGeneric

/-! ### The unit law of the chart -/

set_option hygiene false in
local notation "cS" => hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
  chartUnitScale (Fin q) pair.leftSupport

set_option hygiene false in
local notation "padU" => (BimCat.cutEnd (M.cellPos O hV (l₀, r₀)) (M.cellPos_central O hV (l₀, r₀)) (WL)
  (M.cellPos_mul_self O hV (l₀, r₀)) (M.cellPos_star O hV (l₀, r₀)) (cS)).unit

/-- The position of the cell is idempotent. -/
theorem cellPos_idem : (eC) ≫ (eC) = (eC) :=
  BimCat.centralUnit_idem (F := cornerRefFrobenius hV) _ _ (M.cellPos_mul_self O hV (l₀, r₀))

set_option maxHeartbeats 430000 in
/-- **The chart of the host letters on the pad carries the product of the units of the two probes to the unit of the
pad algebra** `S Sᵛ` (Lemma 15.16), moved by the position of the cell. -/
theorem cellJHostChart_unit_cut :
    (λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫ ((ExtC).Q.unit.hom ⊗ₘ (ExtC).P.unit.hom) ≫
        cellJHostChart M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
          hpe hVz =
      (eC) ≫ (padU) := by
  have hpos : (uC) = (eC) := M.leftPosS_comp_rightPosS O hV (l₀, r₀)
  have hcorner : (λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫ ((ExtC).Q.unit.hom ⊗ₘ (ExtC).P.unit.hom) ≫
      BimCat.adj ((JC).iB ⊗ₘ (JC).iA) ≫ ((SplR).j ⊗ₘ (SplL).j) =
      (eC) ≫ M.cellFineUnit O hV hp pDL pDR := by
    rw [BimCat.adj_tensorHom_bim, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, cellJC_unit_adj_iB, cellJC_unit_adj_iA, cellJCB_unit_j,
      cellJCA_unit_j, leftUnitor_inv_tensor_comp, cellFineUnit_eq, hpos, cellPos_idem]
    rfl
  unfold cellJHostChart
  calc (λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫ ((ExtC).Q.unit.hom ⊗ₘ (ExtC).P.unit.hom) ≫
        BimCat.adj ((JC).iB ⊗ₘ (JC).iA) ≫ ((SplR).j ⊗ₘ (SplL).j) ≫
          M.cellPadChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 (l₀, r₀)
      = ((λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫ ((ExtC).Q.unit.hom ⊗ₘ (ExtC).P.unit.hom) ≫
          BimCat.adj ((JC).iB ⊗ₘ (JC).iA) ≫ ((SplR).j ⊗ₘ (SplL).j)) ≫
          M.cellPadChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 (l₀, r₀) := by
        simp only [Category.assoc]
    _ = (eC) ≫ (M.cellFineUnit O hV hp pDL pDR ≫
          M.cellPadChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 (l₀, r₀)) := by
        rw [hcorner]; exact Category.assoc _ _ _
    _ = (eC) ≫ (padU) := by rw [M.cellPadChart_unit O hV hp pDL pDR pAL pR1 pRv pAR pL1 (l₀, r₀)]; rfl

/-- The image of the units followed by the inclusion of the pad, as a moved state. -/
theorem cellJHostChart_unit_incl :
    (λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫ ((ExtC).Q.unit.hom ⊗ₘ (ExtC).P.unit.hom) ≫
        cellJHostChart M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
          hpe hVz ≫ (cPI) =
      (eC) ≫ (padU) ≫ (cPI) := by
  calc _ = ((λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫ ((ExtC).Q.unit.hom ⊗ₘ (ExtC).P.unit.hom) ≫
        cellJHostChart M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
          hpe hVz) ≫ (cPI) := by simp only [Category.assoc]
    _ = ((eC) ≫ (padU)) ≫ (cPI) := by rw [cellJHostChart_unit_cut]; rfl
    _ = _ := Category.assoc _ _ _

/-- The unit of the pad algebra followed by the inclusion of the pad is the coevaluation of `W` cut by the position of
the cell on both sides. -/
theorem padUnit_incl :
    (padU) ≫ (cPI) = (cS) • ((WL).dualCoev ≫ lact (eC) ((WL) ⊗ BimCat.dualObj (WL)) ≫
      ract (eC) ((WL) ⊗ BimCat.dualObj (WL))) := by
  change ((cS) • (BimCat.cutObj (M.cellPos O hV (l₀, r₀)) (M.cellPos_central O hV (l₀, r₀)) (WL)
      (M.cellPos_mul_self O hV (l₀, r₀)) (M.cellPos_star O hV (l₀, r₀))).dualCoev) ≫ (cPI) = _
  rw [Linear.smul_comp, ← BimCat.cutPairIncl_range, ← BimCat.dualCoev_conj _ (BimCat.cutι_iso _ _ _ _ _),
    BimCat.adj_tensorHom_bim, Category.assoc]

/-- **The chart of the host letters on the pad carries the unit to the cut coevaluation** (Section 15):
followed by the inclusion of the pad `S Sᵛ` into `W Wᵛ`, the product of the units of the two probes goes to
`h_R^(-1/2) b^(1/2)` times the coevaluation of `W` cut by the position of the cell on both sides. -/
theorem cellJHostChart_unit :
    (λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫ ((ExtC).Q.unit.hom ⊗ₘ (ExtC).P.unit.hom) ≫
        cellJHostChart M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
          hpe hVz ≫ (cPI) =
      (cS) • ((WL).dualCoev ≫ lact (eC) ((WL) ⊗ BimCat.dualObj (WL)) ≫ ract (eC) ((WL) ⊗ BimCat.dualObj (WL))) := by
  rw [cellJHostChart_unit_incl, padUnit_incl, Linear.comp_smul, ← Category.assoc, ← comp_lact_of_unit,
    Category.assoc, ← Category.assoc (lact (eC) _), lact_comp, cellPos_idem]

/-- **The Gram of the image of the unit** is `|h_R^(-1/2) b^(1/2)|² q` times the position of the cell. -/
theorem cellJHostChart_unit_gram :
    ((λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫ ((ExtC).Q.unit.hom ⊗ₘ (ExtC).P.unit.hom) ≫
        cellJHostChart M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
          hpe hVz ≫ (cPI)) ≫
      BimCat.adj ((λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫ ((ExtC).Q.unit.hom ⊗ₘ (ExtC).P.unit.hom) ≫
        cellJHostChart M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
          hpe hVz ≫ (cPI)) =
      ((cS) * star (cS) * (q : ℂ)) • (eC) := by
  have hW : ∀ x, ((WL).bim.left x).trace = (q : ℂ) * (cornerRefFrobenius hV).τ x := fun x =>
    ((carrierData O.res M.L1 hV hp pL1).trace_letter_left x).trans
      (congrArg (· * _) (congrArg Nat.cast (Fintype.card_fin q)))
  have hg := BimCat.cutEnd_unit_gram (M.cellPos O hV (l₀, r₀)) (M.cellPos_central O hV (l₀, r₀)) (WL)
    (M.cellPos_mul_self O hV (l₀, r₀)) (M.cellPos_star O hV (l₀, r₀)) (c := cS) hW
  have hadj : BimCat.adj (eC) = (eC) :=
    BimCat.adj_centralUnit (F := cornerRefFrobenius hV) _ _ (M.cellPos_star O hV (l₀, r₀))
  rw [cellJHostChart_unit_incl]
  exact gram_moved_state _ _ _ (BimCat.cutPairIncl_iso _ _ _ _ _) hadj (cellPos_idem M O hV l₀ r₀) _ hg

set_option maxHeartbeats 360000 in
/-- **The chart of the host letters on the pad, followed by the inclusion of the pad, absorbs the right action of the
position of the cell.** -/
theorem cellJHostChart_ract :
    (cellJHostChart M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
        hVz ≫ (cPI)) ≫ ract (eC) ((WL) ⊗ BimCat.dualObj (WL)) =
      cellJHostChart M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
        hVz ≫ (cPI) := by
  obtain ⟨g, hg⟩ : ∃ g, M.cellPadChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 (l₀, r₀) = g ≫ BimCat.adj (cPI) :=
    ⟨_, rfl⟩
  have h := range_ract (eC) (cellPos_idem M O hV l₀ r₀)
    (BimCat.adj ((JC).iB ⊗ₘ (JC).iA) ≫ ((SplR).j ⊗ₘ (SplL).j) ≫ g) (cPI) (BimCat.cutPairIncl_range _ _ _ _ _)
  have e : cellJHostChart M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      hVe hpe hVz = (BimCat.adj ((JC).iB ⊗ₘ (JC).iA) ≫ ((SplR).j ⊗ₘ (SplL).j) ≫ g) ≫ BimCat.adj (cPI) := by
    unfold cellJHostChart
    rw [hg]
    simp only [Category.assoc]
    rfl
  rw [e]
  exact h

end SymPlGH.Evaluation.Odd.Record
