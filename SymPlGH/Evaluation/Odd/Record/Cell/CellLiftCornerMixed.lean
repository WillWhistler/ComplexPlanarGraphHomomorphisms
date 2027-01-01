module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftCornerOwn
public import SymPlGH.Evaluation.Odd.Chains.HostMixedCorner
public import SymPlGH.Evaluation.Odd.Structure.ShoreMixedChart
public import SymPlGH.Evaluation.Odd.Structure.MixedChartMatrices
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chain of each probe of the cell on the host version of the corner of the other probe (Section 15)

Lemma 15.16 (in the host version, through the left action embedding into `M M^v`, the passage is the restriction
of the S-host, and for the mixed pair the realised passage is used; `Q_y P_λ` is a combination of the `P_κ Q_z` with
`z` in the class of `y`; the source `H`).

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`, with the corner data of the cell. The host
version of the corner `e calD` of the mirror probe lies in the host of the left shore on the slice `u ⊗ A_R`, as the
fine incidence `J_R : D_R → A_R`; the four-cycle `S` keeps the range of `1 ⊗ J_R` and restricts there to the double
fine compression `g = (J_R^* ⊗ 1) S (1 ⊗ J_R)`; the same holds for the mirror shore with `J_L`:

* `cellMixMatFalse`, `cellMixHomFalse`: the natural map `g` of `D_L ⊗ D_R`;
* `cellMixSlide_false`: `S (1 ⊗ θ) = (θ ⊗ 1) g` for `θ = c_D⁻¹ J_R`;
* `cellMixThetaFalse`, `cellMixHost_false`: the host version of the mirror corner in the host of the left shore;
* `cellMixChart_false`, `cellMixFactor_false`: the host version of the mirror corner, read on the cut wire;
* `cellMixCable_false`: **the cable of the chain of the left shore and its mate through `W Wᵛ`, read on the corner
  `e calA` of its probe and on the host version of the corner `e calD` of the mirror probe, is the cut of the opening
  of `g`**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)

section Generic

universe u v

variable {C' : Type u} [Category.{v} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d : MonoidalDagger C'}

/-- The cut `(j_X ⊗ 1)(1 ⊗ j_Y) t (j_Y^* ⊗ 1)(1 ⊗ j_X^*)` is `(j_X ⊗ j_Y) t (j_Y^* ⊗ j_X^*)`. -/
theorem whisker_sandwich {X Y A B : C'} (jX : A ⟶ X) (jY : B ⟶ Y) (t : X ⊗ Y ⟶ Y ⊗ X) :
    (jX ▷ B) ≫ ((X ◁ jY) ≫ t ≫ (d.adjoint jY ▷ X)) ≫ (B ◁ d.adjoint jX) =
      (jX ⊗ₘ jY) ≫ t ≫ (d.adjoint jY ⊗ₘ d.adjoint jX) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]

/-- The restriction `(1 ⊗ j_Y) t (j_Y^* ⊗ 1)` keeps the corner cut by `e` on the left factor. -/
theorem keep_two_whisker {e : 𝟙_ C' ⟶ 𝟙_ C'} (he : e ≫ e = e) {X Y A B : C'} (hX : UnitCommutes e X)
    (hY : UnitCommutes e Y) (jX : A ⟶ X) (jY : B ⟶ Y) (rX : d.adjoint jX ≫ jX = unitLeft e X)
    (rY : d.adjoint jY ≫ jY = unitLeft e Y) (iX : jX ≫ d.adjoint jX = 𝟙 A) (iY : jY ≫ d.adjoint jY = 𝟙 B)
    (t : X ⊗ Y ⟶ Y ⊗ X) :
    (jX ▷ B) ≫ ((X ◁ jY) ≫ t ≫ (d.adjoint jY ▷ X)) ≫ (B ◁ unitLeft e X) =
      (jX ▷ B) ≫ ((X ◁ jY) ≫ t ≫ (d.adjoint jY ▷ X)) := by
  have hk := corner_keep_two (d := d) he hX hY jX jY rX rY iX iY t
  have e1 : (jX ▷ B) ≫ (X ◁ jY) = jX ⊗ₘ jY := (MonoidalCategory.tensorHom_def _ _).symm
  have e2 : (d.adjoint jY ▷ X) ≫ (B ◁ unitLeft e X) =
      ((d.adjoint jY ≫ jY) ⊗ₘ (d.adjoint jX ≫ jX)) ≫ (d.adjoint jY ▷ X) := by
    rw [rX, MonoidalCategory.tensorHom_def, Category.assoc, MonoidalCategory.whisker_exchange,
      ← MonoidalCategory.comp_whiskerRight_assoc, Category.assoc, iY, Category.comp_id]
  calc (jX ▷ B) ≫ ((X ◁ jY) ≫ t ≫ (d.adjoint jY ▷ X)) ≫ (B ◁ unitLeft e X)
      = (jX ⊗ₘ jY) ≫ t ≫ ((d.adjoint jY ≫ jY) ⊗ₘ (d.adjoint jX ≫ jX)) ≫ (d.adjoint jY ▷ X) := by
        rw [← e2, ← e1]; simp only [Category.assoc]
    _ = _ := by rw [reassoc_of% hk, ← e1]; simp only [Category.assoc]

end Generic

/-- **The double fine compression of the four-cycle** `g = (J_R^* ⊗ 1) S (1 ⊗ J_R) : D_L ⊗ D_R → D_R ⊗ D_L`. -/
abbrev cellMixMatFalse : Matrix (pair.leftSupport × pair.rightSupport) (pair.rightSupport × pair.leftSupport) ℂ :=
  ((fineIncidence S.charts.left)ᴴ ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
    (fourCycleS S.charts.right S.charts.rightForm M.hadamard *
      ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ fineIncidence S.charts.left))

/-- `g` is natural for both outer codes. -/
abbrev cellMixHomFalse : Carrier.Hom (M.DL.tensor M.DR) (M.DR.tensor M.DL) (cellMixMatFalse M) :=
  (((Carrier.Hom.id M.DL).kron M.fineR_hom).comp M.fourCycle_hom).comp (M.fineR_hom.adjoint.kron (Carrier.Hom.id M.DL))

set_option hygiene false in
local notation "cDL" => (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)))⁻¹

/-- **The four-cycle keeps the range of `1 ⊗ θ`**, `θ = c_D⁻¹ J_R`, and restricts there to `g` (Lemma 15.16). -/
theorem cellMixSlide_false :
    fourCycleS S.charts.right S.charts.rightForm M.hadamard *
        ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ (cDL • fineIncidence S.charts.left)) =
      ((cDL • fineIncidence S.charts.left) ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
        cellMixMatFalse M := by
  have hsl := fourCycleS_slide S.charts.right S.charts.rightForm S.charts.left S.charts.leftForm M.hadamard
  have iD : (fineIncidence S.charts.left)ᴴ * fineIncidence S.charts.left = 1 := fineIncidence_isometry _
  have hg : cellMixMatFalse M = doubleFineFourCycle S.charts.right S.charts.left := by
    rw [cellMixMatFalse, hsl, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, iD, Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.one_mul]
  rw [hg, Matrix.kronecker_smul, Matrix.mul_smul, hsl, Matrix.smul_kronecker, Matrix.smul_mul]

variable (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

open scoped RNatCell.Notation.ePos RNatCell.Notation.hostL RNatCell.Notation.hostRR

/-- The inclusion of the corner `e calA` into `F(D_L)`. -/
abbrev cellJA : (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).E ⟶ FO O.res hV hp M.DL pDL :=
  (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).j

/-- The inclusion of the corner `e calD` into `F(D_R)`. -/
abbrev cellJD : (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).E ⟶ FO O.res hV hp M.DR pDR :=
  (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).j

open scoped RNatCell.Notation.jA_jD

/-- The inclusion `jA` is an isometry. -/
theorem cellJA_iso : (jA) ≫ BimCat.adj (jA) = 𝟙 _ :=
  (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).iso

/-- The inclusion `j_d` is an isometry. -/
theorem cellJD_iso : (j_d) ≫ BimCat.adj (j_d) = 𝟙 _ :=
  (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).iso

/-- The range of `jA` is the cut by the position on the left corner. -/
theorem cellJA_range : BimCat.adj (jA) ≫ (jA) = unitLeft (ePos) (FO O.res hV hp M.DL pDL) :=
  M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz

/-- The range of `j_d` is the cut by the position on the right corner. -/
theorem cellJD_range : BimCat.adj (j_d) ≫ (j_d) = unitLeft (ePos) (FO O.res hV hp M.DR pDR) :=
  M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz

/-- The position of the cell acts equally on both sides of `F(D_L)`. -/
theorem cellPosComm_DL : UnitCommutes (ePos) (FO O.res hV hp M.DL pDL) :=
  unitCommutes_comp_of (M.leftPosS_calA O hV hp pDL l₀)
    (M.leftSide.pos_calA O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL)

/-- The position of the cell acts equally on both sides of `F(D_R)`. -/
theorem cellPosComm_DR : UnitCommutes (ePos) (FO O.res hV hp M.DR pDR) :=
  unitCommutes_comp_of (M.rightSide.pos_calA O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR)
    (M.rightSide.otherPos_calA O hV hp pDR (M.outerFamily.slotAt O.sort true r₀))

/-- **The opening of `g`** as a passage of `F(D_L) ⊗ F(D_R)`. -/
abbrev cellMixTOFalse :
    FO O.res hV hp M.DL pDL ⊗ FO O.res hV hp M.DR pDR ⟶ FO O.res hV hp M.DR pDR ⊗ FO O.res hV hp M.DL pDL :=
  tensorOpened O.res hV hp (cellMixHomFalse M) pDL pDR (passesCarrier_tensor O.res hV hp _ _ pDL pDR) pDR pDL
    (passesCarrier_tensor O.res hV hp _ _ pDR pDL)

/-- **The host version of the corner `e calD` in the host of the left shore**: `q^(-1/2) j_(e calD) F(c_D⁻¹ J_R)`. -/
abbrev cellMixThetaFalse :
    (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).E ⟶ FO O.res hV hp M.AR pAR :=
  hadamardClassScale (Fin q) • ((j_d) ≫ carrierHom O.res hV hp (M.fineR_hom.smul (cDL)) pDR pAR)

/-- **The restriction of the four-cycle to the host version of the mirror corner**:
`(1 ⊗ j_(e calD)) F(g) (j_(e calD)^* ⊗ 1)`. -/
abbrev cellMixGpFalse :
    FO O.res hV hp M.DL pDL ⊗ (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).E ⟶
      (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).E ⊗ FO O.res hV hp M.DL pDL :=
  (_ ◁ (j_d)) ≫ cellMixTOFalse M O hV hp pDL pDR ≫ (BimCat.adj (j_d) ▷ _)

/-- **The cut of the opening of `g` by the corners** `e calA`, `e calD`. -/
abbrev cellMixNuFalse :
    (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).E ⊗
        (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).E ⟶
      (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).E ⊗
        (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).E :=
  ((jA) ⊗ₘ (j_d)) ≫ cellMixTOFalse M O hV hp pDL pDR ≫ (BimCat.adj (j_d) ⊗ₘ BimCat.adj (jA))

/-- **The four-cycle carries the host version of the mirror corner to its restriction** (Lemma 15.16). -/
theorem cellMixSquare_false :
    (FO O.res hV hp M.DL pDL ◁ cellMixThetaFalse M O hV hp pAR pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz) ≫
        (shostS M.leftSide.s_hom M.leftSide.laws (M.leftSide.hostPasses O hV hp pDL pAR)).map =
      cellMixGpFalse M O hV hp pDL pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫
        (cellMixThetaFalse M O hV hp pAR pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ▷ FO O.res hV hp M.DL pDL) := by
  have hsl := tensorOpened_slide (R := O.res) (hV := hV) (hp := hp) M.fourCycle_hom (M.fineR_hom.smul (cDL))
    (cellMixHomFalse M) (cellMixSlide_false M) pDL pAR pDR (passesCarrier_tensor O.res hV hp _ _ pDL pAR)
    (passesCarrier_tensor O.res hV hp _ _ pAR pDL) (passesCarrier_tensor O.res hV hp _ _ pDL pDR)
    (passesCarrier_tensor O.res hV hp _ _ pDR pDL)
  have hk : (_ ◁ (j_d)) ≫ cellMixTOFalse M O hV hp pDL pDR ≫ ((BimCat.adj (j_d) ≫ (j_d)) ▷ _) =
      (_ ◁ (j_d)) ≫ cellMixTOFalse M O hV hp pDL pDR :=
    corner_keep_one (d := BimCat.bimMonoidalDagger) (cellPosComm_DL M O hV hp pDL l₀ r₀) (j_d)
      (cellJD_range M O hV hp pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz)
      (cellJD_iso M O hV hp pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz) (cellMixTOFalse M O hV hp pDL pDR)
  have hS : (shostS M.leftSide.s_hom M.leftSide.laws (M.leftSide.hostPasses O hV hp pDL pAR)).map =
      tensorOpened O.res hV hp M.fourCycle_hom pDL pAR (passesCarrier_tensor O.res hV hp _ _ pDL pAR) pAR pDL
        (passesCarrier_tensor O.res hV hp _ _ pAR pDL) := rfl
  have inner : (FO O.res hV hp M.DL pDL ◁ ((j_d) ≫ carrierHom O.res hV hp (M.fineR_hom.smul (cDL)) pDR pAR)) ≫
        (shostS M.leftSide.s_hom M.leftSide.laws (M.leftSide.hostPasses O hV hp pDL pAR)).map =
      ((_ ◁ (j_d)) ≫ cellMixTOFalse M O hV hp pDL pDR ≫ (BimCat.adj (j_d) ▷ _)) ≫
        (((j_d) ≫ carrierHom O.res hV hp (M.fineR_hom.smul (cDL)) pDR pAR) ▷ FO O.res hV hp M.DL pDL) := by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, hS, hsl]
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc (BimCat.adj (j_d)), reassoc_of% hk]
  exact smul_square (hadamardClassScale (Fin q)) _ _ _ inner

open scoped RNatCell.Notation.iL_iR_etc

/-- The host version of the mirror corner on the unit slice of the host of the mirror shore. -/
abbrev cellMixXFalse : (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).E ⟶
    (carrierData O.res (M.DR.tensor M.AL) hV hp (passesCarrier_tensor O.res hV hp _ _ pDR pAL)).letter :=
  hadamardClassScale (Fin q) • ((j_d) ≫ (ρ_ _).inv ≫ (_ ◁ M.rightSide.unitAR O hV hp pAL) ≫
    M.rightSide.hostZeta O hV hp pDR pAL)

/-- **The host version of the mirror corner is its chart in the host of the mirror shore** carried to `W`. -/
theorem cellMixChart_false :
    cellIncDTrue M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫
        cellHostChart_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀ =
      cellMixXFalse M O hV hp pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫
        BimCat.adj (M.rightSide.shoreHostMap O hV hp (iR) pDR pAL pR1 pRv) ≫
          (((ιR) ≫ (swR)) ⊗ₘ BimCat.conjHom ((ιR) ≫ (swR))) := by
  have h := M.rightSide.incD_actChart O hV hp (iR) pDR pAL pR1 pRv pAR (M.outerFamily.sort_slotAt false l₀)
    (M.shore_hcpiR O hV hp _ pDR pAL pR1 pRv pAR _)
    (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).j
    (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).iso
    (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellPos_shorePos_right O hV hp pDR pAL pR1 pRv (l₀, r₀))
  unfold cellHostChart_true
  rw [← Category.assoc]
  erw [h]
  exact smul_comp_tail _ _ _ _ _ _ _

/-- `q^(-1/2) H` with its conjugate on the duals. -/
theorem cellSrcConj_hom : Carrier.Hom M.Rv M.Lv ((hadamardClassScale (Fin q) • core D.presentation).map star) := by
  have e : (hadamardClassScale (Fin q) • core D.presentation).map star =
      hadamardClassScale (Fin q) • (core D.presentation).map star := by
    ext a b
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, star_mul', hadamardClassScale_adjoint]
  rw [e]
  exact M.srcRv_hom.smul _

/-- **The chart transport of the mirror corner into the host of the left shore** (Lemma 15.16):
`G_L^* (f ⊗ f̄) G' (1 ⊗ u) = (u ⊗ 1) c_D⁻¹ J_R`. -/
theorem cellMixMat_transport_false :
    (M.leftSide.gᴴ * (((hadamardClassScale (Fin q) • core D.presentation) ⊗ₖ
        (hadamardClassScale (Fin q) • core D.presentation).map star) * M.rightSide.g)) *
        (((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ onesCol (Fin q)) *
          (Carrier.rightUnitorMat pair.leftSupport)ᴴ) =
      ((onesCol pair.rightSupport ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * (Carrier.leftUnitorMat (Fin q))ᴴ) *
        ((cDL) • fineIncidence S.charts.left) := by
  have : Nonempty (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) := M.leftSide.classes
  have hτ : (core D.presentation)ᴴ * (core D.presentation)ᴴᴴ = (Fintype.card (Fin q) : ℂ) • 1 := by
    rw [conjTranspose_conjTranspose]; exact M.hadamard.conjTranspose_mul
  have hq : (Fintype.card (Fin q) : ℂ) ≠ 0 := by rw [Fintype.card_fin]; exact M.card_ne_zero'
  have h := chartL_transport (core D.presentation) (core D.presentation)ᴴ (fineIncidence S.charts.right)
    (fineIncidence S.charts.left) _ (hadamardClassScale_ne_zero' _) hτ (fineIncidence_rowSum S.charts.right)
    M.chart_iso hq
  exact h

/-- **The host version of the mirror corner lies on the slice `u ⊗ A_R` of the host of the left shore, as `θ`**
(Lemma 15.16: `Q_y P_λ` is a combination of the `P_κ Q_z`). -/
theorem cellMixHost_false :
    ((cellIncDTrue M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫
        cellHostChart_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀) ≫
        (BimCat.adj (ιL) ⊗ₘ BimCat.adj (BimCat.conjHom (ιL)))) ≫
        M.leftSide.shoreHostMap O hV hp (iL) pDL pAR pL1 pLv =
      cellMixThetaFalse M O hV hp pAR pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫ (λ_ _).inv ≫
        (openedUnitOf (passesCarrier_unitC O.res hV hp) M.leftSide.D (hom_onesCol M.leftSide.D M.leftSide.D_rowUnit)
          pDL ▷ _) ≫ M.leftSide.hostZeta O hV hp pDL pAR := by
  have hjc : UnitCommutes (ePos) (FO O.res hV hp M.DR pDR) :=
    unitCommutes_comp_of (M.rightSide.pos_calA O hV hp (iR) pDR) (M.rightSide.otherPos_calA O hV hp pDR (iL))
  have hpσ : M.leftSide.posUnit O hV (iL) ≫ (ePos) = ePos :=
    M.cellPos_shorePos_left O hV hp pDL pAR pL1 pLv (l₀, r₀)
  have hpτ : M.rightSide.posUnit O hV (iR) ≫ (ePos) = ePos :=
    M.cellPos_shorePos_right O hV hp pDR pAL pR1 pRv (l₀, r₀)
  rw [cellMixChart_false]
  exact ShoreSide.mixed_chart_host M.leftSide M.rightSide O hV hp (iL) (iR) pDL pAR pL1 pLv pDR pAL pR1 pRv
    (M.srcR1_hom.smul (hadamardClassScale (Fin q))) (cellSrcConj_hom M) (j_d)
    (cellJD_iso M O hV hp pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz) (cellJD_range M O hV hp pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz)
    hjc hpσ hpτ M.srcScale_iso M.srcScale_coiso (M.fineR_hom.smul (cDL)) (cellMixMat_transport_false M)
    (hadamardClassScale (Fin q))

open scoped RNatCell.Notation.SL_QL

set_option hygiene false in
local notation "jBL" => (cellIncDTrue M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫
  cellHostChart_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀) ≫
  (BimCat.adj (ιL) ⊗ₘ BimCat.adj (BimCat.conjHom (ιL)))

/-- **The host version of the mirror corner lies in the cut `M Mᵛ` of the wire of the left shore.** -/
theorem cellMixFactor_false :
    (jBL) ≫ ((ιL) ⊗ₘ BimCat.conjHom (ιL)) =
      cellIncDTrue M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫
        cellHostChart_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀ := by
  have hjc : UnitCommutes (ePos) (FO O.res hV hp M.DR pDR) :=
    unitCommutes_comp_of (M.rightSide.pos_calA O hV hp (iR) pDR) (M.rightSide.otherPos_calA O hV hp pDR (iL))
  have hpσ : M.leftSide.posUnit O hV (iL) ≫ (ePos) = ePos :=
    M.cellPos_shorePos_left O hV hp pDL pAR pL1 pLv (l₀, r₀)
  rw [cellMixChart_false]
  exact ShoreSide.mixed_chart_factor M.leftSide M.rightSide O hV hp (iL) (iR) pL1 pDR pAL pR1 pRv
    (M.srcR1_hom.smul (hadamardClassScale (Fin q))) (cellSrcConj_hom M) (j_d)
    (cellJD_iso M O hV hp pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz) (cellJD_range M O hV hp pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz)
    hjc hpσ (hadamardClassScale (Fin q))

/-- **The mixed host square at the cell** (Lemma 15.16): the adjoint
corner passage of the S-host of the left shore carries `E ⊗ jB` to `jB ⊗ E` through the restriction of `S`. -/
theorem cellMixSquareHost_false :
    (((SL).toShoreData (QL)).X.DF.obj ◁ (jBL)) ≫ BimCat.adj ((SL).toShoreData (QL)).X.c.map =
      (((SL).H.k ▷ _) ≫ cellMixGpFalse M O hV hp pDL pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫
        (_ ◁ BimCat.adj (SL).H.k)) ≫ ((jBL) ▷ ((SL).toShoreData (QL)).X.DF.obj) :=
  ShoreHost.host_mixed_corner (hostL) (shostR M.leftSide.r_hom M.leftSide.laws (M.leftSide.hostPasses O hV hp pDL pAR))
    (shostS M.leftSide.s_hom M.leftSide.laws (M.leftSide.hostPasses O hV hp pDL pAR))
    (carrierTensorIso O.res M.leftSide.D M.leftSide.A hV hp pDL pAR (passesCarrier_tensor O.res hV hp _ _ pDL pAR))
    rfl rfl (openedUnitOf (passesCarrier_unitC O.res hV hp) M.leftSide.D (hom_onesCol M.leftSide.D M.leftSide.D_rowUnit)
      pDL)
    (tensorOpened_throughUnit (R := O.res) (hV := hV) (hp := hp) (passesCarrier_unitC O.res hV hp)
      (hom_onesCol M.leftSide.D M.leftSide.D_rowUnit) M.leftSide.r_hom pDL pDL
      (passesCarrier_tensor O.res hV hp _ _ pDL pDL) (passesCarrier_tensor O.res hV hp _ _ pDL pDL)
      (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pDL)
      (passesCarrier_tensor O.res hV hp _ _ pDL (passesCarrier_unitC O.res hV hp)) M.leftSide.laws.r_unitThrough)
    (jBL) (cellMixThetaFalse M O hV hp pAR pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz)
    (cellMixHost_false M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz)
    (cellMixGpFalse M O hV hp pDL pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz)
    (cellMixSquare_false M O hV hp pDL pAR pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz)

/-- **The cable of the chain of the left shore and its mate through `W Wᵛ`, read on the corner `e calA` of its probe
and on the host version of the corner `e calD` of the mirror probe, is the cut of the opening of `g`** (Lemma 15.16). -/
theorem cellMixCable_false :
    (cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz ⊗ₘ
        (cellIncDTrue M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫
          cellHostChart_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀)) ≫
        (((SL).toShoreData (QL)).chainPassage.cable ((SL).toShoreData (QL)).matePassage).map =
      cellMixNuFalse M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫
        ((cellIncDTrue M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫
          cellHostChart_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀) ⊗ₘ
          cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz) := by
  have hge : ((jA) ▷ _) ≫ cellMixGpFalse M O hV hp pDL pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫
      (_ ◁ unitLeft (ePos) (FO O.res hV hp M.DL pDL)) =
      ((jA) ▷ _) ≫ cellMixGpFalse M O hV hp pDL pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz :=
    keep_two_whisker (d := BimCat.bimMonoidalDagger) (cellPos_idem' M O hV l₀ r₀)
      (cellPosComm_DL M O hV hp pDL l₀ r₀) (cellPosComm_DR M O hV hp pDR l₀ r₀) (jA) (j_d)
      (cellJA_range M O hV hp pDL pAR pL1 pLv l₀ r₀ hVe hpe hVz)
      (cellJD_range M O hV hp pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz)
      (cellJA_iso M O hV hp pDL pAR pL1 pLv l₀ r₀ hVe hpe hVz)
      (cellJD_iso M O hV hp pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz) (cellMixTOFalse M O hV hp pDL pDR)
  have key := (SL).mixed_corner (QL) (jBL) (cellMixGpFalse M O hV hp pDL pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz)
    (cellMixSquareHost_false M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz)
    (M.cellSplitDLeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitLeft O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitDLeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitLeft_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
    (M.cellPos_shorePos_left O hV hp pDL pAR pL1 pLv (l₀, r₀)) (cellPos_idem' M O hV l₀ r₀) hge
  have e := cellMixFactor_false M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz
  exact (congrArg (fun t => (cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz ⊗ₘ t) ≫
      (((SL).toShoreData (QL)).chainPassage.cable ((SL).toShoreData (QL)).matePassage).map) e.symm).trans
    (key.trans ((congrArg (· ≫ _) (whisker_sandwich (d := BimCat.bimMonoidalDagger) (jA) (j_d)
      (cellMixTOFalse M O hV hp pDL pDR))).trans
      (congrArg (fun t => cellMixNuFalse M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫
        (t ⊗ₘ cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz)) e)))

end SymPlGH.Evaluation.Odd.Record
