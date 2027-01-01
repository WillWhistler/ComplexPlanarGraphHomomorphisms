module

public import SymPlGH.Evaluation.Odd.Structure.ShoreTwist
public import SymPlGH.Evaluation.Odd.Structure.ShoreVacuumProducers

@[expose] public section

attribute [local simp] Function.swap

/-!
# The vacua of the fine strands pass the opened mixed exchange in their slots (Lemma 13.3 and Lemma 15.16)

Theorem 15.11 (an actual projection fixing a vector passed literally commutes with the actual unitary passages
flipping it), Lemma 15.16 (the vacuum `P_0` of each fine strand; the vacuum projections commute with `t`).

* `FineCodeData.vacuumProj_family_exchange_passing`, `FineCodeData.vacuumProj_family_exchange_through`: for a family
  with the charts and the shores of the fine family, the vacuum of a fine strand passes every exchange of the family in
  the slot of the strand, both as the passing strand, `R (P_0 ⊗ 1) = (1 ⊗ P_0) R`, and as the strand passed through,
  `R (1 ⊗ P_0) = (P_0 ⊗ 1) R`. The vacuum is actual at the chart of its strand and fixes its unit, and the exchanges
  are actual unitaries flipping both units (Lemma 13.3: `exchange_passing_comm`,
  `commutes_projection_of_placedAnchoredRange`).
* `ShoreMatrices.mixed_vacuum_left`, `mixed_vacuum_right`: hence the mixed exchange `τ` of the shores is passed by the
  vacuum of `D_L` in its slot and by that of `D_R` in its slot.
* `ShoreMatrices.shoreTwist_vacLeft`, `shoreTwist_vacRight`: the opened vacua of the two shores (`vacOpen`) pass the
  opened mixed exchange `shoreTwist` in their slots (`tensorOpened_passing`, `tensorOpened_slotRight`);
* `ShoreMatrices.shoreCutTwist_vacLeft`, `shoreCutTwist_vacRight`: their cuts by central splits onto the action of a
  central `e` commuting with both algebras pass the cut of `shoreTwist` in their slots (`cutTwist_passL_positions`,
  `cutTwist_passR_positions`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

namespace Fine.FineCodeData

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} (d : FineCodeData X CR CL)

/-- **The vacuum of the passing strand passes every exchange of a family with the fine charts** (Lemma 13.3):
`R (P_0 ⊗ 1) = (1 ⊗ P_0) R`. -/
theorem vacuumProj_family_exchange_passing (F' : NativeNeutralProbeFamily X.palette (FineProbeLabel S T))
    (hshore : F'.shore = id) (hchart : ∀ i, F'.chart i = d.F.chart i) (s t : Bool) :
    (F'.exchange s t).exchange * (d.vacuumProj s ⊗ₖ (1 : Matrix (FineProbeLabel S T t) (FineProbeLabel S T t) ℂ)) =
      ((1 : Matrix (FineProbeLabel S T t) (FineProbeLabel S T t) ℂ) ⊗ₖ d.vacuumProj s) *
        (F'.exchange s t).exchange := by
  have := d.nonempty s
  have := d.nonempty t
  have e1 : F'.shore s = d.F.shore s := by rw [hshore, d.shore]
  have actual : d.vacuumProj s ∈ X.palette.currentCodeMapBank (fun _ : Fin 1 => F'.shore s)
      (fun _ : Fin 1 => F'.shore s) 0 0 (F'.chart s) (F'.chart s) := by
    rw [e1, hchart]
    exact d.vacuumProj_actual s
  exact X.exchange_passing_comm (F'.isometry s) (F'.isometry t) (F'.exchange s t).exchange
    (F'.exchange s t).iso (F'.exchange s t).coiso (F'.exchange s t).units
    ⟨(F'.exchange s t).placement, (F'.exchange s t).scale, (F'.exchange s t).scaleLive, (F'.exchange s t).read⟩
    (d.vacuumProj s) (d.vacuumProj_hermitian s) (d.vacuumProj_idem s) (d.vacuumProj_fix s) actual (F'.wire t)

set_option maxHeartbeats 800000 in
/-- **The vacuum of the strand passed through passes every exchange of a family with the fine charts** (Lemma 13.3):
`R (1 ⊗ P_0) = (P_0 ⊗ 1) R`. -/
theorem vacuumProj_family_exchange_through (F' : NativeNeutralProbeFamily X.palette (FineProbeLabel S T))
    (hshore : F'.shore = id) (hchart : ∀ i, F'.chart i = d.F.chart i) (s t : Bool) :
    (F'.exchange s t).exchange * ((1 : Matrix (FineProbeLabel S T s) (FineProbeLabel S T s) ℂ) ⊗ₖ d.vacuumProj t) =
      (d.vacuumProj t ⊗ₖ (1 : Matrix (FineProbeLabel S T s) (FineProbeLabel S T s) ℂ)) *
        (F'.exchange s t).exchange := by
  have := d.nonempty s
  have := d.nonempty t
  have e1 : F'.shore t = d.F.shore t := by rw [hshore, d.shore]
  have actual : d.vacuumProj t ∈ X.palette.currentCodeMapBank (fun _ : Fin 1 => F'.shore t)
      (fun _ : Fin 1 => F'.shore t) 0 0 (F'.chart t) (F'.chart t) := by
    rw [e1, hchart]
    exact d.vacuumProj_actual t
  have hostFlip : ∀ x : FineProbeLabel S T s → ℂ, (F'.exchange s t).exchange *ᵥ
      (fun p => x p.1 * (fun _ => (1 : ℂ)) p.2) = fun p => (fun _ => (1 : ℂ)) p.1 * x p.2 := by
    intro x
    funext ⟨u, v⟩
    have h := (F'.exchange s t).units.second
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_one, one_mul, ← Finset.sum_mul, h u v]
    simp
  have probeFlip : ∀ y : FineProbeLabel S T t → ℂ, (F'.exchange s t).exchange *ᵥ
      (fun p => (fun _ => (1 : ℂ)) p.1 * y p.2) = fun p => y p.1 * (fun _ => (1 : ℂ)) p.2 := by
    intro y
    funext ⟨u, v⟩
    have h := (F'.exchange s t).units.first
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_one, one_mul]
    calc ∑ a, ∑ b, (F'.exchange s t).exchange (u, v) (a, b) * y b =
          ∑ b, (∑ a, (F'.exchange s t).exchange (u, v) (a, b)) * y b := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ = ∑ b, (if u = b then 1 else 0) * y b := Finset.sum_congr rfl fun b _ => by rw [h u v b]
      _ = y u := by simp
  exact X.palette.commutes_projection_of_placedAnchoredRange (F'.chart t) (F'.chart s)
    (F'.isometry t) (F'.isometry s) (d.vacuumProj t) (d.vacuumProj_hermitian t) (d.vacuumProj_idem t)
    (F'.exchange s t).exchange (F'.exchange s t).iso (fun _ => 1) (fun _ => 1) (d.unit_ne_zero t)
    (d.unit_ne_zero s) (d.vacuumProj_fix t) hostFlip probeFlip actual (F'.wire s)
    ⟨(F'.exchange s t).placement, (F'.exchange s t).scale, (F'.exchange s t).scaleLive, (F'.exchange s t).read⟩
    X.mirror X.conj X.keep X.edge X.left X.right (X.finite _)

end Fine.FineCodeData

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (d : FineCodeData M.X charts.right charts.left)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pDR : CPass O.res V M.DR)

/-- **The vacuum of `D_L` passes the mixed exchange in its slot**: `τ (P_0 ⊗ 1) = (1 ⊗ P_0) τ`. -/
theorem mixed_vacuum_left :
    (M.family.exchange false true).exchange *
        (d.vacuumProj false ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) =
      ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ d.vacuumProj false) *
        (M.family.exchange false true).exchange :=
  d.vacuumProj_family_exchange_passing M.family M.family_shore (M.family_chart_eq d) false true

/-- **The vacuum of `D_R` passes the mixed exchange in its slot**: `τ (1 ⊗ P_0) = (P_0 ⊗ 1) τ`. -/
theorem mixed_vacuum_right :
    (M.family.exchange false true).exchange *
        ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ d.vacuumProj true) =
      (d.vacuumProj true ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
        (M.family.exchange false true).exchange :=
  d.vacuumProj_family_exchange_through M.family M.family_shore (M.family_chart_eq d) false true

/-- **The opened vacuum of the left shore passes the opened mixed exchange in its slot**:
`(F(P_0) ▷ F(D_R)) F(τ) = F(τ) (F(D_R) ◁ F(P_0))`, for a vacuum of `D_L` with the vacuum of the fine strand. -/
theorem shoreTwist_vacLeft (νL : M.leftSide.Vacuum) (hνL : νL.P₀ = d.vacuumProj false) :
    (M.leftSide.vacOpen νL O hV hp pDL ▷ FO O.res hV hp M.DR pDR) ≫ M.shoreTwist O hV hp pDL pDR =
      M.shoreTwist O hV hp pDL pDR ≫ (FO O.res hV hp M.DR pDR ◁ M.leftSide.vacOpen νL O hV hp pDL) :=
  tensorOpened_passing M.mixed_hom νL.hom pDL pDR (passesCarrier_tensor O.res hV hp _ _ pDL pDR)
    (passesCarrier_tensor O.res hV hp _ _ pDR pDL) (by rw [hνL]; exact M.mixed_vacuum_left d)

/-- **The opened vacuum of the mirror shore passes the opened mixed exchange in its slot**:
`(F(D_L) ◁ F(P_0)) F(τ) = F(τ) (F(P_0) ▷ F(D_L))`, for a vacuum of `D_R` with the vacuum of the fine strand. -/
theorem shoreTwist_vacRight (νR : M.rightSide.Vacuum) (hνR : νR.P₀ = d.vacuumProj true) :
    (FO O.res hV hp M.DL pDL ◁ M.rightSide.vacOpen νR O hV hp pDR) ≫ M.shoreTwist O hV hp pDL pDR =
      M.shoreTwist O hV hp pDL pDR ≫ (M.rightSide.vacOpen νR O hV hp pDR ▷ FO O.res hV hp M.DL pDL) :=
  tensorOpened_slotRight O.res hV hp pDL pDR M.mixed_hom νR.hom (by rw [hνR]; exact M.mixed_vacuum_right d)

variable (i i' : Fin (O.n + 2)) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1) (pLv : CPass O.res V M.Lv)
  (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1) (pRv : CPass O.res V M.Rv)

/-- **The cut vacuum of the left shore passes the cut mixed exchange in its slot**: for central splits of `calA` and
`calD` onto the action of a central `e` commuting with both, the cut of the opened vacuum of `D_L` passes the cut of
`shoreTwist` in the slot of `e·calA`. -/
theorem shoreCutTwist_vacLeft (hi : O.sort i = true) (hi' : O.sort i' = false) {e : 𝟙_ _ ⟶ 𝟙_ _}
    (SA : CentralSplit (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA)
    (SD : CentralSplit (M.rightSide.shoreHost O hV hp i' pDR pAL pR1 pRv hi').cA)
    (heA : UnitCommutes e (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA.obj)
    (heD : UnitCommutes e (M.rightSide.shoreHost O hV hp i' pDR pAL pR1 pRv hi').cA.obj)
    (hA : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint SA.j ≫ SA.j =
      unitLeft e (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA.obj)
    (hD : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint SD.j ≫ SD.j =
      unitLeft e (M.rightSide.shoreHost O hV hp i' pDR pAL pR1 pRv hi').cA.obj)
    (νL : M.leftSide.Vacuum) (hνL : νL.P₀ = d.vacuumProj false) :
    (SA.cut (M.leftSide.vacOpen νL O hV hp pDL) ▷ SD.E) ≫ cutTwist SD SA (M.shoreTwist O hV hp pDL pDR) =
      cutTwist SD SA (M.shoreTwist O hV hp pDL pDR) ≫ (SD.E ◁ SA.cut (M.leftSide.vacOpen νL O hV hp pDL)) :=
  cutTwist_passL_positions heA heD hD hA (M.shoreTwist_vacLeft d O hV hp pDL pDR νL hνL)

/-- **The cut vacuum of the mirror shore passes the cut mixed exchange in its slot**: the cut of the opened vacuum of
`D_R` passes the cut of `shoreTwist` in the slot of `e·calD`. -/
theorem shoreCutTwist_vacRight (hi : O.sort i = true) (hi' : O.sort i' = false) {e : 𝟙_ _ ⟶ 𝟙_ _}
    (SA : CentralSplit (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA)
    (SD : CentralSplit (M.rightSide.shoreHost O hV hp i' pDR pAL pR1 pRv hi').cA)
    (heA : UnitCommutes e (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA.obj)
    (heD : UnitCommutes e (M.rightSide.shoreHost O hV hp i' pDR pAL pR1 pRv hi').cA.obj)
    (hA : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint SA.j ≫ SA.j =
      unitLeft e (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA.obj)
    (hD : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint SD.j ≫ SD.j =
      unitLeft e (M.rightSide.shoreHost O hV hp i' pDR pAL pR1 pRv hi').cA.obj)
    (νR : M.rightSide.Vacuum) (hνR : νR.P₀ = d.vacuumProj true) :
    (SA.E ◁ SD.cut (M.rightSide.vacOpen νR O hV hp pDR)) ≫ cutTwist SD SA (M.shoreTwist O hV hp pDL pDR) =
      cutTwist SD SA (M.shoreTwist O hV hp pDL pDR) ≫ (SD.cut (M.rightSide.vacOpen νR O hV hp pDR) ▷ SA.E) :=
  cutTwist_passR_positions heA heD hD hA (M.shoreTwist_vacRight d O hV hp pDL pDR νR hνR)

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
