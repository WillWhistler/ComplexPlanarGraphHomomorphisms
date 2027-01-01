module

public import SymPlGH.Evaluation.Odd.Structure.ShoreActions
public import SymPlGH.Evaluation.Odd.Structure.AlgebraChartL
public import SymPlGH.Evaluation.Odd.Structure.ConjHostRange
public import SymPlGH.Evaluation.Odd.Structure.OuterConjCharts
public import SymPlGH.Evaluation.Odd.Structure.OuterChartUnit
public import SymPlGH.Evaluation.Odd.Structure.OuterChartNatural
public import SymPlGH.Evaluation.Odd.Chains.ShoreCorner

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host data of the corner chart at a shore (Lemma 15.16; Theorem 44.3)

Lemma 15.16 (the host `Z_R = G_L(D_L ⊗ A_R)` with the product and unit of the chart; the chart at `s = -1`; the
conjugate charts), Theorem 44.3 (for `Y` in `{W, Wᵛ}` the product chart, at `s = 1` for `W` and `s = -1` for `Wᵛ`).

Over a side (namespace `ShoreSide`), on a joint opening of its code family, at the position `p` of the own code at a
slot, the inputs of `BimCat.pairPreT_cornerChart` that live on the shore:

* `hostZeta`: the tensor comparison `ζ : F(D) ⊗ F(A) → F(D ⊗ A)`, unitary (`hostZeta_iso`, `hostZeta_coiso`),
  carrying the product of the units to the unit of the S-host (`hostZeta_unit`);
* `shoreConjChart`: **the host chart of the realization through `Wᵛ W`**, `p F(G')` read on `Wᵛ W` through `endR`,
  for a carrier map `G' : D ⊗ A → Wᵛ ⊗ W` natural for the codes, isometric, sending the unit of `D ⊗ A` to `a^(1/2)`
  times the identity: a partial isometry from `pZ` onto the corner `p Wᵛ W p` (the corner lies in the range of the
  opened map when the blocks of `Wᵛ ⊗ W` at the copied point have the trace `|D ⊗ A|`, `conjChartOpen_cornerRange`),
  carrying the unit of the host to `a^(1/2)` times the cut cup (`shoreConjChart_iso`, `shoreConjChart_range`,
  `shoreConjChart_unit`).

At the matrices `M : ShoreMatrices` of the left shore (namespace `OddSupportPair.ShoreMatrices`):

* `conjChart_isometry`, `conjChart_onesCol`: the conjugate chart `G'_L` (the source `conj H`) is an isometry and sends
  the unit of `D_L ⊗ A_R` to `a^(1/2)` times the identity, read in `Vᵛ ⊗ V`; `trace_LvL1`: the blocks of `O_R`
  through `Vᵛ ⊗ V` at its point have the trace `|S| q`;
* `conjChart_hom_of_cyclic`: the conjugate chart is a carrier map from `M.DL ⊗ M.AR` to `M.Lv ⊗ M.L1` (Lemma 15.16,
  `OddSupportPair.outerConjCharts_of_cyclic` at the carriers of `M`);
* `hostZeta`, `conjChartOpen`, `hostObj`, `shoreConjChart`: the host data of the left shore `M.leftSide`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair SymPlGH.TwoSorted
open scoped Kronecker

namespace ShoreSide

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ} (σ : ShoreSide F e pt q) (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W) (pWv : CPass O.res V σ.Wv)

/-! ### The tensor comparison of the host -/

/-- **The tensor comparison of the host** `ζ : F(D) ⊗ F(A) → F(D ⊗ A)`. -/
abbrev hostZeta : (carrierData O.res σ.D hV hp pD).letter ⊗ (carrierData O.res σ.A hV hp pA).letter ⟶
    (carrierData O.res (σ.D.tensor σ.A) hV hp (passesCarrier_tensor O.res hV hp _ _ pD pA)).letter :=
  (carrierTensorIso O.res σ.D σ.A hV hp pD pA (passesCarrier_tensor O.res hV hp _ _ pD pA)).hom

/-- The host comparison `hostZeta` is an isometry. -/
theorem hostZeta_iso : σ.hostZeta O hV hp pD pA ≫ Chains.BimCat.adj (σ.hostZeta O hV hp pD pA) = 𝟙 _ := by
  have hΦ : Chains.BimCat.adj (σ.hostZeta O hV hp pD pA) =
      (carrierTensorIso O.res σ.D σ.A hV hp pD pA (passesCarrier_tensor O.res hV hp _ _ pD pA)).inv := rfl
  rw [hΦ, Iso.hom_inv_id]

/-- The host comparison `hostZeta` is a coisometry. -/
theorem hostZeta_coiso : Chains.BimCat.adj (σ.hostZeta O hV hp pD pA) ≫ σ.hostZeta O hV hp pD pA = 𝟙 _ := by
  have hΦ : Chains.BimCat.adj (σ.hostZeta O hV hp pD pA) =
      (carrierTensorIso O.res σ.D σ.A hV hp pD pA (passesCarrier_tensor O.res hV hp _ _ pD pA)).inv := rfl
  rw [hΦ, Iso.inv_hom_id]

/-- The unit of the host factor `F(A)`. -/
abbrev unitAR : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ (carrierData O.res σ.A hV hp pA).letter :=
  openedUnitOf (passesCarrier_unitC O.res hV hp) σ.A (hom_onesCol σ.A σ.A_rowUnit) pA

/-- **`ζ` carries the product of the units of `calA` and `F(A)` to the unit of the S-host** (Lemma 15.16). -/
theorem hostZeta_unit (hi : O.sort i = e σ.s) :
    (λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫
        ((σ.shoreHost O hV hp i pD pA pW pWv hi).cA.unit ⊗ₘ σ.unitAR O hV hp pA) ≫ σ.hostZeta O hV hp pD pA =
      (σ.shoreHost O hV hp i pD pA pW pWv hi).Z.unit := by
  have hZ := letterUnit_eq_hostUnit (hV := hV) (hp := hp) (hom_onesCol σ.D σ.D_rowUnit)
    (hom_onesCol σ.A σ.A_rowUnit) (σ.hostPasses O hV hp pD pA) σ.host_sdf σ.hostMul_hom
    (hom_onesCol (σ.D.tensor σ.A) σ.host_rowUnit) onesCol_prod_eq_chain
  have hA := letterUnit_eq O.res σ.D coordinateCopy_specialDaggerFrobenius hV hp
    (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic) (hom_onesCol σ.D σ.D_rowUnit) pD
    (passesCarrier_unitC O.res hV hp)
  have key : (λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫
      (openedUnitOf (passesCarrier_unitC O.res hV hp) σ.D (hom_onesCol σ.D σ.D_rowUnit) pD ⊗ₘ
        σ.unitAR O hV hp pA) ≫ σ.hostZeta O hV hp pD pA =
      (σ.shoreHost O hV hp i pD pA pW pWv hi).Z.unit := by
    refine Eq.trans ?_ hZ.symm
    unfold hostUnit
    rw [MonoidalCategory.tensorHom_def]
    simp only [Category.assoc]
  exact (congrArg (fun x => (λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫
    (x ⊗ₘ σ.unitAR O hV hp pA) ≫ σ.hostZeta O hV hp pD pA) hA).trans key

/-! ### The conjugate chart -/

variable {gc : Matrix (Fin q × Fin q) (σ.S × Fin q) ℂ} (hGc : Carrier.Hom (σ.D.tensor σ.A) (σ.Wv.tensor σ.W) gc)

/-- **The opened conjugate chart** `F(G') : F(D ⊗ A) → F(Wᵛ ⊗ W)`. -/
abbrev conjChartOpen :
    (carrierData O.res (σ.D.tensor σ.A) hV hp (passesCarrier_tensor O.res hV hp _ _ pD pA)).letter ⟶
      σ.objvL O hV hp pW pWv :=
  carrierHom O.res hV hp hGc (passesCarrier_tensor O.res hV hp _ _ pD pA)
    (passesCarrier_tensor O.res hV hp _ _ pWv pW)

/-- The opened conjugate chart is an isometry when the chart matrix `gc` is. -/
theorem conjChartOpen_iso (hgi : gcᴴ * gc = 1) :
    σ.conjChartOpen O hV hp pD pA pW pWv hGc ≫ Chains.BimCat.adj (σ.conjChartOpen O hV hp pD pA pW pWv hGc) =
      𝟙 _ :=
  carrierHom_iso_of O.res hV hp σ.Wv σ.W (passesCarrier_tensor O.res hV hp _ _ pWv pW) (σ.D.tensor σ.A) hGc
    (passesCarrier_tensor O.res hV hp _ _ pD pA) hgi

/-- **The corner `p F(Wᵛ ⊗ W) p` lies in the range of the opened conjugate chart** (Lemma 15.16 for `Wᵛ W`), when the
blocks of the own code through `Wᵛ ⊗ W` at its point have the trace `|D ⊗ A|`. -/
theorem conjChartOpen_cornerRange (hgi : gcᴴ * gc = 1)
    (hB : ∀ b, (passageBlock ((σ.Wv.tensor σ.W).pass (e σ.s)) b (pt σ.s)).trace =
      (Fintype.card (σ.S × Fin q) : ℂ)) (hi : O.sort i = e σ.s) :
    unitLeft (σ.posUnit O hV i) (σ.objvL O hV hp pW pWv) ≫ unitRight (σ.posUnit O hV i) (σ.objvL O hV hp pW pWv) ≫
        Chains.BimCat.adj (σ.conjChartOpen O hV hp pD pA pW pWv hGc) ≫ σ.conjChartOpen O hV hp pD pA pW pWv hGc =
      unitLeft (σ.posUnit O hV i) (σ.objvL O hV hp pW pWv) ≫ unitRight (σ.posUnit O hV i) (σ.objvL O hV hp pW pWv) :=
  O.hostChart_cornerRange_of (σ.flips σ.s) σ.host_point hB hGc hgi hV hp
    (passesCarrier_tensor O.res hV hp _ _ pD pA) (passesCarrier_tensor O.res hV hp _ _ pWv pW) i hi
    (σ.pos_central O hV i) (σ.pos_idem O hV i) (σ.pos_star O hV i)

/-- The opened host `F(D ⊗ A)`. -/
abbrev hostObj : BimCat (cornerRefFrobenius hV) :=
  (carrierData O.res (σ.D.tensor σ.A) hV hp (passesCarrier_tensor O.res hV hp _ _ pD pA)).letter

/-- The unit of the opened host: the opened unit column of `D ⊗ A`. -/
abbrev hostUnitZ : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ σ.hostObj O hV hp pD pA :=
  (unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
    carrierHom O.res hV hp (hom_onesCol (σ.D.tensor σ.A) σ.host_rowUnit) (passesCarrier_unitC O.res hV hp)
      (passesCarrier_tensor O.res hV hp _ _ pD pA)

/-- The unit of the S-host algebra of the shore is the host unit `hostUnitZ`. -/
theorem shoreHost_Z_unit (hi : O.sort i = e σ.s) :
    (σ.shoreHost O hV hp i pD pA pW pWv hi).Z.unit = σ.hostUnitZ O hV hp pD pA :=
  letterUnit_eq O.res (σ.D.tensor σ.A) σ.host_sdf hV hp σ.hostMul_hom
    (hom_onesCol (σ.D.tensor σ.A) σ.host_rowUnit) (passesCarrier_tensor O.res hV hp _ _ pD pA)
    (passesCarrier_unitC O.res hV hp)

/-- **The opened conjugate chart carries the unit of the host to `a^(1/2)` times the cup** `ev_W^*` read in
`F(Wᵛ ⊗ W)`. -/
theorem conjChartOpen_unit (hgu : gc * onesCol (σ.S × Fin q) =
      chartUnitScale (Fin q) σ.S • (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ)) :
    σ.hostUnitZ O hV hp pD pA ≫ σ.conjChartOpen O hV hp pD pA pW pWv hGc =
      chartUnitScale (Fin q) σ.S • (Chains.BimCat.adj (σ.objW O hV hp pW).dualEv ≫ σ.endR O hV hp pW pWv) := by
  have hU : gc * onesCol (σ.S × Fin q) =
      chartUnitScale (Fin q) σ.S • (Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ)ᴴ := by
    rw [hgu, conjTranspose_mul, conjTranspose_conjTranspose]
  have hFu : carrierHom O.res hV hp (hom_onesCol (σ.D.tensor σ.A) σ.host_rowUnit) (passesCarrier_unitC O.res hV hp)
        (passesCarrier_tensor O.res hV hp _ _ pD pA) ≫ σ.conjChartOpen O hV hp pD pA pW pWv hGc =
      chartUnitScale (Fin q) σ.S • carrierHom O.res hV hp σ.cap_hom.adjoint
        (passesCarrier_unitC O.res hV hp) (passesCarrier_tensor O.res hV hp _ _ pWv pW) :=
    OpenedCarrierData.openedHom_comp_eq_smul _ _ _ _ hU
  rw [σ.adjDualEv_endR O hV hp pW pWv, Category.assoc, hFu, Linear.comp_smul]

/-- **The host chart of the realization through `Wᵛ W`** (Lemma 15.16, at `s = -1`): the cut by `p`, the
opened conjugate chart and `endR^*`. -/
def shoreConjChart : σ.hostObj O hV hp pD pA ⟶ Chains.BimCat.dualObj (σ.objW O hV hp pW) ⊗ σ.objW O hV hp pW :=
  lact (σ.posUnit O hV i) _ ≫ σ.conjChartOpen O hV hp pD pA pW pWv hGc ≫
    Chains.BimCat.adj (σ.endR O hV hp pW pWv)

/-- The position unit at `i` is idempotent. -/
theorem posUnit_idem : σ.posUnit O hV i ≫ σ.posUnit O hV i = σ.posUnit O hV i :=
  Chains.BimCat.centralUnit_idem _ _ (σ.pos_idem O hV i)

/-- The position unit at `i` is self-adjoint. -/
theorem posUnit_adj : Chains.BimCat.adj (σ.posUnit O hV i) = σ.posUnit O hV i :=
  Chains.BimCat.adj_centralUnit _ _ (σ.pos_star O hV i)

/-- Left action by the position unit is self-adjoint on every bimodule over the corner. -/
theorem adj_lact_posUnit (X : BimCat (cornerRefFrobenius hV)) :
    Chains.BimCat.adj (lact (σ.posUnit O hV i) X) = lact (σ.posUnit O hV i) X := by
  rw [show Chains.BimCat.adj (lact (σ.posUnit O hV i) X) =
    (Chains.BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (lact (σ.posUnit O hV i) X) from rfl,
    ChainData.lact_adjoint']
  exact congrArg (fun z => lact z X) (σ.posUnit_adj O hV i)

/-- The conjugate chart of the shore is a partial isometry whose initial projection is the left
    action of the position. -/
theorem shoreConjChart_iso (hgi : gcᴴ * gc = 1) :
    σ.shoreConjChart O hV hp i pD pA pW pWv hGc ≫
        Chains.BimCat.adj (σ.shoreConjChart O hV hp i pD pA pW pWv hGc) =
      lact (σ.posUnit O hV i) _ := by
  unfold shoreConjChart
  rw [Chains.BimCat.adj_comp_bim', Chains.BimCat.adj_comp_bim', Chains.BimCat.adj_adj_host, σ.adj_lact_posUnit]
  simp only [Category.assoc]
  rw [← Category.assoc (Chains.BimCat.adj (σ.endR O hV hp pW pWv)), σ.endR_coiso, Category.id_comp,
    ← Category.assoc (σ.conjChartOpen O hV hp pD pA pW pWv hGc), σ.conjChartOpen_iso O hV hp pD pA pW pWv hGc hgi,
    Category.id_comp, lact_comp, σ.posUnit_idem]

/-- The range of the conjugate chart of the shore, under the block trace condition. -/
theorem shoreConjChart_range (hgi : gcᴴ * gc = 1)
    (hB : ∀ b, (passageBlock ((σ.Wv.tensor σ.W).pass (e σ.s)) b (pt σ.s)).trace =
      (Fintype.card (σ.S × Fin q) : ℂ)) (hi : O.sort i = e σ.s) :
    Chains.BimCat.adj (σ.shoreConjChart O hV hp i pD pA pW pWv hGc) ≫
        σ.shoreConjChart O hV hp i pD pA pW pWv hGc =
      lact (σ.posUnit O hV i) _ ≫ ract (σ.posUnit O hV i) _ := by
  have hpZ : UnitCommutes (σ.posUnit O hV i) (σ.hostObj O hV hp pD pA) :=
    (σ.shoreHost O hV hp i pD pA pW pWv hi).hpZ
  have hZc : lact (σ.posUnit O hV i) (σ.hostObj O hV hp pD pA) =
      cut2 (σ.posUnit O hV i) (σ.posUnit O hV i) _ := by
    unfold cut2
    rw [← lact_eq_ract_of hpZ, lact_comp, σ.posUnit_idem]
  have hcr : cut2 (σ.posUnit O hV i) (σ.posUnit O hV i) (σ.objvL O hV hp pW pWv) ≫
      Chains.BimCat.adj (σ.conjChartOpen O hV hp pD pA pW pWv hGc) ≫ σ.conjChartOpen O hV hp pD pA pW pWv hGc =
      cut2 (σ.posUnit O hV i) (σ.posUnit O hV i) (σ.objvL O hV hp pW pWv) := by
    unfold cut2
    rw [Category.assoc]
    exact σ.conjChartOpen_cornerRange O hV hp i pD pA pW pWv hGc hgi hB hi
  have hn1 := (cut2_natural (σ.posUnit O hV i) (σ.posUnit O hV i)
    (Chains.BimCat.adj (σ.conjChartOpen O hV hp pD pA pW pWv hGc))).symm
  have hn2 := (cut2_natural (σ.posUnit O hV i) (σ.posUnit O hV i) (σ.endR O hV hp pW pWv)).symm
  show _ = cut2 (σ.posUnit O hV i) (σ.posUnit O hV i) _
  unfold shoreConjChart
  rw [Chains.BimCat.adj_comp_bim', Chains.BimCat.adj_comp_bim', Chains.BimCat.adj_adj_host, σ.adj_lact_posUnit]
  simp only [Category.assoc]
  rw [← Category.assoc (lact (σ.posUnit O hV i) _) (lact (σ.posUnit O hV i) _), lact_comp, σ.posUnit_idem, hZc,
    reassoc_of% hn1, reassoc_of% hcr, reassoc_of% hn2, σ.endR_iso, Category.comp_id]

/-- **The host chart of `Wᵛ W` carries the unit of the host to `a^(1/2)` times the cut cup** `ev_W^*`. -/
theorem shoreConjChart_unit (hgu : gc * onesCol (σ.S × Fin q) =
      chartUnitScale (Fin q) σ.S • (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ)) :
    σ.hostUnitZ O hV hp pD pA ≫ σ.shoreConjChart O hV hp i pD pA pW pWv hGc =
      chartUnitScale (Fin q) σ.S • (Chains.BimCat.adj (σ.objW O hV hp pW).dualEv ≫
        lact (σ.posUnit O hV i) _ ≫ ract (σ.posUnit O hV i) _) := by
  have hcut : Chains.BimCat.adj (σ.objW O hV hp pW).dualEv ≫
      lact (σ.posUnit O hV i) (Chains.BimCat.dualObj (σ.objW O hV hp pW) ⊗ σ.objW O hV hp pW) ≫
      ract (σ.posUnit O hV i) (Chains.BimCat.dualObj (σ.objW O hV hp pW) ⊗ σ.objW O hV hp pW) =
      σ.posUnit O hV i ≫ Chains.BimCat.adj (σ.objW O hV hp pW).dualEv := by
    rw [← Category.assoc, comp_lact_of_unit, Category.assoc, comp_ract_of_unit, ← Category.assoc,
      σ.posUnit_idem]
  have hu := σ.conjChartOpen_unit O hV hp pD pA pW pWv hGc hgu
  have hi' := σ.endR_iso O hV hp pW pWv
  unfold shoreConjChart
  rw [hcut]
  calc σ.hostUnitZ O hV hp pD pA ≫ lact (σ.posUnit O hV i) (σ.hostObj O hV hp pD pA) ≫
        σ.conjChartOpen O hV hp pD pA pW pWv hGc ≫ Chains.BimCat.adj (σ.endR O hV hp pW pWv)
      = σ.posUnit O hV i ≫ (σ.hostUnitZ O hV hp pD pA ≫ σ.conjChartOpen O hV hp pD pA pW pWv hGc) ≫
          Chains.BimCat.adj (σ.endR O hV hp pW pWv) := by
        rw [← Category.assoc, comp_lact_of_unit]
        simp only [Category.assoc]
    _ = σ.posUnit O hV i ≫ (chartUnitScale (Fin q) σ.S •
          (Chains.BimCat.adj (σ.objW O hV hp pW).dualEv ≫ σ.endR O hV hp pW pWv)) ≫
          Chains.BimCat.adj (σ.endR O hV hp pW pWv) := by rw [hu]
    _ = chartUnitScale (Fin q) σ.S •
          (σ.posUnit O hV i ≫ Chains.BimCat.adj (σ.objW O hV hp pW).dualEv) := by
        simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, hi', Category.comp_id]

end ShoreSide

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv)

/-! ### The tensor comparison of the host at the left shore -/

/-- **The tensor comparison of the host** `ζ : F(D_L) ⊗ F(A_R) → F(D_L ⊗ A_R)`. -/
abbrev hostZeta : (carrierData O.res M.DL hV hp pDL).letter ⊗ (carrierData O.res M.AR hV hp pAR).letter ⟶
    (carrierData O.res (M.DL.tensor M.AR) hV hp (passesCarrier_tensor O.res hV hp _ _ pDL pAR)).letter :=
  M.leftSide.hostZeta O hV hp pDL pAR

/-! ### The conjugate chart at the left shore -/

include M in
/-- **The conjugate chart is an isometry.** -/
theorem conjChart_isometry :
    (outerChartL ((core D.presentation).map star) (fineIncidence charts.right))ᴴ *
      outerChartL ((core D.presentation).map star) (fineIncidence charts.right) = 1 := by
  have h := congrArg (Matrix.map · star) M.chart_iso
  simp only [starMap_mul, starMap_conjTranspose] at h
  rw [outerChartL_map_star _ _ (fineIncidence_real charts.right)] at h
  rw [h]
  ext a b
  simp [Matrix.one_apply]

include M in
/-- **The conjugate chart sends the unit of `D_L ⊗ A_R` to `a^(1/2)` times the identity**, read in `Vᵛ ⊗ V`. -/
theorem conjChart_onesCol :
    outerChartL ((core D.presentation).map star) (fineIncidence charts.right) * onesCol (pair.rightSupport × Fin q) =
      chartUnitScale (Fin q) pair.rightSupport • (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ) := by
  have h := congrArg (Matrix.map · star) (outerChartL_mul_onesCol charts.right M.hadamard)
  simp only [starMap_mul] at h
  rw [outerChartL_map_star _ _ (fineIncidence_real charts.right)] at h
  have hones : (onesCol (pair.rightSupport × Fin q)).map star = onesCol (pair.rightSupport × Fin q) := by
    ext a b
    simp [onesCol]
  rw [hones] at h
  rw [h]
  ext ⟨a, b⟩ ⟨⟩
  have hc : star (chartUnitScale (Fin q) pair.rightSupport) = chartUnitScale (Fin q) pair.rightSupport := by
    rw [chartUnitScale_eq charts.right, Complex.star_def, Complex.conj_ofReal]
  have he := copy_mul_onesRowAdj (V := Fin q) a b
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, star_mul', hc, he]
  split_ifs <;> simp

/-- **The counts of `Vᵛ ⊗ V` at the copied point of `O_R`**: its blocks there have the trace `|S| q`. -/
theorem trace_LvL1 (b : (outerCodeFamily _ _ M.hL M.hR).X true) :
    (passageBlock ((M.Lv.tensor M.L1).pass true) b charts.right.referenceClass).trace =
      (Fintype.card (pair.rightSupport × Fin q) : ℂ) := by
  have h : (passageBlock ((M.Lv.tensor M.L1).pass true) b charts.right.referenceClass).trace =
      (pair.rightSupport.card : ℂ) * Fintype.card (Fin q) := by
    rw [CodeFamily.Carrier.tensor_pass, M.L1_true, M.Lv_true]
    exact charts.rightForm.trace_mateTensor_block M.hadamard C.entryPositive
      (pair.outerChargedPassage_dualLaws C finite charts).2.2.1 b _
  exact h.trans (by simp [Fintype.card_prod, Fintype.card_coe])

variable (hGc : Carrier.Hom (M.DL.tensor M.AR) (M.Lv.tensor M.L1)
  (outerChartL ((core D.presentation).map star) (fineIncidence charts.right)))

/-- **The opened conjugate chart** `F(G'_L) : F(D_L ⊗ A_R) → F(Vᵛ ⊗ V)`. -/
abbrev conjChartOpen :
    (carrierData O.res (M.DL.tensor M.AR) hV hp (passesCarrier_tensor O.res hV hp _ _ pDL pAR)).letter ⟶
      M.objvL O hV hp pL1 pLv :=
  M.leftSide.conjChartOpen O hV hp pDL pAR pL1 pLv hGc

/-- The opened host `F(D_L ⊗ A_R)`. -/
abbrev hostObj : BimCat (cornerRefFrobenius hV) :=
  M.leftSide.hostObj O hV hp pDL pAR

/-- **The host chart of the realization through `Wᵛ W`** (Lemma 15.16, at `s = -1`): the cut by `p`, the
opened conjugate chart and `endR^*`. -/
abbrev shoreConjChart : M.hostObj O hV hp pDL pAR ⟶ Chains.BimCat.dualObj (M.objW O hV hp pL1) ⊗ M.objW O hV hp pL1 :=
  M.leftSide.shoreConjChart O hV hp i pDL pAR pL1 pLv hGc

include M in
/-- **The conjugate chart is a carrier map of `M`** (Lemma 15.16): `G'_L : D_L ⊗ A_R → Vᵛ ⊗ V` is
natural for both outer codes, from `OddSupportPair.outerConjCharts_of_cyclic` at the carriers of `M`, which are
determined by their passages. -/
theorem conjChart_hom_of_cyclic (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n) :
    Carrier.Hom (M.DL.tensor M.AR) (M.Lv.tensor M.L1)
      (outerChartL ((core D.presentation).map star) (fineIncidence charts.right)) := by
  obtain ⟨hL', hR', DL', AR', L1', Lv', R1', Rv', dlt, dlf, -, -, art, arf, l1t, l1f, lvt, lvf, -, -, -, -, hGc,
    -⟩ := pair.outerConjCharts_of_cyclic C finite charts conj keep roots
  have e1 : M.DL = DL' := Carrier.ext_pass (funext fun s => by
    cases s
    · exact M.DL_false.trans dlf.symm
    · exact M.DL_true.trans dlt.symm)
  have e2 : M.AR = AR' := Carrier.ext_pass (funext fun s => by
    cases s
    · exact M.AR_false.trans arf.symm
    · exact M.AR_true.trans art.symm)
  have e3 : M.L1 = L1' := Carrier.ext_pass (funext fun s => by
    cases s
    · exact M.L1_false.trans l1f.symm
    · exact M.L1_true.trans l1t.symm)
  have e4 : M.Lv = Lv' := Carrier.ext_pass (funext fun s => by
    cases s
    · exact M.Lv_false.trans lvf.symm
    · exact M.Lv_true.trans lvt.symm)
  subst e1 e2 e3 e4
  exact hGc

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
