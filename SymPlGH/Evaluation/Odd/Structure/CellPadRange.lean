module

public import SymPlGH.Evaluation.Odd.Structure.CellPadChart
public import SymPlGH.Evaluation.Odd.Structure.CellPairChartR1
public import SymPlGH.Evaluation.Odd.Structure.ShorePairAt
public import SymPlGH.Evaluation.Odd.Structure.ShoreSideSquares
public import SymPlGH.Evaluation.Odd.Chains.ChartRangeTrace
public import SymPlGH.Evaluation.Odd.Chains.BalancedTrace
public import SymPlGH.Evaluation.Odd.Chains.CutGram

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chart of the fine host is onto the double cut of the pad at a cell (Lemma 15.16)

Lemma 15.16 (`G` is an algebra isomorphism from the fine host `C := D_R ⊗ D_L` onto `Z`; in every simple block
of `E_A` the projection `e` has rank `m`; `C := S Sᵛ = e F_A(V) F_A(V)ᵛ e` is the fine host `C_0`).

* `BimCat.comp_of_comp_adj_eq`: a map `χ` with `χ χ^* = p` for a projection `p` is fixed by `p`;
* `cellFine_cellPos_trace`: the trace of the action of the position `e` of the cell on the opened fine host
  `F(D_R) ⊗ F(D_L)` is `|T| |S| τ(e)`;
* `cellPad_card`: the dimension of the double cut `S Sᵛ` of the pad `S = eW` is `|T| |S| τ(e)`: the right trace of
  `S` is `(|T| |S| / q) τ` and its dimension `q τ(e)`;
* `cellPadChart_range`: **the chart of the fine host on the pad is onto the double cut**: `χ^* χ = 1`, from
  `χ χ^* = l(e)` (`cellPadChart_iso`) and the equality of the two traces (`chart_range_of_iso_trace`);
* `cellPadChart_fixed`: the action of `e` on the fine host fixes the chart: `l(e) χ = χ`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

namespace Chains.BimCat

open scoped ComplexOrder

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **A map whose initial projection is `p` is fixed by `p`.** -/
theorem comp_of_comp_adj_eq {X Y : BimCat F} (χ : X ⟶ Y) {p : X ⟶ X} (hpa : adj p = p) (hpp : p ≫ p = p)
    (h : χ ≫ adj χ = p) : p ≫ χ = χ := by
  apply mat_injective
  have hA : (mat χ)ᴴ * mat χ = mat p := by
    have e := congrArg mat h
    simpa only [mat_comp, mat_adj] using e
  have hP : (mat p)ᴴ = mat p := by
    have e := congrArg mat hpa
    simpa only [mat_adj] using e
  have hPP : mat p * mat p = mat p := by
    have e := congrArg mat hpp
    simpa only [mat_comp] using e
  rw [mat_comp]
  set A := mat χ
  set Q := mat p
  have hD : (A - A * Q)ᴴ * (A - A * Q) = 0 := by
    rw [conjTranspose_sub, conjTranspose_mul, hP, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.mul_assoc Q Aᴴ A, hA, hPP, ← Matrix.mul_assoc Aᴴ A Q, hA, hPP, Matrix.mul_assoc Q Aᴴ (A * Q),
      ← Matrix.mul_assoc Aᴴ A Q, hA, hPP, hPP]
    abel
  have h0 := conjTranspose_mul_self_eq_zero.mp hD
  exact (sub_eq_zero.mp h0).symm

/-- **The trace of the action of a central projection on a balanced product** with a second factor of left trace
`a τ` is `a` times its trace on the first factor. -/
theorem trace_unitLeft_tensor (z : K) (hz : ∀ b, z * b = b * z) (X N : BimCat F) {a : ℂ}
    (hN : ∀ x, (N.bim.left x).trace = a * F.τ x) :
    (mat (unitLeft (centralUnit (F := F) z hz) (X ⊗ N))).trace = a * (X.bim.left z).trace := by
  have ht : unitLeft (centralUnit (F := F) z hz) (X ⊗ N) = unitLeft (centralUnit (F := F) z hz) X ▷ N :=
    SymPlGH.Decision.Spaces.Pair.lact_tensor _ _ _
  have hN' : ∀ x, (N.bim.left x).trace = a * F.τ (1 * x) := fun x => by rw [one_mul]; exact hN x
  rw [ht, trace_whiskerRight _ _ hN', mat_unitLeft, MulOpposite.op_one, map_one, Matrix.mul_one]

/-- **The dimension of the double cut of a cut wire**: for `S = zW` with right trace `m τ`,
`dim (S Sᵛ) = m Tr_W l(z)`. -/
theorem card_cutPad (z : K) (hz : ∀ a, z * a = a * z) (W : BimCat F) (hidem : z * z = z) (hstar : star z = z)
    {m : ℂ} (hr : ∀ k, ((cutObj z hz W hidem hstar).bim.right (op k)).trace = m * F.τ k) :
    (Fintype.card (cutObj z hz W hidem hstar ⊗ dualObj (cutObj z hz W hidem hstar)).bim.ι : ℂ) =
      m * (W.bim.left z).trace := by
  have h0 : ∀ X : BimCat F, Fintype.card (dualObj X).bim.ι = Fintype.card X.bim.ι := fun _ => rfl
  have h1 := card_dual_tensor (cutObj z hz W hidem hstar) (dualObj (cutObj z hz W hidem hstar)) hr
  have h2 := card_cutObj z hz W hidem hstar
  rw [h0, h0] at h1
  rw [h1, h2]

/-- **A chart with initial projection `p` is onto its target when the traces agree**: `χ χ^* = p`,
`Tr p = dim E` give `χ^* χ = 1`. -/
theorem adj_comp_eq_id_of_trace {H E : BimCat F} (χ : H ⟶ E) {p : H ⟶ H} (hpa : adj p = p) (hpp : p ≫ p = p)
    (h : χ ≫ adj χ = p) (htr : (mat p).trace = Fintype.card E.bim.ι) : adj χ ≫ χ = 𝟙 E := by
  have hiso : χ ≫ (bimMonoidalDagger (F := F)).adjoint χ = ((1 : ℝ) : ℂ) • p := by
    rw [Complex.ofReal_one, one_smul]; exact h
  have htr' : matTrace E ((bimMonoidalDagger (F := F)).adjoint χ ≫ χ) = ((1 : ℝ) : ℂ) * matTrace E (𝟙 E) := by
    rw [matTrace_cyclic, hiso, Complex.ofReal_one, one_smul, one_mul, matTrace_apply, matTrace_apply, mat_id,
      Matrix.trace_one, htr]
  have hr := Chains.chart_range_of_iso_trace (matTrace E) (fun f hf => matTrace_faithful f hf) one_pos hiso
    (comp_of_comp_adj_eq χ hpa hpp h) ((bimMonoidalDagger (F := F)).adjoint_id _) (Category.id_comp _)
    (Category.comp_id _) htr'
  rw [Complex.ofReal_one, one_smul] at hr
  exact hr

end Chains.BimCat

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pDR : CPass O.res V M.DR) (pAL : CPass O.res V M.AL)
  (pR1 : CPass O.res V M.R1) (pRv : CPass O.res V M.Rv) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))
  (pLv : CPass O.res V M.Lv)

/-- **The trace of the position of the cell on the opened fine host** is `|T| |S| τ(e)`. -/
theorem cellFine_cellPos_trace :
    (Chains.BimCat.mat (unitLeft (Chains.BimCat.centralUnit (M.cellPos O hV c) (M.cellPos_central O hV c))
      (FO O.res hV hp M.DR pDR ⊗ FO O.res hV hp M.DL pDL))).trace =
      (Fintype.card (carrierData O.res M.DL hV hp pDL).Y : ℂ) * Fintype.card (carrierData O.res M.DR hV hp pDR).Y *
        (cornerRefFrobenius hV).τ (M.cellPos O hV c) := by
  have h := Chains.BimCat.trace_unitLeft_tensor (M.cellPos O hV c) (M.cellPos_central O hV c)
    (FO O.res hV hp M.DR pDR) (FO O.res hV hp M.DL pDL) (carrierData O.res M.DL hV hp pDL).trace_letter_left
  have h2 := (carrierData O.res M.DR hV hp pDR).trace_letter_left (M.cellPos O hV c)
  rw [h, h2, mul_assoc]

/-- **The dimension of the double cut of the pad of the cell** is `|T| |S| τ(e)`. -/
theorem cellPad_card :
    (Fintype.card (Chains.BimCat.cutObj (M.cellPos O hV c) (M.cellPos_central O hV c)
      (carrierData O.res M.L1 hV hp pL1).letter (M.cellPos_mul_self O hV c) (M.cellPos_star O hV c) ⊗
      Chains.BimCat.dualObj (Chains.BimCat.cutObj (M.cellPos O hV c) (M.cellPos_central O hV c)
        (carrierData O.res M.L1 hV hp pL1).letter (M.cellPos_mul_self O hV c) (M.cellPos_star O hV c))).bim.ι :
        ℂ) =
      (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (cornerRefFrobenius hV).τ (M.cellPos O hV c) := by
  have hr : ∀ k : cornerAlg hV, ((Chains.BimCat.cutObj (M.cellPos O hV c) (M.cellPos_central O hV c)
      (carrierData O.res M.L1 hV hp pL1).letter (M.cellPos_mul_self O hV c) (M.cellPos_star O hV c)).bim.right
        (op k)).trace =
      ((pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹) * (cornerRefFrobenius hV).τ k := fun k =>
    (Chains.BimCat.trace_cutObj_right _ _ _ _ _ k).trans (M.toPair.trace_wire_cell O hV hp (by exact pL1) c k)
  have h1 := Chains.BimCat.card_cutPad _ _ _ _ _ hr
  have hY : Fintype.card (carrierData O.res M.L1 hV hp pL1).Y = q := Fintype.card_fin q
  have h3 : ((carrierData O.res M.L1 hV hp pL1).letter.bim.left (M.cellPos O hV c)).trace =
      (q : ℂ) * (cornerRefFrobenius hV).τ (M.cellPos O hV c) := by
    have e := (carrierData O.res M.L1 hV hp pL1).trace_letter_left (M.cellPos O hV c)
    rw [hY] at e
    exact e
  have hq : (q : ℂ) ≠ 0 := by
    obtain ⟨x⟩ := (inferInstance : Nonempty pair.rightSupport)
    exact Nat.cast_ne_zero.mpr (Fin.pos x.1).ne'
  refine h1.trans ?_
  rw [h3]
  field_simp

/-- The product of the fine coordinate counts of the two corners is `|S_R| |S_L|`. -/
theorem cellFine_card :
    (Fintype.card (carrierData O.res M.DL hV hp pDL).Y : ℂ) * Fintype.card (carrierData O.res M.DR hV hp pDR).Y =
      (pair.rightSupport.card : ℂ) * pair.leftSupport.card := by
  have h1 : Fintype.card (carrierData O.res M.DL hV hp pDL).Y = pair.rightSupport.card := Fintype.card_coe _
  have h2 : Fintype.card (carrierData O.res M.DR hV hp pDR).Y = pair.leftSupport.card := Fintype.card_coe _
  rw [h1, h2]

/-- The action of the position of the cell is self-adjoint. -/
theorem cellPos_unitLeft_adj (X : Chains.BimCat (cornerRefFrobenius hV)) :
    Chains.BimCat.adj (unitLeft (Chains.BimCat.centralUnit (M.cellPos O hV c) (M.cellPos_central O hV c)) X) =
      unitLeft (Chains.BimCat.centralUnit (M.cellPos O hV c) (M.cellPos_central O hV c)) X := by
  apply Chains.BimCat.mat_injective
  rw [Chains.BimCat.mat_adj, Chains.BimCat.mat_unitLeft, ← X.bim.left_star, M.cellPos_star O hV c]

include pLv in
/-- **The action of the position of the cell on the fine host fixes the chart on the pad.** -/
theorem cellPadChart_fixed :
    unitLeft (Chains.BimCat.centralUnit (M.cellPos O hV c) (M.cellPos_central O hV c))
        (FO O.res hV hp M.DR pDR ⊗ FO O.res hV hp M.DL pDL) ≫
      M.cellPadChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 c = M.cellPadChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 c :=
  Chains.BimCat.comp_of_comp_adj_eq _
    (M.cellPos_unitLeft_adj O hV c _)
    (unitLeft_idem' (Chains.BimCat.centralUnit_idem _ _ (M.cellPos_mul_self O hV c)) _)
    (M.cellPadChart_iso O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv)

include pLv in
/-- **The chart of the fine host on the pad of the cell is onto the double cut** (Lemma 15.16):
`χ^* χ = 1` on `S Sᵛ`. -/
theorem cellPadChart_range :
    Chains.BimCat.adj (M.cellPadChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 c) ≫
      M.cellPadChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 c = 𝟙 _ := by
  have htr := ((M.cellFine_cellPos_trace O hV hp pDL pDR c).trans
    (congrArg (· * (cornerRefFrobenius hV).τ (M.cellPos O hV c)) (M.cellFine_card O hV hp pDL pDR))).trans
    (M.cellPad_card O hV hp pL1 c).symm
  exact Chains.BimCat.adj_comp_eq_id_of_trace _ (M.cellPos_unitLeft_adj O hV c _)
    (unitLeft_idem' (Chains.BimCat.centralUnit_idem _ _ (M.cellPos_mul_self O hV c)) _)
    (M.cellPadChart_iso O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv) htr

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
