module

public import SymPlGH.Paper.Section15NumberingRealisable
public import SymPlGH.Paper.Section15PiecesPrintedFamily
public import SymPlGH.Paper.Section15BundlesLabelsActActual
public import SymPlGH.Paper.Section15Lemma1572AdjoinedProjectionRealisable
public import SymPlGH.Evaluation.Odd.Record.FrobFrameCups
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Paper.Section15PiecesActionNatural
public import SymPlGH.Paper.Section15PiecesChart1572
public import SymPlGH.Paper.Section15PiecesClose
public import SymPlGH.Evaluation.Odd.Record.FullPowerRep
public import SymPlGH.Paper.Section15BundlesLegTensorRealisable
public import SymPlGH.Paper.Section15BundlesPaidPasses

/-!
# The projections of the labels of `J` are realisable, built with lists

At the family of Lemma 15.67(a) with one numbering `𝒩` adjoined, the projection `Θ_x` of a numbered label `x` of the
bundle of `J` on `𝒩 ⊗ Vᵛ V` is realisable in the sense of Lemma 13.restriction: it is
the restriction `(p ⊗ 1) F` of a realisable map `F` of the full lists beside the doubled wire that commutes with
`p ⊗ 1` and with both actions of the list algebra.

* `FrobCodeFamily.Coords.listOpenedProj`: the opened projection built with lists, `Θ′_x = Σ_h (β′_h)^* ⊗ ρ_h` with the
  slices of the full merge `β′_x = m(I ⊗ γ_x)`; `FrameResolution.openedProj_eq_restrict`:
  `(ι ⊗ 1) Θ_x (ι ⊗ 1)^* = (p ⊗ 1) Θ′_x`;
* `fullRepOp_realisable`: the left and right averages of a realisable map are realisable;
* `labelAction_realisable`, `listLabelProj_realisable`: the action `υ` of the bundle on the doubled wire, and `Θ′_x`,
  are realisable;
* `bundleString_realisable`, `doubledPass_realisable`, `framePass_doubled_realisable`: the passage of a bundle through a
  string of legs, of every code through the doubled wire, and of the frame word through the doubled wire, are
  realisable;
* `labelProj_realisable`, `pieceProj_realisable`: **the projection of a label is realisable** on `𝒩 ⊗ Vᵛ V`, by the
  bimodule extension `L(R(Θ′_x))`; `carriedLabelProj_realisable`, `carriedPieceProj_realisable`: carried to
  `Vᵛ V ⊗ 𝒩` by the passage.

Paper: Lemma 15.17(a); Lemma 15.68; Lemma 15.69; Lemma 15.57; Lemma 13.19; Lemma 13.restriction.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart orderedProductChart_isometry)
open scoped Matrix Kronecker ComplexOrder
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid


/-! ### The opened projection of a place, built with lists -/

end SymPlGH.Paper.Section15Steps

namespace SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords

open Matrix
open SymPlGH.Paper.Section15Steps (coordRelabel coordRelabel_apply)
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (C : F.Coords)

/-- **The merge of a place before the regular projection** (Lemma 13.19, `β_x = m(I ⊗ γ_x)` in the full frame). -/
def fullMerge (s : σ) (x : C.X s) : Matrix C.frameCode.H (C.frameCode.H × (F.code s).H) ℂ :=
  C.fullMul * ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ C.gmatFull s x)

/-- The merge is the regular projection of the full merge. -/
theorem merge_eq_P_mul_fullMerge (s : σ) (x : C.X s) : C.merge s x = C.frameCode.P * C.fullMerge s x := by
  rw [C.merge_eq, C.m_eq_P_mul_fullMul, C.gmat_eq_P_mul_gmatFull, fullMerge, Matrix.mul_assoc,
    show (1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ (C.frameCode.P * C.gmatFull s x) =
      ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ C.frameCode.P) *
        ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ C.gmatFull s x) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc C.fullMul, C.fullMul_mul_one_kronecker_P, Matrix.mul_assoc, ← Matrix.mul_assoc C.frameCode.P,
    C.frameCode.idem]

/-- The regular projection on the input of the full merge is the regular projection on its output. -/
theorem fullMerge_mul_P_kron (s : σ) (x : C.X s) :
    C.fullMerge s x * (C.frameCode.P ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) =
      C.frameCode.P * C.fullMerge s x := by
  rw [fullMerge, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    show C.frameCode.P ⊗ₖ C.gmatFull s x = (C.frameCode.P ⊗ₖ (1 : Matrix C.frameCode.H C.frameCode.H ℂ)) *
      ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ C.gmatFull s x) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
    ← Matrix.mul_assoc, C.fullMul_mul_P_kronecker_one, Matrix.mul_assoc]

/-- The slice of a map of `X × H` at a point of `H`. -/
def mergeSlice {X Z H : Type} (B : Matrix Z (X × H) ℂ) (h : H) : Matrix Z X ℂ := B.submatrix id fun c => (c, h)

theorem mergeSlice_mul_left {X Z Z' H : Type} [Fintype Z] (A : Matrix Z' Z ℂ) (B : Matrix Z (X × H) ℂ) (h : H) :
    mergeSlice (A * B) h = A * mergeSlice B h := by
  ext a b
  simp [mergeSlice, Matrix.mul_apply]

theorem mergeSlice_mul_kron {X Z H : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
    (B : Matrix Z (X × H) ℂ) (Q : Matrix X X ℂ) (h : H) :
    mergeSlice (B * (Q ⊗ₖ (1 : Matrix H H ℂ))) h = mergeSlice B h * Q := by
  ext a b
  simp only [mergeSlice, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, id, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The opened projection of a place built with lists** (Lemma 13.restriction): `Σ_h (β′_h)^* ⊗ ρ_h` with the
slices `β′_h` of the full merge of the place. -/
def listOpenedProj {Y : Type} [Fintype Y] [DecidableEq Y] (s : σ) (ρ : Matrix Y ((F.code s).H × Y) ℂ) (x : C.X s) :
    Matrix (C.frameCode.H × Y) (C.frameCode.H × Y) ℂ :=
  ∑ h, (mergeSlice (C.fullMerge s x) h)ᴴ ⊗ₖ placeSlice ρ h

variable {C} {k : ℕ} (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The slot reader is the slice of the merge read in the coordinates of the resolution. -/
theorem FrameResolution.z_eq_slice (s : σ) (h : (F.code s).H) (x : C.X s) :
    R.z s h x = R.ιᴴ * mergeSlice (C.merge s x) h * R.ι := by
  ext a b
  simp only [FrameResolution.z, Matrix.of_apply, mergeSlice, Matrix.mul_apply, Matrix.submatrix_apply, id,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]

/-- The slot reader brought back to the frame is the slice of the full merge on the regular part. -/
theorem FrameResolution.ι_z_conj (s : σ) (h : (F.code s).H) (x : C.X s) :
    R.ι * (R.z s h x)ᴴ * R.ιᴴ = C.frameCode.P * (mergeSlice (C.fullMerge s x) h)ᴴ := by
  have h1 : mergeSlice (C.merge s x) h = mergeSlice (C.fullMerge s x) h * C.frameCode.P := by
    rw [C.merge_eq_P_mul_fullMerge, ← fullMerge_mul_P_kron, mergeSlice_mul_kron]
  have h2 : C.frameCode.P * mergeSlice (C.merge s x) h = mergeSlice (C.merge s x) h := by
    rw [← mergeSlice_mul_left, C.P_mul_merge]
  calc R.ι * (R.z s h x)ᴴ * R.ιᴴ = (R.ι * R.z s h x * R.ιᴴ)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (C.frameCode.P * mergeSlice (C.merge s x) h * C.frameCode.P)ᴴ := by
        rw [R.z_eq_slice, ← R.range]
        simp only [Matrix.mul_assoc]
    _ = (mergeSlice (C.fullMerge s x) h * C.frameCode.P)ᴴ := by
        rw [h2, h1, Matrix.mul_assoc, C.frameCode.idem]
    _ = C.frameCode.P * (mergeSlice (C.fullMerge s x) h)ᴴ := by
        rw [Matrix.conjTranspose_mul, C.frameCode.adj]

/-- **The opened projection is the restriction of the one built with lists** (Lemma 13.restriction):
`(ι ⊗ 1) Θ_x (ι ⊗ 1)^* = (p ⊗ 1) Θ′_x`. -/
theorem FrameResolution.openedProj_eq_restrict (s : σ) (ρ : Matrix Y ((F.code s).H × Y) ℂ) (x : C.X s) :
    (R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) * R.openedProj s ρ x * (R.ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ =
      ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * C.listOpenedProj s ρ x := by
  unfold FrameResolution.openedProj listOpenedProj
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, R.ι_z_conj, R.range, Matrix.mul_one]

/-- **The opened projection built with lists commutes with the regular projection.** -/
theorem listOpenedProj_comm (s : σ) (ρ : Matrix Y ((F.code s).H × Y) ℂ) (x : C.X s) :
    C.listOpenedProj s ρ x * (C.frameCode.P ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (C.frameCode.P ⊗ₖ (1 : Matrix Y Y ℂ)) * C.listOpenedProj s ρ x := by
  unfold listOpenedProj
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  congr 1
  have h1 : mergeSlice (C.fullMerge s x) h * C.frameCode.P = C.frameCode.P * mergeSlice (C.fullMerge s x) h := by
    rw [← mergeSlice_mul_kron, fullMerge_mul_P_kron, mergeSlice_mul_left]
  calc (mergeSlice (C.fullMerge s x) h)ᴴ * C.frameCode.P
      = (C.frameCode.P * mergeSlice (C.fullMerge s x) h)ᴴ := by rw [Matrix.conjTranspose_mul, C.frameCode.adj]
    _ = (mergeSlice (C.fullMerge s x) h * C.frameCode.P)ᴴ := by rw [h1]
    _ = C.frameCode.P * (mergeSlice (C.fullMerge s x) h)ᴴ := by rw [Matrix.conjTranspose_mul, C.frameCode.adj]

/-- **The opened projection built with lists is the action after the adjoint full merge**:
`Θ′_x = (1 ⊗ ρ) α ((β′_x)^* ⊗ 1)`, `α` the regrouping. -/
theorem listOpenedProj_eq_comp (s : σ) (ρ : Matrix Y ((F.code s).H × Y) ℂ) (x : C.X s) :
    C.listOpenedProj s ρ x = ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ ρ) *
      coordRelabel (Equiv.prodAssoc C.frameCode.H (F.code s).H Y).symm *
      ((C.fullMerge s x)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  ext ⟨u, w⟩ ⟨u', w'⟩
  simp only [listOpenedProj, Matrix.sum_apply, Matrix.kroneckerMap_apply, mergeSlice, placeSlice,
    Matrix.conjTranspose_apply, Matrix.submatrix_apply, id, Matrix.mul_apply, coordRelabel_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, Prod.mk.injEq]
  simp only [ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart orderedProductChart_isometry)
open scoped Matrix Kronecker ComplexOrder


/-! ### The averages of a realisable map are realisable -/

section Averages

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] (Cy : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]
  {A : WordChart (FramedCyclicPresentation.localPalette D period) H}
  {W : WordChart (FramedCyclicPresentation.localPalette D period) Y}
  (hA : A.Realisable A 1) (hW : W.Realisable W 1) {m : Matrix H (H × H) ℂ} (hm : (A.tensor A).Realisable A m)

include hA hW hm in
/-- The product beside a wire after the regrouping is realisable. -/
theorem leftComp_realisable : (A.tensor (A.tensor W)).Realisable (A.tensor W) (leftComp (Y := Y) m) :=
  (WordChart.Realisable.assocL hA hA hW).comp (hm.tensor hW)

include hA hW hm in
/-- The product of a wire on the right after the regrouping is realisable. -/
theorem swapComp_realisable : ((W.tensor A).tensor A).Realisable (W.tensor A) (swapComp (Y := Y) m) :=
  (WordChart.Realisable.assocR hW hA hA).comp (hW.tensor hm)

include Cy conj keep hA hW hm in
/-- **The left average of a realisable map is realisable.** -/
theorem leftAvg_realisable {N : Matrix (H × Y) (H × Y) ℂ} (hN : (A.tensor W).Realisable (A.tensor W) N) :
    (A.tensor W).Realisable (A.tensor W) (leftAvg m N) := by
  have hL := leftComp_realisable hA hW hm
  rw [leftAvg_eq_comp]
  exact ((hL.adjoint Cy conj keep).comp (hA.tensor hN)).comp hL |>.of_eq (by rw [Matrix.mul_assoc])

include Cy conj keep hA hW hm in
/-- **The right average of a realisable map through a realisable passage is realisable.** -/
theorem rightAvg_realisable {c : Matrix (Y × H) (H × Y) ℂ} (hc : (A.tensor W).Realisable (W.tensor A) c)
    {N : Matrix (H × Y) (H × Y) ℂ} (hN : (A.tensor W).Realisable (A.tensor W) N) :
    (A.tensor W).Realisable (A.tensor W) (rightAvg m c N) := by
  have hS := swapComp_realisable hA hW hm
  have hN' := ((hc.adjoint Cy conj keep).comp hN).comp hc
  have hsw : (W.tensor A).Realisable (W.tensor A) (swapAvg m (c * N * cᴴ)) := by
    rw [swapAvg_eq_comp]
    exact ((hS.adjoint Cy conj keep).comp (hN'.tensor hA)).comp hS |>.of_eq
      (by simp only [Matrix.mul_assoc])
  unfold rightAvg
  exact (hc.comp hsw).comp (hc.adjoint Cy conj keep) |>.of_eq (by simp only [Matrix.mul_assoc])

theorem leftAvg_smul (s : ℂ) (N : Matrix (H × Y) (H × Y) ℂ) : leftAvg m (s • N) = s • leftAvg m N := by
  simp only [leftAvg, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]

theorem rightAvg_smul (c : Matrix (Y × H) (H × Y) ℂ) (s : ℂ) (N : Matrix (H × Y) (H × Y) ℂ) :
    rightAvg m c (s • N) = s • rightAvg m c N := by
  simp only [rightAvg, swapAvg, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]

theorem fullRepOp_smul (c : Matrix (Y × H) (H × Y) ℂ) (s : ℂ) (N : Matrix (H × Y) (H × Y) ℂ) :
    fullRepOp m c (s • N) = s • fullRepOp m c N := by
  rw [fullRepOp, fullRepOp, rightAvg_smul, leftAvg_smul]

include Cy conj keep hA hW hm in
/-- **The bimodule extension of a realisable map through a realisable passage is realisable.** -/
theorem fullRepOp_realisable {c : Matrix (Y × H) (H × Y) ℂ} (hc : (A.tensor W).Realisable (W.tensor A) c)
    {N : Matrix (H × Y) (H × Y) ℂ} (hN : (A.tensor W).Realisable (A.tensor W) N) :
    (A.tensor W).Realisable (A.tensor W) (fullRepOp m c N) :=
  leftAvg_realisable Cy conj keep hA hW hm (rightAvg_realisable Cy conj keep hA hW hm hc hN)

end Averages

section RightAct

open SymPlGH.Even.Record (rightActThrough)

variable {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]

/-- The contraction of the last factor with a vector. -/
def contractLast (w : G → ℂ) : Matrix ((G × Y) × G) (G × Y) ℂ := Matrix.of fun p r => if p.1 = r then w p.2 else 0

/-- **The right action through a passage is the reader of the right action contracted with the vector.** -/
theorem rightActM_eq_through (m : Matrix G (G × G) ℂ) (c' : Matrix (G × Y) (Y × G) ℂ) (w : G → ℂ) :
    rightActM m c' w = rightActThrough m c' * contractLast w := by
  ext ⟨g', y'⟩ ⟨g, y⟩
  simp only [rightActM, rightActThrough, contractLast, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Prod.mk.injEq, ite_and, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const_zero, Finset.sum_ite_irrel]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem kron_one_mul_contractLast (T : Matrix (G × Y) (G × Y) ℂ) (w : G → ℂ) :
    (T ⊗ₖ (1 : Matrix G G ℂ)) * contractLast w = contractLast w * T := by
  ext ⟨p, a⟩ r
  simp [contractLast, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_comm]

/-- **A map commuting with the reader of the right action commutes with every basis right action.** -/
theorem comm_basisRightAct_of_through {m : Matrix G (G × G) ℂ} {c : Matrix (Y × G) (G × Y) ℂ}
    (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1)
    (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s))
    {T : Matrix (G × Y) (G × Y) ℂ} (hT : T * rightActThrough m cᴴ = rightActThrough m cᴴ * (T ⊗ₖ (1 : Matrix G G ℂ)))
    (a : G) : T * basisRightAct m c a = basisRightAct m c a * T := by
  rw [← rightActM_single m cu cu' passMul a, rightActM_eq_through, ← Matrix.mul_assoc, hT, Matrix.mul_assoc,
    kron_one_mul_contractLast, ← Matrix.mul_assoc]

end RightAct

section CoreOne

variable {Ga Yt Z L Wl Wr : Type} [Fintype Ga] [DecidableEq Ga] [Fintype Yt] [DecidableEq Yt]
  [Fintype Z] [DecidableEq Z] [Fintype L] [DecidableEq L] [Fintype Wl] [DecidableEq Wl]
  [Fintype Wr] [DecidableEq Wr]

/-- `legCut_core` without a change of coordinates of the string. -/
theorem legCut_core_one (ν : ℂ) (eL : Matrix Wl ((Ga × Yt) × Z) ℂ) (eR : Matrix Wr (Z × (Ga × Yt)) ℂ)
    (u : Matrix (Ga × Yt) Yt ℂ) (ρ : Matrix Z L ℂ) (fL : Matrix ((Ga × Yt) × L) (Yt × L) ℂ)
    (fR : Matrix (L × (Ga × Yt)) (L × Yt) ℂ) (Rb : Matrix (Yt × L) (L × Yt) ℂ)
    (hA : (uᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * (eLᴴ * eL) * ((1 : Matrix (Ga × Yt) (Ga × Yt) ℂ) ⊗ₖ ρ) * fL =
      (1 : Matrix Yt Yt ℂ) ⊗ₖ ρ)
    (hB : ((1 : Matrix Z Z ℂ) ⊗ₖ uᴴ) * (eRᴴ * eR) * (ρ ⊗ₖ (1 : Matrix (Ga × Yt) (Ga × Yt) ℂ)) * fR =
      ρ ⊗ₖ (1 : Matrix Yt Yt ℂ)) :
    (eL * (u ⊗ₖ (1 : Matrix Z Z ℂ)))ᴴ *
        (ν • (eL * (((1 : Matrix (Ga × Yt) (Ga × Yt) ℂ) ⊗ₖ ρ) * (fL * Rb * fRᴴ) *
          (ρᴴ ⊗ₖ (1 : Matrix (Ga × Yt) (Ga × Yt) ℂ))) * eRᴴ) * (eR * ((1 : Matrix Z Z ℂ) ⊗ₖ u))) =
      ν • (((1 : Matrix Yt Yt ℂ) ⊗ₖ ρ) * Rb * (ρᴴ ⊗ₖ (1 : Matrix Yt Yt ℂ))) := by
  have h := legCut_core ν eL eR u (1 : Matrix Yt Yt ℂ) ρ fL fR Rb hA hB
  rw [Matrix.mul_one, Matrix.conjTranspose_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one,
    Matrix.one_mul, Matrix.mul_one] at h
  exact h

end CoreOne

/-! ### The passage of a bundle through a string of legs -/

section StringPass

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

include xfer roots conj keep positive in
/-- **The unit of `𝒪` beside a string of legs is realisable**, from the string to `𝒞_L 𝒞_R ⊗ T`. -/
theorem strUnitIns_realisable (T : List Bool) :
    (Ls T).Realisable (((shoreKindCharts M).listChart bundleSort).tensor (Ls T))
      (legUnitL (F := shoreFamily M) (strType q T)) := by
  have hw := legString_wire (M := M) C positive T
  refine (hw.unitLeft.comp ((kindList_unit_realisable M xfer roots bundleSort).tensor hw)).of_eq ?_
  ext ⟨z, y⟩ y'
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, coordRelabel_apply,
    Matrix.of_apply, legUnitL, Equiv.punitProd_apply, frameUnit_bundle_apply, one_mul, mul_one, ite_mul, mul_ite,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.sum_unique,
    Matrix.one_apply]

include xfer roots conj keep positive in
/-- **Lemma 15.57, the passage of a bundle through a string of legs, on the tensor product**: read through the
realisation `ρ̲_X`, `ν_X⁻¹ (1 ⊗ ρ̲_X) R̲_{X,T} (ρ̲_X^* ⊗ 1)` is realisable from `𝒞_L 𝒞_R T_X ⊗ T` to `T ⊗ 𝒞_L 𝒞_R T_X`. -/
theorem bundleString_tensor_realisable (lxfer : LocalToFine D period M.X hl hr) (T : List Bool) :
    ((((shoreKindCharts M).listChart bundleSort).tensor (Ls (realPow (wordLen B.X.word)))).tensor (Ls T)).Realisable
      ((Ls T).tensor (((shoreKindCharts M).listChart bundleSort).tensor (Ls (realPow (wordLen B.X.word)))))
      ((((placeScale pair B.X.word : ℝ) : ℂ)⁻¹) •
        (((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii) *
          bundlePassB M xfer roots conj keep positive d B T *
          ((bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii)ᴴ ⊗ₖ
            (1 : Matrix (strType q T) (strType q T) ℂ)))) := by
  set n := wordLen B.X.word with hn
  set ρ := bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii with hρdef
  have hM := shoreFamily_mixedLiteral (M := M)
  obtain ⟨hR, hP⟩ := longer_baseRealisation M xfer roots conj keep positive d bundleSort hpc B.X B.i B.hi B.hii
  have hR' : IsRealisation B.base n ρ (placeScale pair B.X.word) := hR
  have hP' : PassagesRealised B.base n ρ (placeScale pair B.X.word) := hP
  have hQ := bundlePass_realisable hM B.base hP' T
  have hu := strUnitIns_realisable M xfer roots conj keep positive T
  have hwn := ((listChart_wire (M := M) xfer positive bundleSort).tensor
    (legString_wire (M := M) C positive (realPow n))).of_eq Matrix.one_kronecker_one
  have hER := (hwn.tensor hu).comp
    (kindList_strConcat_realisable M xfer roots conj keep bundleSort positive (realPow n) T)
  have hEL := (hu.tensor hwn).comp
    (kindList_strConcat_realisable M xfer roots conj keep bundleSort positive T (realPow n))
  have total := (hER.comp hQ).comp (hEL.adjoint C conj keep)
  refine total.of_eq ?_
  have hA := unitIns_left_free hM ((shoreKindCharts M).strCarrier T) B.base.Λ.bim.isLeftActionOf
    (bimod_l_single_herm hM B.base.Λ.bim) (adjLeft (Y := strType q (realPow n)) (shoreFamily M) bundleSort) ρ
    (fun η => (hR'.2.2.1 η).1)
  have hB := unitIns_right_free (Yt := strType q T) hM B.base.Λ.bim.isRightActionOf
    (bimod_r_single_herm hM B.base.Λ.bim)
    (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier (realPow n))) ρ
    (fun η => (hR'.2.2.1 η).2)
  rw [← strConcat_adjoint_mul_succ (shoreKindCharts M) bundleSort T (realPow n)] at hA
  rw [← strConcat_adjoint_mul_succ (shoreKindCharts M) bundleSort (realPow n) T] at hB
  unfold bundlePassRealised
  exact legCut_core_one _ _ _ _ ρ _ _ _ hA hB

/-- **The normalized chart of a bundle as a wire.** -/
def bundleNormWC : WordChart (FramedCyclicPresentation.localPalette D period) B.L where
  k := len (bundleAmb M (wordLen B.X.word))
  side := shores (bundleAmb M (wordLen B.X.word))
  current := currents (bundleAmb M (wordLen B.X.word))
  chart := bundleChartA M B
  iso := bundleChartA_iso M _

theorem bundleNormWC_fits : (bundleNormWC M xfer roots conj keep positive d B).Fits (bundleAmb M (wordLen B.X.word)) where
  len_eq := by kernel_refl
  shores_eq := by kernel_refl
  currents_eq := by kernel_refl

theorem bundleNormWC_chartOn :
    (bundleNormWC M xfer roots conj keep positive d B).chartOn (bundleNormWC_fits M xfer roots conj keep positive d B) =
      bundleChartA M B := by
  kernel_refl

include xfer roots conj keep positive in
/-- **The passage of a bundle through a string of legs is realisable at the normalized chart of the bundle**
(Lemma 15.57): its realisable reading `ν_X⁻¹ (1 ⊗ ρ) R̲_{X,T} (ρ^* ⊗ 1)` is `(1 ⊗ ρ̂) R̲_{X,T} (ρ̂^* ⊗ 1)`. -/
theorem bundleString_realisable (lxfer : LocalToFine D period M.X hl hr) (T : List Bool) :
    ((bundleNormWC M xfer roots conj keep positive d B).tensor (Ls T)).Realisable
      ((Ls T).tensor (bundleNormWC M xfer roots conj keep positive d B)) (bundlePassB M xfer roots conj keep positive d B T) := by
  have fT := (Ls T).fits_wordChartPinWord
  have fA := bundleNormWC_fits M xfer roots conj keep positive d B
  have h := bundleString_tensor_realisable M xfer roots conj keep positive d B lxfer T
  have hb := h.bank ((bundleAmb_fits M (wordLen B.X.word)).tensor fT) (fT.tensor (bundleAmb_fits M (wordLen B.X.word)))
  rw [WordChart.chartOn_tensor (bundleAmb_fits M (wordLen B.X.word)) fT,
    WordChart.chartOn_tensor fT (bundleAmb_fits M (wordLen B.X.word)),
    shores_tensor, shores_tensor, currents_tensor, currents_tensor] at hb
  refine WordChart.realisable_of_bank (fA.tensor fT) (fT.tensor fA) ?_
  rw [WordChart.chartOn_tensor fA fT, WordChart.chartOn_tensor fT fA, shores_tensor, shores_tensor, currents_tensor,
    currents_tensor, bundleNormWC_chartOn]
  have hP : (Ls T).chartOn fT = (Ls T).chartOn fT * (1 : Matrix (strType q T) (strType q T) ℂ) :=
    (Matrix.mul_one _).symm
  rw [hP, ← orderedProductChart_mul_kronecker, ← orderedProductChart_mul_kronecker]
  apply bank_of_sandwich
  convert hb using 1
  unfold bundleNormReal
  rw [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.conjTranspose_smul, star_sqrtNu_inv,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [← sqrtNu_sq M B, mul_inv]

end StringPass

/-- A real scale on both sides of a passage. -/
theorem kron_scale_sandwich {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]
    (X : Matrix (Y × A) (A × Y) ℂ) (b : ℂ) (hb : star b = b) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ (b • (1 : Matrix A A ℂ))ᴴ) * (X * ((b • (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) =
      (b * b) • X := by
  rw [Matrix.conjTranspose_smul, hb, Matrix.conjTranspose_one, Matrix.kronecker_smul, Matrix.smul_kronecker,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.one_mul, smul_smul]

section Family

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cr" => (bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges
  xfer roots C conj keep

local notation "Ls" => KindCharts.legString (shoreKindCharts M)

/-- **The code of a sort of the family as a wire**: its chart at the placement of the family. -/
def codeWC (s : Bool ⊕ PartCIndex) :
    WordChart (FramedCyclicPresentation.localPalette D period) ((Fp).code s).H where
  k := len ((Cr).amb s)
  side := shores ((Cr).amb s)
  current := currents ((Cr).amb s)
  chart := (Cr).codeChart s
  iso := rangeChart_iso ((Cr).ambIso s) ((Cr).embIso s)

variable (Cs : (Fp).Coords)

/-- **The merge of a sort into a place of the frame word, before the regular projection, is realisable.** -/
theorem fullMerge_realisable (s : Bool ⊕ PartCIndex) (x : Cs.X s) :
    ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor
      (codeWC M xfer roots conj keep positive d lxfer hpc hper s)).Realisable
      (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs)
      (Cs.fullMul * ((1 : Matrix Cs.frameCode.H Cs.frameCode.H ℂ) ⊗ₖ Cs.gmatFull s x)) :=
  (Cr).rightMerge_mem ((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges_full
    xfer roots C conj keep) (local_emptyWire (xfer := xfer) (roots := roots) (charts := S.charts) C conj keep) Cs s x


/-- The sort of the bundle of `J` (`b = true`) or of `J′` (`b = false`) in the family of Lemma 15.67(a). -/
abbrev labelSort (b : Bool) : Bool ⊕ PartCIndex := Sum.inr (Sum.inr (Sum.inr b))

/-- **The action `υ` of the bundle of `J` on the doubled wire** (Lemma 15.68), read on the string of legs
`Vᵛ V`. -/
abbrev labelAction :
    Matrix (strType q [false, true]) (((Fp).code (labelSort true)).H × strType q [false, true]) ℂ :=
  (bundlePairAct M xfer roots conj keep positive d hpc true).submatrix (fun p => (p.1, p.2.1))
    (Prod.map id fun p => (p.1, p.2.1))

/-- The action of the bundle of `J` on the doubled wire is a dagger action of its code. -/
theorem labelAction_placeAction :
    ((Fp).code (labelSort true)).PlaceAction (labelAction M xfer roots conj keep positive d lxfer hpc) :=
  placeAction_submatrix_equiv (bundlePairAct_placeAction M xfer roots conj keep positive d lxfer hpc true) doubledEquiv

/-- **The slices of the action are natural for the passage of every code through the doubled wire** (Lemma 15.68). -/
theorem labelAction_natural_all (t : Bool ⊕ PartCIndex) :
    SymPlGH.Even.Record.PassReaderNatural ((doubledCarrier M xfer roots conj keep positive d lxfer hpc).pass t)
      ((Fp).T t (labelSort true)) (placeSlice (labelAction M xfer roots conj keep positive d lxfer hpc)) := by
  rcases t with s | t
  · exact bundlePairAct_natural_coarse M xfer roots conj keep positive d hpc lxfer s
  · exact bundlePairAct_natural_jointLeg M xfer roots conj keep positive d hpc lxfer
      (partCFamily M xfer roots conj keep positive d hpc) t true

/-- The doubled wire on pairs is the string of legs `Vᵛ V` read in other coordinates. -/
theorem doubledWC_reindex : (doubledWC M).reindex (doubledLegEquiv q).symm = Ls [false, true] := by
  unfold doubledWC WordChart.reindex
  congr 1

/-- **The action `υ_J` on the doubled wire is realisable from the code of `J` beside it**, up to a nonzero scalar: the
adjoint of its coaction at the normalized chart of the bundle (Lemma 15.68), read at the chart of the code of the
placement by the paid scale of its product. -/
theorem labelAction_realisable : ∃ c : ℂ, c ≠ 0 ∧
    ((codeWC M xfer roots conj keep positive d lxfer hpc hper (labelSort true)).tensor (Ls [false, true])).Realisable
      (Ls [false, true]) (c • labelAction M xfer roots conj keep positive d lxfer hpc) := by
  obtain ⟨k, hk, hN⟩ := bundlePairAct_slices_actual M xfer roots conj keep positive d hpc true
  have hA := local_adjoint C conj keep hN
  have e : (k • (fun (cy : (pairLoopsBundle M xfer roots conj keep positive d hpc true).L × (Fin q × Fin q)) y =>
      (placeSlice (bundlePairAct M xfer roots conj keep positive d hpc true) cy.1)ᴴ cy.2 y :
        Matrix _ (Fin q × Fin q) ℂ))ᴴ = star k • bundlePairAct M xfer roots conj keep positive d hpc true := by
    rw [Matrix.conjTranspose_smul]
    congr 1
    ext o ⟨l, i⟩
    simp [placeSlice, Matrix.conjTranspose_apply]
  rw [e] at hA
  have hυ : ((bundleNormWC M xfer roots conj keep positive d (pairLoopsBundle M xfer roots conj keep positive d hpc true)).tensor (doubledWC M)).Realisable (doubledWC M)
      (star k • bundlePairAct M xfer roots conj keep positive d hpc true) := by
    refine WordChart.realisable_of_bank ((bundleNormWC_fits M xfer roots conj keep positive d (pairLoopsBundle M xfer roots conj keep positive d hpc true)).tensor
      (doubledAmb_fits M)) (doubledAmb_fits M) ?_
    rw [WordChart.chartOn_tensor (bundleNormWC_fits M xfer roots conj keep positive d (pairLoopsBundle M xfer roots conj keep positive d hpc true)) (doubledAmb_fits M),
      shores_tensor, currents_tensor, bundleNormWC_chartOn]
    exact hA
  have hB := bundleEmb_scaled_mem M xfer roots conj keep positive d lxfer hpc hper C (Sum.inr (Sum.inr true))
  set bs := (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale C conj keep
    (Sum.inr (Sum.inr true)) with hb
  have hb' : (codeWC M xfer roots conj keep positive d lxfer hpc hper (labelSort true)).Realisable
      (bundleNormWC M xfer roots conj keep positive d (pairLoopsBundle M xfer roots conj keep positive d hpc true))
      (bs • (1 : Matrix ((Fp).code (labelSort true)).H ((Fp).code (labelSort true)).H ℂ)) := by
    have hB' := CodeRanges.bank_chartOut (X := bs • (1 : Matrix ((Fp).code (labelSort true)).H ((Fp).code (labelSort true)).H ℂ))
      (by rw [Matrix.mul_smul, Matrix.mul_one]; exact hB)
    kernel_exact hB'
  have h := (hb'.tensor (doubledWC_wire M positive (C := C))).comp hυ
  have h' := (h.reindex_in ((Equiv.refl _).prodCongr (doubledLegEquiv q).symm)).reindex_out (doubledLegEquiv q).symm
  rw [tensor_reindex_right, doubledWC_reindex] at h'
  refine ⟨star k * bs, mul_ne_zero (star_ne_zero.mpr hk)
    ((bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale_ne C conj keep _), h'.of_eq ?_⟩
  ext o ⟨l, y⟩
  have e2 : (bs • (1 : Matrix ((Fp).code (labelSort true)).H ((Fp).code (labelSort true)).H ℂ)) ⊗ₖ
      (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) = bs • (1 : Matrix _ _ ℂ) := by
    rw [Matrix.smul_kronecker, Matrix.one_kronecker_one]
  rw [e2, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_comm bs (star k)]
  kernel_refl

/-- The identity of the code of a sort is realisable. -/
theorem codeWC_wire (s : Bool ⊕ PartCIndex) :
    (codeWC M xfer roots conj keep positive d lxfer hpc hper s).Realisable
      (codeWC M xfer roots conj keep positive d lxfer hpc hper s) 1 :=
  (Cr).codeChart_wire ((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges_full
    xfer roots C conj keep) s

/-- **The opened projection of a piece built with lists is realisable**, up to a nonzero scalar: the adjoint of the
full merge of the place, the regrouping, and the action `υ_J` beside the frame word. -/
theorem listLabelProj_realisable (x : Cs.X (labelSort true)) : ∃ c : ℂ, c ≠ 0 ∧
    ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor (Ls [false, true])).Realisable
      ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor (Ls [false, true]))
      (c • Cs.listOpenedProj (labelSort true) (labelAction M xfer roots conj keep positive d lxfer hpc) x) := by
  obtain ⟨c, hc, hυ⟩ := labelAction_realisable M xfer roots conj keep positive d lxfer hpc hper
  have hF := frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs
  have hLs := legString_wire (M := M) C positive [false, true]
  have hβ := (fullMerge_realisable M xfer roots conj keep positive d lxfer hpc hper Cs (labelSort true) x).adjoint C conj keep
  have t1 := hβ.tensor hLs
  have t2 := WordChart.Realisable.assocR hF (codeWC_wire M xfer roots conj keep positive d lxfer hpc hper (labelSort true)) hLs
  have t3 := hF.tensor hυ
  refine ⟨c, hc, ((t1.comp t2).comp t3).of_eq ?_⟩
  rw [FrobCodeFamily.Coords.listOpenedProj_eq_comp, Matrix.kronecker_smul, Matrix.smul_mul]
  simp only [FrobCodeFamily.Coords.fullMerge, Matrix.mul_assoc]

variable {Cs} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The projection `Θ_x` of a numbered label `x` of the bundle of `J`** on `𝒩 ⊗ Vᵛ V`: the opened projection
of the label. -/
def labelProj (x : Cs.X (labelSort true)) :
    Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ :=
  R.openedProj (labelSort true) (labelAction M xfer roots conj keep positive d lxfer hpc) x

local notation "Str" => strType q [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => Cs.framePass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

/-- The full slotwise product of the frame word is realisable. -/
theorem fullMul_realisable : ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor
    (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs)).Realisable
      (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs) Cs.fullMul :=
  (Cr).fullMul_mem (local_emptyWire (xfer := xfer) (roots := roots) (charts := S.charts) C conj keep) Cs

/-- **The labels of `J` act on the doubled wire by projections commuting with the two actions of `𝒩`.** -/
theorem labelProjections_doubled : SymPlGH.Paper.Section15.LabelProjections R (labelSort true)
    (labelAction M xfer roots conj keep positive d lxfer hpc) (doubledCarrier M xfer roots conj keep positive d lxfer hpc) :=
  SymPlGH.Paper.Section15.labelProjections_of R (labelAction_placeAction M xfer roots conj keep positive d lxfer hpc) _
    (labelAction_natural_all M xfer roots conj keep positive d lxfer hpc)

/-- The compression of the full product to the regular part. -/
theorem fullMul_compress : R.ιᴴ * Cs.fullMul = Cs.compMul R.ι * (R.ιᴴ ⊗ₖ R.ιᴴ) := by
  rw [R.compMul_eq_fullMul]
  exact conjTranspose_mul_eq_compress Cs.fullMul R.iso R.fullMul_mul_range_kronecker_one
    R.fullMul_mul_one_kronecker_range

/-- **The piece built with lists and averaged over both actions** (Lemma 13.restriction; Section 15, the head of
Part D): `L(R(Θ′_x))`, the bimodule extension of the opened projection built with lists. -/
def listLabelRep (x : Cs.X (labelSort true)) : Matrix (Cs.frameCode.H × Str) (Cs.frameCode.H × Str) ℂ :=
  fullRepOp Cs.fullMul cP (Cs.listOpenedProj (labelSort true) (labelAction M xfer roots conj keep positive d lxfer hpc) x)

theorem framePass_passMul (y' : Str) (v x : Cs.frameCode.H) (y'' : Cs.frameCode.H) (y : Str) :
    ∑ t, cP (y', v) (t, y) * Cs.fullMul t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, cP (y₁, s) (y'', y) * cP (y', t) (x, y₁) * Cs.fullMul v (t, s) :=
  passNatural_successive_apply (Cs.framePass_fullMul _) y' v x y y''

/-- **The averaged piece restricts to the piece.** -/
theorem listLabelRep_restrict (x : Cs.X (labelSort true)) :
    (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) * listLabelRep M xfer roots conj keep positive d lxfer hpc x *
      (R.ι ⊗ₖ (1 : Matrix Str Str ℂ)) = labelProj M xfer roots conj keep positive d lxfer hpc R x := by
  have hLP := labelProjections_doubled M xfer roots conj keep positive d lxfer hpc R
  set V := doubledCarrier M xfer roots conj keep positive d lxfer hpc
  have hMJ : (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) * Cs.listOpenedProj (labelSort true)
      (labelAction M xfer roots conj keep positive d lxfer hpc) x =
      labelProj M xfer roots conj keep positive d lxfer hpc R x * (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) := by
    have e := R.openedProj_eq_restrict (labelSort true) (labelAction M xfer roots conj keep positive d lxfer hpc) x
    have k1 : (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) * ((R.ι ⊗ₖ (1 : Matrix Str Str ℂ)) *
        R.openedProj (labelSort true) (labelAction M xfer roots conj keep positive d lxfer hpc) x *
          (R.ι ⊗ₖ (1 : Matrix Str Str ℂ))ᴴ) =
        R.openedProj (labelSort true) (labelAction M xfer roots conj keep positive d lxfer hpc) x *
          (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.mul_kronecker_mul, R.iso, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul]
    have k2 : (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) * (((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) *
        Cs.listOpenedProj (labelSort true) (labelAction M xfer roots conj keep positive d lxfer hpc) x) =
        (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) *
          Cs.listOpenedProj (labelSort true) (labelAction M xfer roots conj keep positive d lxfer hpc) x := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, R.iso, Matrix.one_mul, Matrix.one_mul]
    rw [← k2, ← e]
    exact k1
  have hJL : ∀ a, (basisLeftMul (Cs.compMul R.ι) a ⊗ₖ (1 : Matrix Str Str ℂ)) *
      labelProj M xfer roots conj keep positive d lxfer hpc R x =
      labelProj M xfer roots conj keep positive d lxfer hpc R x *
        (basisLeftMul (Cs.compMul R.ι) a ⊗ₖ (1 : Matrix Str Str ℂ)) := by
    intro a
    have h := hLP.2.2.2.1 x (Pi.single a 1)
    have e : leftMulM R.toSlotFrame.mul (Pi.single a 1) = basisLeftMul (Cs.compMul R.ι) a := by
      ext i j
      simp [leftMulM, basisLeftMul, Pi.single_apply]
      rfl
    rw [e] at h
    exact h
  have hJR : ∀ a, labelProj M xfer roots conj keep positive d lxfer hpc R x *
      basisRightAct (Cs.compMul R.ι) (R.carrierPass V) a =
      basisRightAct (Cs.compMul R.ι) (R.carrierPass V) a * labelProj M xfer roots conj keep positive d lxfer hpc R x :=
    comm_basisRightAct_of_through (R.carrierPass_unitary V).1 (R.carrierPass_unitary V).2
      (fun y' v x' y'' y => R.carrierPass_mul V y' v x' y y'') (hLP.2.2.2.2 x)
  exact fullRepOp_restrict Cs.fullMul R.iso (fullMul_compress M xfer roots conj keep positive d lxfer hpc R)
    R.toResolvedFrame.special (R.framePass_range V) (R.carrierPass_unitary V).1 (R.carrierPass_unitary V).2 hMJ hJL hJR

/-- **The opened projection of a piece is realisable**, given the passage of the frame word through the doubled wire
realisable (Lemma 15.17(a), Lemma 13.restriction): the averaged piece built with lists. -/
theorem labelProj_realisable_of
    (hc : ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor (Ls [false, true])).Realisable
      ((Ls [false, true]).tensor (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs)) cP)
    (x : Cs.X (labelSort true)) :
    DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (labelProj M xfer roots conj keep positive d lxfer hpc R x) := by
  set V := doubledCarrier M xfer roots conj keep positive d lxfer hpc
  set F := listLabelRep M xfer roots conj keep positive d lxfer hpc x with hF
  have hassoc := assoc_apply_of_laws Cs.fullMul_laws
  have hfrob := frobenius_apply_of_laws Cs.fullMul_laws
  have cu := (V.cable_unitary Cs.frameWord).1
  have cu' := (V.cable_unitary Cs.frameWord).2
  have pm := framePass_passMul M xfer roots conj keep positive d lxfer hpc (Cs := Cs)
  have hproj : ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * F = F * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) :=
    fullRepOp_comm_proj Cs.fullMul R.fullMul_mul_range_kronecker_one _
  have hres := listLabelRep_restrict M xfer roots conj keep positive d lxfer hpc R x
  obtain ⟨c, hc0, hE⟩ := listLabelProj_realisable M xfer roots conj keep positive d lxfer hpc hper Cs x
  refine ⟨F, hproj.symm, ?_, ⟨c, hc0, ?_⟩, ?_, ?_⟩
  · have kP : (R.ι ⊗ₖ (1 : Matrix Str Str ℂ)) * (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) =
        (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ) := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have kPP : ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) =
        (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, isoProj_idem R.iso]
    rw [← hres, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    calc ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * F
        = ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * (((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * F) := by
          rw [← Matrix.mul_assoc, kPP]
      _ = ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * F * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) := by
          rw [Matrix.mul_assoc ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) F, ← hproj]
      _ = _ := by rw [← kP]; simp only [Matrix.mul_assoc]; rfl
  · rw [hF, listLabelRep, ← fullRepOp_smul]
    exact fullRepOp_realisable C conj keep (frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs)
      (legString_wire (M := M) C positive [false, true]) (fullMul_realisable M xfer roots conj keep positive d lxfer hpc hper (Cs := Cs)) hc hE
  · exact comm_leftMulM_of_basis Cs.fullMul fun a => fullRepOp_comm_left Cs.fullMul hassoc hfrob _ a
  · intro z
    exact comm_rightAct_of_basis Cs.fullMul cP
      (fun a => fullRepOp_comm_right Cs.fullMul hassoc hfrob cu cu' (fun y' v x' y'' y => pm y' v x' y'' y) _ a) z

/-- **A realisable map of `𝒩 ⊗ Vᵛ V` carried to `Vᵛ V ⊗ 𝒩` by the passage is realisable** (Lemma 13.numbering(a),
Lemma 13.restriction): `c T c^*` is the restriction of `c_F F c_F^*`, `c_F` the passage of the frame word through the
doubled wire, which commutes with `1 ⊗ p` and with both actions of the list algebra. -/
theorem doubledNumberingRealisableL_carry
    (hc : ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor (Ls [false, true])).Realisable
      ((Ls [false, true]).tensor (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs)) cP)
    {T : Matrix (Fin k × Str) (Fin k × Str) ℂ}
    (hT : DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R T) :
    DoubledNumberingRealisableL M xfer roots conj keep positive d lxfer hpc hper R
      (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) * T *
        (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ) := by
  obtain ⟨F, hFc, hF, ⟨c, hc0, hFr⟩, hFl, hFrt⟩ := hT
  set V := doubledCarrier M xfer roots conj keep positive d lxfer hpc
  have cu : cPᴴ * cP = 1 := (V.cable_unitary Cs.frameWord).1
  have cu' : cP * cPᴴ = 1 := (V.cable_unitary Cs.frameWord).2
  have hnat : cP * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) = ((1 : Matrix Str Str ℂ) ⊗ₖ (R.ι * R.ιᴴ)) * cP :=
    R.framePass_range V
  have hnatA : ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * cPᴴ = cPᴴ * ((1 : Matrix Str Str ℂ) ⊗ₖ (R.ι * R.ιᴴ)) := by
    have h := congrArg Matrix.conjTranspose hnat
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      isoProj_herm R.ι] at h
    exact h
  have hcR : ((1 : Matrix Str Str ℂ) ⊗ₖ R.ι) * R.carrierPass V = cP * (R.ι ⊗ₖ (1 : Matrix Str Str ℂ)) := by
    show ((1 : Matrix Str Str ℂ) ⊗ₖ R.ι) * SymPlGH.Evaluation.Odd.Codes.passCompress R.ι cP = _
    rw [SymPlGH.Evaluation.Odd.Codes.passCompress, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← hnat,
      Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, R.iso, Matrix.mul_one]
  refine ⟨cP * F * cPᴴ, ?_, ?_, ⟨c, hc0, ?_⟩, fun x => ?_, fun z => ?_⟩
  · rw [Matrix.mul_assoc, ← hnatA, ← Matrix.mul_assoc, Matrix.mul_assoc cP, hFc, ← Matrix.mul_assoc, hnat]
    simp only [Matrix.mul_assoc]
  · calc ((1 : Matrix Str Str ℂ) ⊗ₖ (R.ι * R.ιᴴ)) * (cP * F * cPᴴ)
        = cP * (((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * F) * cPᴴ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hnat]; simp only [Matrix.mul_assoc]
      _ = cP * ((R.ι ⊗ₖ (1 : Matrix Str Str ℂ)) * T * (R.ι ⊗ₖ (1 : Matrix Str Str ℂ))ᴴ) * cPᴴ := by rw [hF]
      _ = (((1 : Matrix Str Str ℂ) ⊗ₖ R.ι) * R.carrierPass V) * T *
            (((1 : Matrix Str Str ℂ) ⊗ₖ R.ι) * R.carrierPass V)ᴴ := by
          rw [hcR, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  · have h := ((hc.adjoint C conj keep).comp hFr).comp hc
    convert h using 1
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rfl
  · show cP * (leftMulM Cs.fullMul x ⊗ₖ (1 : Matrix Str Str ℂ)) * cPᴴ * (cP * F * cPᴴ) =
      cP * F * cPᴴ * (cP * (leftMulM Cs.fullMul x ⊗ₖ (1 : Matrix Str Str ℂ)) * cPᴴ)
    calc cP * (leftMulM Cs.fullMul x ⊗ₖ (1 : Matrix Str Str ℂ)) * cPᴴ * (cP * F * cPᴴ)
        = cP * ((leftMulM Cs.fullMul x ⊗ₖ (1 : Matrix Str Str ℂ)) * F) * cPᴴ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc cPᴴ cP, cu, Matrix.one_mul]
      _ = cP * (F * (leftMulM Cs.fullMul x ⊗ₖ (1 : Matrix Str Str ℂ))) * cPᴴ := by rw [hFl x]
      _ = _ := by simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc cPᴴ cP, cu, Matrix.one_mul]
  · have hr := hFrt z
    unfold listRightThrough at hr
    calc ((1 : Matrix Str Str ℂ) ⊗ₖ rightMulM Cs.fullMul z) * (cP * F * cPᴴ)
        = cP * (cPᴴ * ((1 : Matrix Str Str ℂ) ⊗ₖ rightMulM Cs.fullMul z) * cP * F) * cPᴴ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc cP cPᴴ, cu', Matrix.one_mul]
      _ = cP * (F * (cPᴴ * ((1 : Matrix Str Str ℂ) ⊗ₖ rightMulM Cs.fullMul z) * cP)) * cPᴴ := by rw [hr]
      _ = _ := by simp only [Matrix.mul_assoc]; rw [cu', Matrix.mul_one]

/-- **The projection of a label of `J` carried to `Vᵛ V ⊗ 𝒩` is realisable**, given the passage realisable. -/
theorem carriedLabelProj_realisable_of
    (hc : ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor (Ls [false, true])).Realisable
      ((Ls [false, true]).tensor (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs)) cP)
    (x : Cs.X (labelSort true)) :
    DoubledNumberingRealisableL M xfer roots conj keep positive d lxfer hpc hper R
      (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) *
        labelProj M xfer roots conj keep positive d lxfer hpc R x *
        (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ) :=
  doubledNumberingRealisableL_carry M xfer roots conj keep positive d lxfer hpc hper R hc
    (labelProj_realisable_of M xfer roots conj keep positive d lxfer hpc hper R hc x)

/-- **The code of a bundle at the placement passes to its normalized chart** by the paid scale of its product. -/
theorem codeWC_bundleWC (u : PartCIndex) :
    (codeWC M xfer roots conj keep positive d lxfer hpc hper (Sum.inr u)).Realisable
      (bundleNormWC M xfer roots conj keep positive d (partCFamily M xfer roots conj keep positive d hpc u).B)
      ((bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale C conj keep u •
        (1 : Matrix ((Fp).code (Sum.inr u)).H ((Fp).code (Sum.inr u)).H ℂ)) := by
  have hB := bundleEmb_scaled_mem M xfer roots conj keep positive d lxfer hpc hper C u
  have hB' := CodeRanges.bank_chartOut (X := (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale
      C conj keep u • (1 : Matrix ((Fp).code (Sum.inr u)).H ((Fp).code (Sum.inr u)).H ℂ))
    (by rw [Matrix.mul_smul, Matrix.mul_one]; exact hB)
  kernel_exact hB'

/-- **The passage of every code of the family through the doubled wire is a member at its chart.** -/
theorem doubledPass_realisable (t : Bool ⊕ PartCIndex) :
    ((codeWC M xfer roots conj keep positive d lxfer hpc hper t).tensor (Ls [false, true])).Realisable
      ((Ls [false, true]).tensor (codeWC M xfer roots conj keep positive d lxfer hpc hper t))
      ((doubledCarrier M xfer roots conj keep positive d lxfer hpc).pass t) := by
  rcases t with s | u
  · have h := strCarrier_pass_mem_side M xfer C positive s [false, true]
    have e1 : (Cr).codeChart (Sum.inl s) =
        (outerCodeChart S.charts s : Matrix _ ((Fp).code (Sum.inl s)).H ℂ) := by
      kernel_exact Matrix.mul_one (outerCodeChart S.charts s)
    show _ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores ((Cr).amb (Sum.inl s))) (Ls [false, true]).side)
      (Fin.append (Ls [false, true]).side (shores ((Cr).amb (Sum.inl s))))
      (Fin.append (currents ((Cr).amb (Sum.inl s))) (Ls [false, true]).current)
      (Fin.append (Ls [false, true]).current (currents ((Cr).amb (Sum.inl s))))
      (orderedProductChart ((Cr).codeChart (Sum.inl s)) (Ls [false, true]).chart)
      (orderedProductChart (Ls [false, true]).chart ((Cr).codeChart (Sum.inl s)))
    rw [e1]
    kernel_exact h
  · set Bu := (partCFamily M xfer roots conj keep positive d hpc u).B
    set bs := (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale C conj keep u with hbs
    have hX := bundleString_realisable M xfer roots conj keep positive d Bu lxfer [false, true]
    have hb := codeWC_bundleWC M xfer roots conj keep positive d lxfer hpc hper u
    have hLs := legString_wire (M := M) C positive [false, true]
    have h := ((hb.tensor hLs).comp hX).comp (hLs.tensor (hb.adjoint C conj keep))
    have hr : star bs = bs := (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale_real C conj keep u
    have h2' := h.of_eq (kron_scale_sandwich _ bs hr)
    obtain ⟨t0, ht0⟩ := (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale_sq C conj keep u
    have hne : bs * bs ≠ 0 := mul_ne_zero
      ((bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale_ne C conj keep u)
      ((bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale_ne C conj keep u)
    have h2 := (FramedCyclicPresentation.localPalette D period).mem_of_smul_mem_field hne h2' ht0
    kernel_exact h2

/-- **The passage of the frame word through the doubled wire is realisable** (Lemma 13.19: the cable of the passages
of the codes): from the frame word with the doubled wire appended to the doubled wire with the frame word appended. -/
theorem framePass_doubled_realisable :
    ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor (Ls [false, true])).Realisable
      ((Ls [false, true]).tensor (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs)) cP := by
  have h := (Cr).cable_mem ((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges_full
    xfer roots C conj keep) (local_emptyWire (xfer := xfer) (roots := roots) (charts := S.charts) C conj keep)
    (Ls [false, true]).iso (legString_wire (M := M) C positive [false, true])
    (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
    (fun t => doubledPass_realisable M xfer roots conj keep positive d lxfer hpc hper t) Cs.frameWord
  kernel_exact h

/-- **The projection of a numbered label of `J` is realisable** (Lemma 15.17(a), Lemma 15.68,
Lemma 13.restriction): the restriction of the averaged projection built with lists, at the frame word of the family
with the doubled wire appended, commuting with `p ⊗ 1` and with both actions of the list algebra. -/
theorem labelProj_realisable (x : Cs.X (labelSort true)) :
    DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (labelProj M xfer roots conj keep positive d lxfer hpc R x) :=
  labelProj_realisable_of M xfer roots conj keep positive d lxfer hpc hper R
    (framePass_doubled_realisable M xfer roots conj keep positive d lxfer hpc hper) x

/-- **The projection `G = Θ_x` of a piece is realisable** (Lemma 15.17(a)): the label of `J`. -/
theorem pieceProj_realisable (x : Cs.X pieceSort) :
    DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x) :=
  labelProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x

/-- **The projection of a numbered label of `J` carried to `Vᵛ V ⊗ 𝒩` is realisable.** -/
theorem carriedLabelProj_realisable (x : Cs.X (labelSort true)) :
    DoubledNumberingRealisableL M xfer roots conj keep positive d lxfer hpc hper R
      (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) *
        labelProj M xfer roots conj keep positive d lxfer hpc R x *
        (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ) :=
  carriedLabelProj_realisable_of M xfer roots conj keep positive d lxfer hpc hper R
    (framePass_doubled_realisable M xfer roots conj keep positive d lxfer hpc hper) x

/-- **The projection of a piece carried to `Vᵛ V ⊗ 𝒩` is realisable** (Lemma 15.69, the other end). -/
theorem carriedPieceProj_realisable (x : Cs.X pieceSort) :
    DoubledNumberingRealisableL M xfer roots conj keep positive d lxfer hpc hper R
      (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) *
        pieceProj M xfer roots conj keep positive d lxfer hpc R x *
        (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ) :=
  carriedLabelProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x

end Family

end SymPlGH.Paper.Section15Steps
