module

public import SymPlGH.Core.PhasedBlockColumnRange
public import SymPlGH.Core.GramComponentTopProjector
public import SymPlGH.Problem.Dressed.DressedGramModulusCaps
public import SymPlGH.Problem.Native.NativeQuotientClasses

/-!
# Nonzero projection at the original cross table

Dressing preserves the original twin phase ratios. The top gauge
therefore lifts a vector on the quotient classes, so a full-rank
core puts that gauge in the column range of the original block.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement
open SymPlGH.Core SymPlGH.Bridge
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- The dressed top projection times the original is nonzero. -/
theorem dressedTopProjection_mul_original_nonzero [Nonempty (Dom 0)]
    (reduced : D.HasReducedCore)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    {I : Type}
    (C : GramComponentPhaseChart
      ((D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N)).map qbarComplexEmbedding) I) :
    C.componentTopProjection * (D.dressedCrossTable 1).map qbarComplexEmbedding ≠ 0 := by
  let row (x : Dom 0) := D.quotientClass x.val
  let col (y : Dom 1) := D.quotientClass y.val
  let left (x : Dom 0) := F.complexEmbedding (D.phaseAt x.val)
  let right (y : Dom 1) := F.complexEmbedding (D.phaseAt y.val)
  let K : Matrix (Fin q) (Fin q) ℂ := Matrix.of (fun i j => F.complexEmbedding (D.core i j))
  let B := (D.dressedCrossTable 1).map qbarComplexEmbedding
  let A := (D.dressedCrossTable N).map qbarComplexEmbedding
  let H := (D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N)).map qbarComplexEmbedding
  have phaseLive (v : Fin (l+r)) : F.complexEmbedding (D.phaseAt v) ≠ 0 := by
    have power : F.complexEmbedding (D.phaseAt v) ^ D.period = 1 := by
      rw [← map_pow,D.phaseAt_pow,map_one]
    intro dead
    rw [dead,zero_pow D.period_pos.ne'] at power
    exact zero_ne_one power
  have coreRead (x : Dom 0) (y : Dom 1) :
      B x y = left x * K (row x) (col y) * right y := by
    change qbarComplexEmbedding (F.intoQbar (D.nativeTable x.val y.val) *
      ((1 : Qbarˣ) : Qbar)) = _
    rw [Units.val_one,mul_one]
    change F.complexEmbedding (D.nativeTable x.val y.val) = _
    rw [D.nativeTable_eq_class_mul_phases 0 x y,map_mul,map_mul]
    simp only [left,right,K,row,col,orientedCore,ite_true,Matrix.of_apply]
  have dressRead (x : Dom 0) (y : Dom 1) :
      A x y = B x y * qbarComplexEmbedding (N (x,y) : Qbar) := by
    change qbarComplexEmbedding (F.intoQbar (D.nativeTable x.val y.val) * (N (x,y) : Qbar)) =
      qbarComplexEmbedding (F.intoQbar (D.nativeTable x.val y.val) * ((1 : Qbarˣ) : Qbar)) * _
    rw [Units.val_one,mul_one,map_mul]
  have factor (x x' : Dom 0) (same : row x = row x') (y : Dom 1) :
      A x y = (left x / left x') * A x' y := by
    have tbl := relations.twin_constant D ((D.nativeTwins_iff_quotientClass 0 x x').mpr same) rfl (y := y)
    rw [dressRead,dressRead,coreRead,coreRead,same,tbl]
    have live : left x' ≠ 0 := phaseLive x'.val
    field_simp
  have gram : H = A * Aᴴ := by
    change ((D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N)).map qbarComplexEmbedding) = _
    rw [Matrix.map_mul,exactCrossAdjoint_complex]
  have gramFactor (x x' : Dom 0) (same : row x = row x') (y : Dom 0) :
      H x y = (left x / left x') * H x' y := by
    rw [gram]
    change (∑ a : Dom 1, A x a * star (A y a)) =
      (left x / left x') * ∑ a : Dom 1, A x' a * star (A y a)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [factor x x' same a,mul_assoc]
  choose representative keep using (D.quotientClass_surjective reduced 0)
  let v (i : Fin q) := C.phase (representative i) / left (representative i)
  have liftGauge (x : Dom 0) : C.rowSumChart.gauge x = left x * v (row x) := by
    have same : row x = row (representative (row x)) := (keep (row x)).symm
    have read := C.rowSumChart.gauge_eq_of_proportionalRows
      (left x / left (representative (row x))) (gramFactor x _ same)
    refine read.trans ?_
    change left x / left (representative (row x)) * C.phase (representative (row x)) =
      left x * (C.phase (representative (row x)) / left (representative (row x)))
    ring
  obtain ⟨u,unit⟩ := invertible
  let w := ((u⁻¹ : (Matrix (Fin q) (Fin q) ℂ)ˣ) : Matrix (Fin q) (Fin q) ℂ).mulVec v
  have preimage : K.mulVec w = v := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec,show K = ↑u from unit.symm,Units.mul_inv,Matrix.one_mulVec]
  obtain ⟨z,reads⟩ := exists_mulVec_of_phasedClassExpansion B K row col
    (D.quotientClass_surjective reduced 1) left right (fun y => phaseLive y.val) coreRead v w preimage
  have projected := C.rowSumChart.weightedTopProjection_mul_ne_zero B z
    (reads.trans (funext liftGauge).symm)
  rw [C.componentTopProjection_eq_weighted]
  exact projected

end SymPlGH.TwoSorted.TwinPhaseCompletionData
