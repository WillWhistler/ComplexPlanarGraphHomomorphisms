module

public import SymPlGH.Core.GramComponentProjectorTranspose
public import SymPlGH.Problem.Dressed.DressedLaurentGridAxes

@[expose] public section

attribute [local simp] Function.swap

/-!
# The two class transversals at the original block

The exact base projection is the same from the two shores. The
column calculation is the row calculation on the transpose, so
both use the original Laurent parameters and grid coordinates.
-/

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement
open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Core SymPlGH.Bridge
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
local notation "Dom" => crossDomains l r
local notation "GLeft(" N ")" => D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N)
local notation "GRight(" N ")" => exactCrossAdjoint (D.dressedCrossTable N) * D.dressedCrossTable N

set_option backward.isDefEq.respectTransparency false in
/-- Points in the same quotient class lie in the same component. -/
theorem dressedGramOn_component_eq_of_quotientClass
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (side : Bool) {I : Type}
    (C : GramComponentPhaseChart ((D.dressedGramOn N side).map qbarComplexEmbedding) I)
    (x y : Dom (crossCapRoot side)) (same : D.quotientClass x.val = D.quotientClass y.val) :
    C.component x = C.component y := by
  have twins := (D.nativeTwins_iff_quotientClass _ x y).mpr same
  obtain ⟨a,order,reads⟩ := D.exists_dressedGramOn_twinRowFactor N relations side twins
  apply (C.support x y).mp
  have diagonal : D.dressedGramOn N side y y ≠ 0 :=
    (map_ne_zero qbarComplexEmbedding).mp ((C.support y y).mpr rfl)
  exact (map_ne_zero qbarComplexEmbedding).mpr ((reads y).trans_ne
    (mul_ne_zero order.isUnit.ne_zero diagonal))

set_option backward.isDefEq.respectTransparency false in
/-- Class equivalences for the dressed base grid exist. -/
theorem exists_dressedBaseGridClassEquivs_core
    [Nonempty (Dom 0)] [Nonempty (Dom 1)] {I J : Type} {d : ℕ}
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (L : GramComponentPhaseChart (GLeft(N).map qbarComplexEmbedding) I)
    (R : GramComponentPhaseChart (GRight(N).map qbarComplexEmbedding) J)
    (target : Dom 0 × Dom 1 → Qbarˣ) (targetRelations : D.RespectsActualCrossRelations target)
    (baseLive : ∀ x y, (qbarGramTopProjection GLeft(N) * D.dressedCrossTable 1) x y ≠ 0)
    (intertwine : qbarGramTopProjection GLeft(N) * D.dressedCrossTable 1 =
      D.dressedCrossTable 1 * qbarGramTopProjection GRight(N))
    (targetRead : ∀ x y, (target (x,y) : Qbar) = D.dressedCrossTable 1 x y /
      (qbarGramTopProjection GLeft(N) * D.dressedCrossTable 1) x y)
    (leftSite : Dom 0 → Cube d) (rightSite : Dom 1 → Cube d)
    (leftOnto : Function.Surjective leftSite) (rightOnto : Function.Surjective rightSite)
    (scale : Qbar) (scaleLive : scale ≠ 0) (parameter : Fin d → Qbar)
    (shape : ∀ x y, (target (x,y) : Qbar) =
      scale * cubeCoordinateProduct parameter (leftSite x) (rightSite y)) :
    (∀ j, parameter j ≠ -1) ∧
      ∃ (left : Fin q ≃ I × Cube (Fintype.card (ActiveIsingAxes parameter)))
        (right : Fin q ≃ J × Cube (Fintype.card (ActiveIsingAxes parameter))),
        (∀ x : Dom 0, left (D.quotientClass x.val) =
          (L.component x,isingActiveSite parameter (leftSite x))) ∧
        (∀ y : Dom 1, right (D.quotientClass y.val) =
          (R.component y,isingActiveSite parameter (rightSite y))) := by
  let B := D.dressedCrossTable 1
  let G := GRight(N)
  have leftReflect (x y : Dom 0) (a : Qbarˣ) (reads : ∀ t, B x t = (a : Qbar) * B y t) :
      D.quotientClass x.val = D.quotientClass y.val := by
    apply (D.nativeTwins_iff_quotientClass 0 x y).mp
    apply D.nativeTwins_of_proportionalRows reduced zeroFree
    refine ⟨qbarComplexEmbedding (a : Qbar),(map_ne_zero qbarComplexEmbedding).mpr a.ne_zero,fun t => ?_⟩
    change qbarComplexEmbedding (F.intoQbar (D.nativeTable x.val t.val)) =
      qbarComplexEmbedding (a : Qbar) * qbarComplexEmbedding (F.intoQbar (D.nativeTable y.val t.val))
    simpa only [B,dressedCrossTable,Matrix.of_apply,Pi.one_apply,Units.val_one,mul_one,map_mul] using
      congrArg qbarComplexEmbedding (reads t)
  have rightReflect (x y : Dom 1) (a : Qbarˣ) (reads : ∀ t, Bᵀ x t = (a : Qbar) * Bᵀ y t) :
      D.quotientClass x.val = D.quotientClass y.val := by
    apply (D.nativeTwins_iff_quotientClass 1 x y).mp
    apply D.nativeTwins_of_proportionalColumns reduced zeroFree
    refine ⟨qbarComplexEmbedding (a : Qbar),(map_ne_zero qbarComplexEmbedding).mpr a.ne_zero,fun t => ?_⟩
    change qbarComplexEmbedding (F.intoQbar (D.nativeTable t.val x.val)) =
      qbarComplexEmbedding (a : Qbar) * qbarComplexEmbedding (F.intoQbar (D.nativeTable t.val y.val))
    simpa only [B,Matrix.transpose_apply,dressedCrossTable,Matrix.of_apply,Pi.one_apply,
      Units.val_one,mul_one,map_mul] using congrArg qbarComplexEmbedding (reads t)
  have leftNeutral (x y : Dom 0) (eq : D.quotientClass x.val = D.quotientClass y.val) (t : Dom 1) :
      B x t / (qbarGramTopProjection GLeft(N) * B) x t =
        B y t / (qbarGramTopProjection GLeft(N) * B) y t := by
    rw [← targetRead x t, ← targetRead y t,
      targetRelations.twin_constant D ((D.nativeTwins_iff_quotientClass 0 x y).mpr eq) rfl]
  have rightProjection : qbarGramTopProjection Gᵀ * Bᵀ =
      (qbarGramTopProjection GLeft(N) * B)ᵀ := by
    rw [qbarGramTopProjection_transpose G R, ← Matrix.transpose_mul, intertwine]
  have normSymm (x y : Dom 1) : ‖(G.map qbarComplexEmbedding) y x‖ =
      ‖(G.map qbarComplexEmbedding) x y‖ := by
    have hermitian : (G.map qbarComplexEmbedding).IsHermitian := by
      change ((exactCrossAdjoint (D.dressedCrossTable N) * D.dressedCrossTable N).map
        qbarComplexEmbedding).IsHermitian
      rw [Matrix.map_mul,exactCrossAdjoint_complex]
      exact Matrix.isHermitian_conjTranspose_mul_self _
    rw [← hermitian.apply x y, norm_star]
  let RT : GramComponentPhaseChart (Gᵀ.map qbarComplexEmbedding) J := R.transpose normSymm
  have rightNeutral (x y : Dom 1) (eq : D.quotientClass x.val = D.quotientClass y.val) (t : Dom 0) :
      Bᵀ x t / (qbarGramTopProjection Gᵀ * Bᵀ) x t =
        Bᵀ y t / (qbarGramTopProjection Gᵀ * Bᵀ) y t := by
    rw [rightProjection,Matrix.transpose_apply,Matrix.transpose_apply,Matrix.transpose_apply,
      Matrix.transpose_apply, ← targetRead t x, ← targetRead t y,
      targetRelations.twin_constant D rfl ((D.nativeTwins_iff_quotientClass 1 x y).mpr eq)]
  have rightRead (y : Dom 1) (x : Dom 0) :
      Bᵀ y x / (qbarGramTopProjection Gᵀ * Bᵀ) y x =
        scale * cubeCoordinateProduct parameter (rightSite y) (leftSite x) := by
    rw [rightProjection,Matrix.transpose_apply,Matrix.transpose_apply,← targetRead x y,shape x y]
    congr 1
    unfold cubeCoordinateProduct
    refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases same : leftSite x i = rightSite y i
    · simp only [ite_eq_left same,ite_eq_left same.symm]
    · simp only [ite_eq_right same,ite_eq_right (Ne.symm same)]
  obtain ⟨hLeft, left, leftRead⟩ := exists_projectedGramGridClassEquiv
    GLeft(N) L B baseLive (fun x => D.quotientClass x.val)
    (D.quotientClass_surjective reduced 0)
    (fun x y h => D.dressedGramOn_component_eq_of_quotientClass N relations false L x y h)
    leftReflect leftNeutral leftSite rightSite rightOnto scale scaleLive parameter
    (fun x y => (targetRead x y).symm.trans (shape x y))
  obtain ⟨_, right, readRight⟩ := exists_projectedGramGridClassEquiv Gᵀ RT Bᵀ
    (fun y x => by rw [rightProjection]; exact baseLive x y) (fun y => D.quotientClass y.val)
    (D.quotientClass_surjective reduced 1)
    (fun x y h => D.dressedGramOn_component_eq_of_quotientClass N relations true R x y h)
    rightReflect rightNeutral rightSite leftSite leftOnto scale scaleLive parameter rightRead
  exact ⟨hLeft,left,right,leftRead,readRight⟩

end SymPlGH.TwoSorted.TwinPhaseCompletionData
