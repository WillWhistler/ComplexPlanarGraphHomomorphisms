module

public import SymPlGH.Core.QbarComponentPhaseGauge
public import SymPlGH.Problem.Dressed.DressedGramModulusCaps
public import SymPlGH.Problem.Paid.PaidComponentPhaseTorsion

/-!
# Finite-order phase ratios on a dressed Gram component

The exact phase label is adjoined by multiplicative
specialization. Original twin changes act by torsion on rows
of the Gram. The paid phase-cap obstruction then gives torsion
throughout every supported component.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.HomogeneousSourceOrientation
open SymPlGH.Statement (qbarComplexPhase)
open SymPlGH.Core SymPlGH.Bridge
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- Let the dressed component have a reduced zero-free core whose symmetric block presentation is
    not Turing hard, and let `N` respect the actual cross relations. Then on each side there are
    unit phases such that the complex phase of the dressed Gram entry at `(x, y)` is `phase x /
    phase y` within a Gram component and zero across components, and these ratios have finite
    order. -/
theorem exists_dressedComponentPhaseGauge_finiteOrder
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (side : Bool) {I : Type}
    (C : GramComponentPhaseChart ((D.dressedGramOn N side).map qbarComplexEmbedding) I) :
    ∃ phase : Dom (crossCapRoot side) → Qbarˣ,
      (∀ x y, qbarComplexPhase (D.dressedGramOn N side x y) =
        if C.component x = C.component y then ((phase x / phase y : Qbarˣ) : Qbar) else 0) ∧
      (∀ x y, C.component x = C.component y → IsOfFinOrder (phase x / phase y)) := by
  let H := D.dressedGramOn N side
  let tag := crossCapRoot side
  obtain ⟨phase,read⟩ := exists_qbarComponentPhaseGauge H C
  have twins (x y : Dom tag) (equal : D.NativeTwins tag x y) :
      C.component x = C.component y ∧ IsOfFinOrder (phase x / phase y) := by
    obtain ⟨a,torsion,scale⟩ := D.exists_dressedGramOn_twinRowFactor N relations side equal
    have sameRow : H x y = a * H y y := scale y
    have yy : H y y ≠ 0 := fun dead =>
      (C.support y y).mpr rfl (by change qbarComplexEmbedding (H y y) = 0; rw [dead,map_zero])
    have xy : H x y ≠ 0 := by
      rw [sameRow]
      exact mul_ne_zero torsion.isUnit.ne_zero yy
    have same := (C.support x y).mp ((map_ne_zero qbarComplexEmbedding).mpr xy)
    have diagonal : qbarComplexPhase (H y y) = 1 := by
      rw [read y y,ite_eq_left rfl,div_self',Units.val_one]
    have image : IsOfFinOrder (qbarComplexPhase (H x y)) := by
      rw [sameRow,map_mul,diagonal,mul_one]
      exact qbarComplexPhase.toMonoidHom.isOfFinOrder torsion
    rw [read x y,ite_eq_left same] at image
    exact ⟨same,Units.isOfFinOrder_val.mp image⟩
  obtain ⟨E,lift,b,M,B,base,_,label,liftRead,baseRead,baseTag,_,labelTag,_,coeffRead,⟨paid⟩⟩ :=
    D.exists_paidDressedGramCoefficient N relations side qbarComplexPhase
  exact ⟨phase,read,fun x y same => D.finiteOrder_ratio_of_paidComponentPhase reduced zeroFree notHard
    E lift.toRingHom liftRead M (fun i : Fin 0 => i.elim0) B emptyPolicies base baseRead baseTag paid
    label tag labelTag C.component phase (fun i j => (coeffRead i j).trans (read i j))
    twins x y same⟩

end SymPlGH.TwoSorted.TwinPhaseCompletionData
