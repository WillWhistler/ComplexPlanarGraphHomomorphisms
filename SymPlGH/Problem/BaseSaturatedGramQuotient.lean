module

public import SymPlGH.Problem.Dressed.DressedGramTopQuotient

/-!
# Removing a Laurent dressing from the saturated quotient

A zero-free projected reference proportional to the sample's
top projection differs by an algebraic unit. The saturated
relations retain the quotient after removing that scalar and
the dressing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Core SymPlGH.Bridge
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- A projective top gives a base saturated quotient. -/
theorem exists_baseSaturatedQuotient_of_projectiveTop
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    {shore : Fin 2} (large : 1 < Fintype.card (Dom shore))
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    {I : Type} [Fintype I]
    (C : GramComponentPhaseChart
      ((D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N)).map qbarComplexEmbedding) I)
    (baseTop : Dom 0 × Dom 1 → Qbarˣ)
    (projective : ∃ a : ℂ, ∀ p : Dom 0 × Dom 1,
      (C.componentTopProjection * (D.dressedCrossTable N).map qbarComplexEmbedding) p.1 p.2 =
        a * qbarComplexEmbedding (baseTop p : Qbar)) :
    ∃ target : Dom 0 × Dom 1 → Qbarˣ,
      D.RespectsActualCrossRelations target ∧
      ∀ p, (target p : Qbar) = D.dressedCrossTable 1 p.1 p.2 / (baseTop p : Qbar) := by
  obtain ⟨top,read,Q,saturated,quotient⟩ := D.exists_dressedTopProjectionSaturatedQuotient
    large N relations zeroFree notHard C
  obtain ⟨value,projection⟩ := projective
  let p₀ : Dom 0 × Dom 1 := ⟨Classical.choice inferInstance,Classical.choice inferInstance⟩
  let a := top p₀ / baseTop p₀
  have readScalar : qbarComplexEmbedding (a : Qbar) = value := by
    rw [show (a : Qbar) = (top p₀ : Qbar) / (baseTop p₀ : Qbar) from Units.val_div_eq_div_val _ _,
      map_div₀,read,projection,mul_div_cancel_right₀]
    exact (map_ne_zero qbarComplexEmbedding).mpr (Units.ne_zero _)
  have topRead (p : Dom 0 × Dom 1) : (top p : Qbar) = (a : Qbar) * (baseTop p : Qbar) := by
    apply qbarComplexEmbedding.injective
    rw [read,projection,map_mul,readScalar]
  let S := D.saturatedCrossSubgroup 0 1
  let scale : Dom 0 × Dom 1 → Qbarˣ := fun _ => a
  let target := scale * Q / N
  have scaleIn : scale ∈ S := D.const_respectsActualCrossRelations large a
  have QIn : Q ∈ S := saturated
  have NIn : N ∈ S := relations
  have actual : target ∈ S := S.div_mem (S.mul_mem scaleIn QIn) NIn
  refine ⟨target,actual,fun p => ?_⟩
  change (a * Q p / N p : Qbarˣ).val = _
  rw [Units.val_div_eq_div_val,Units.val_mul,quotient,topRead]
  let b := F.intoQbar (D.nativeTable p.1.val p.2.val)
  change (a : Qbar) * ((b * (N p : Qbar)) / ((a : Qbar) * (baseTop p : Qbar))) / (N p : Qbar) =
    (b * (1 : Qbar)) / (baseTop p : Qbar)
  have aLive : (a : Qbar) ≠ 0 := a.ne_zero
  have nLive : (N p : Qbar) ≠ 0 := (N p).ne_zero
  have bLive : (baseTop p : Qbar) ≠ 0 := (baseTop p).ne_zero
  field_simp

end SymPlGH.TwoSorted.TwinPhaseCompletionData
