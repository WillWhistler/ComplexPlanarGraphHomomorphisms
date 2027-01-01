module

public import SymPlGH.Problem.Paid.PaidDressedGramCoefficient
public import SymPlGH.Problem.OverfieldSameShoreCaps
public import SymPlGH.Problem.Dressed.DressedGramDiagonal
public import SymPlGH.Problem.Actual.ActualCrossTwinResponse
public import SymPlGH.Statement.QbarNormPhase

/-!
# Constant row sums of the Gram modulus

Twin changes multiply each dressed row or column by a root of
unity. The corresponding Gram norm row is invariant. A paid
modulus pendant then forces one positive sum on the shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TypedPendant
open SymPlGH.Statement (qbarConj qbarComplexNorm qbarComplexNorm_embed)
open SymPlGH.Bridge
open PlanarHom.HomogeneousSourceOrientation
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

/-- Twin rows of the dressed cross table differ by a root of unity factor. -/
theorem exists_dressedTwinRowFactor
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    {x x' : Dom 0} (twins : D.NativeTwins 0 x x') :
    ∃ a : Qbar, IsOfFinOrder a ∧ ∀ y, D.dressedCrossTable N x y = a * D.dressedCrossTable N x' y := by
  obtain ⟨a,torsion,row,_⟩ := D.nativeTable_twinResponse 0 x x' twins
  refine ⟨F.intoQbar a, F.intoQbar.toMonoidHom.isOfFinOrder torsion, fun y => ?_⟩
  change F.intoQbar (D.nativeTable x.val y.val) * (N (x,y) : Qbar) =
    F.intoQbar a * (F.intoQbar (D.nativeTable x'.val y.val) * (N (x',y) : Qbar))
  first | rw [row, map_mul, relations.twin_constant D twins rfl, mul_assoc] | (rw [row]; dsimp only; rw [map_mul, relations.twin_constant D twins rfl, mul_assoc])

/-- Twin columns of the dressed cross table differ by a root of unity factor. -/
theorem exists_dressedTwinColumnFactor
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    {y y' : Dom 1} (twins : D.NativeTwins 1 y y') :
    ∃ a : Qbar, IsOfFinOrder a ∧ ∀ x, D.dressedCrossTable N x y = a * D.dressedCrossTable N x y' := by
  obtain ⟨a,torsion,_,column⟩ := D.nativeTable_twinResponse 1 y y' twins
  refine ⟨F.intoQbar a, F.intoQbar.toMonoidHom.isOfFinOrder torsion, fun x => ?_⟩
  change F.intoQbar (D.nativeTable x.val y.val) * (N (x,y) : Qbar) =
    F.intoQbar a * (F.intoQbar (D.nativeTable x.val y'.val) * (N (x,y') : Qbar))
  rw [column, map_mul, relations.twin_constant D rfl twins, mul_assoc]

private theorem norm_qbar_torsion {a : Qbar} (torsion : IsOfFinOrder a) :
    ‖qbarComplexEmbedding a‖ = 1 := by
  obtain ⟨n,positive,exactPower⟩ := isOfFinOrder_iff_pow_eq_one.mp torsion
  apply Complex.norm_eq_one_of_pow_eq_one _ positive.ne'
  rw [← map_pow, exactPower, map_one]

set_option backward.isDefEq.respectTransparency false in
/-- Twin rows of the dressed Gram matrix differ by a root of unity factor. -/
theorem exists_dressedGramOn_twinRowFactor
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (side : Bool) {x x' : Dom (crossCapRoot side)}
    (twins : D.NativeTwins (crossCapRoot side) x x') :
    ∃ a : Qbar, IsOfFinOrder a ∧
      ∀ y, D.dressedGramOn N side x y = a * D.dressedGramOn N side x' y := by
  let A := D.dressedCrossTable N
  cases side
  · obtain ⟨a,torsion,scale⟩ := D.exists_dressedTwinRowFactor N relations twins
    refine ⟨a,torsion,fun y => ?_⟩
    change (∑ i : Dom 1, A x i * exactCrossAdjoint A i y) =
      a * ∑ i : Dom 1, A x' i * exactCrossAdjoint A i y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have atI : A x i = a * A x' i := scale i
    rw [atI,mul_assoc]
  · obtain ⟨a,torsion,scale⟩ := D.exists_dressedTwinColumnFactor N relations twins
    have conjugateTorsion : IsOfFinOrder (qbarConj a) := qbarConj.toMonoidHom.isOfFinOrder torsion
    refine ⟨qbarConj a,conjugateTorsion,fun y => ?_⟩
    change (∑ i : Dom 0, exactCrossAdjoint A x i * A i y) =
      qbarConj a * ∑ i : Dom 0, exactCrossAdjoint A x' i * A i y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change qbarConj (A i x) * A i y = qbarConj a * (qbarConj (A i x') * A i y)
    have atI : A i x = a * A i x' := scale i
    rw [atI,map_mul,mul_assoc]

/-- Twin rows have the same dressed Gram modulus. -/
theorem dressedGramOn_modulus_twinRows
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (side : Bool) (x x' y : Dom (crossCapRoot side))
    (twins : D.NativeTwins (crossCapRoot side) x x') :
    ‖qbarComplexEmbedding (D.dressedGramOn N side x y)‖ =
      ‖qbarComplexEmbedding (D.dressedGramOn N side x' y)‖ := by
  obtain ⟨a,torsion,scale⟩ := D.exists_dressedGramOn_twinRowFactor N relations side twins
  rw [scale y,map_mul,norm_mul,norm_qbar_torsion torsion,one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- The modulus caps of the dressed Gram matrix are constant. -/
theorem dressedGramOn_modulusCaps_constant
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N) (side : Bool) :
    ∃ capValue : ℝ, 0 < capValue ∧ ∀ x : Dom (crossCapRoot side),
      (∑ y : Dom (crossCapRoot side), ‖qbarComplexEmbedding (D.dressedGramOn N side x y)‖) = capValue := by
  let tag := crossCapRoot side
  let gram := D.dressedGramOn N side
  let S (x y : Dom tag) := ‖qbarComplexEmbedding (gram x y)‖
  have positiveDiag (x : Dom tag) : 0 < S x x := by
    obtain ⟨⟨a,posA,readA⟩,⟨b,posB,readB⟩⟩ := D.dressedCrossGram_constantDiagonal reduced zeroFree notHard N relations
    cases side
    · have exactRead : qbarComplexEmbedding (gram x x) = (a : ℂ) := by
        change ((D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N)).map qbarComplexEmbedding) x x = _
        rw [Matrix.map_mul, exactCrossAdjoint_complex]
        exact readA x
      change 0 < ‖qbarComplexEmbedding (gram x x)‖
      rw [exactRead, Complex.norm_of_nonneg posA.le]
      exact posA
    · have exactRead : qbarComplexEmbedding (gram x x) = (b : ℂ) := by
        change ((exactCrossAdjoint (D.dressedCrossTable N) * D.dressedCrossTable N).map qbarComplexEmbedding) x x = _
        rw [Matrix.map_mul, exactCrossAdjoint_complex]
        exact readB x
      change 0 < ‖qbarComplexEmbedding (gram x x)‖
      rw [exactRead, Complex.norm_of_nonneg posB.le]
      exact posB
  have positive (x : Dom tag) : 0 < ∑ y, S x y :=
    Finset.sum_pos' (fun y _ => norm_nonneg _) ⟨x,Finset.mem_univ _,positiveDiag x⟩
  have twin (x y : Dom tag) (same : D.NativeTwins tag x y) :
      (∑ z, S x z) = ∑ z, S y z := by
    exact Finset.sum_congr rfl (fun z _ => D.dressedGramOn_modulus_twinRows N relations side x y z same)
  obtain ⟨E,lift,b,M,B,base,_,modulus,liftRead,baseRead,baseTag,_,placed,_,read,⟨paid⟩⟩ :=
    D.exists_paidDressedGramCoefficient N relations side qbarComplexNorm
  have entry (x y : Dom tag) : E.complexEmbedding (M modulus x.val y.val) = (S x y : ℂ) := by
    change qbarComplexEmbedding (E.intoQbar (M modulus x.val y.val)) = _
    rw [read,qbarComplexNorm_embed]
  have inhabited : Nonempty (Dom tag) := by cases side <;> assumption
  let x₀ := Classical.choice inhabited
  refine ⟨∑ z, S x₀ z, positive x₀, fun x => ?_⟩
  exact D.eq_of_overfieldPaidSameShoreCap_positive reduced zeroFree notHard E lift.toRingHom liftRead
    M (fun i : Fin 0 => i.elim0) B emptyPolicies base baseRead baseTag paid modulus tag placed
    S entry (fun _ _ => norm_nonneg _) twin x x₀ (positive x) (positive x₀)

end SymPlGH.TwoSorted.TwinPhaseCompletionData
