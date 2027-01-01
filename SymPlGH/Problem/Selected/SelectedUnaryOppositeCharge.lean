module

public import SymPlGH.Problem.Native.NativeUnarySupportIndicator

/-!
# The opposite-charge column of an actual finite-type unary

The reciprocal is taken after normalizing by one live entry of
the original mark. A positive power remains on the original shore
and reverses the compensated current.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.SelectedUnary

open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  (U : SelectedUnary R side)

/-- At the unmarked end of an original edge bundle the compensated
grade is the negative of its printed degree. -/
theorem grade_of_unmarked (unmarked : U.gadget.UnmarkedTerminals) :
    U.grade = -(boundaryVertexDegree U.gadget.input.graph.val (U.gadget.ports 0) :
      ZMod (R.shoreOrder side)) := by
  have bare : U.gadget.unaryRootWord = [] := by
    cases side with
    | false =>
      rcases root : U.gadget.ports 0 with v | v
      · rw [U.gadget.unaryRootWord_left v root]
        exact unmarked.1 v ⟨0,root⟩
      · exact Bool.noConfusion ((U.gadget.typed 0).symm.trans (congrArg shoreSide root))
    | true =>
      rcases root : U.gadget.ports 0 with v | v
      · exact Bool.noConfusion ((U.gadget.typed 0).symm.trans (congrArg shoreSide root))
      · rw [U.gadget.unaryRootWord_right v root]
        exact unmarked.2 v ⟨0,root⟩
  simp [grade,ResidueBoundaryGadget.unaryCurrent,bare,EffectiveProduct.markGrade]

/-- Realize the normalized reciprocal by actual copies of the
same unary, including its original zeros. In the complex embedding
this field column is the conjugate of the normalized state. -/
theorem exists_oppositeChargeConjugate
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 1 => side)).Finite) :
    Nonempty (PlacedUnaryField R side (-U.grade) (fun x => (U.normalized x)⁻¹)) ∧
      (∀ x, ‖P.field.complexEmbedding (U.normalized x)‖ =
        if U.gadget.tensor (fun _ => x.val) = 0 then 0 else 1) ∧
      (∀ x, P.field.complexEmbedding ((U.normalized x)⁻¹) =
        star (P.field.complexEmbedding (U.normalized x))) := by
  obtain ⟨period,positive,roots⟩ := U.exists_normalizedRoots finite
  let multiple := (2*period) * R.shoreOrder side
  have many : 1 < multiple := by
    have lower : 2 ≤ 2*period := by omega
    exact lt_of_lt_of_le (by decide)
      (lower.trans (Nat.le_mul_of_pos_right (2*period) (R.shoreOrder_pos side)))
  let n := multiple - 1
  have exactCount : n + 1 = multiple := Nat.sub_add_cancel (Nat.le_of_lt many)
  have pos : 0 < n := by omega
  let word := List.replicate n ()
  let grade := fun _ : Unit => U.grade
  let value := fun _ : Unit => U.normalized
  have charge : (word.map grade).sum = -U.grade := by
    have cycles : (multiple : ZMod (R.shoreOrder side)) = 0 := by
      simp only [multiple,Nat.cast_mul,ZMod.natCast_self,mul_zero]
    have cast : (n : ZMod (R.shoreOrder side)) + 1 = 0 := by
      rw [← Nat.cast_one,← Nat.cast_add,exactCount,cycles]
    change (List.replicate n () |>.map grade).sum = -U.grade
    rw [List.map_replicate,List.sum_replicate,nsmul_eq_mul,eq_neg_of_add_eq_zero_left cast,neg_mul,one_mul]
  have whole (x : UnmarkedUnary.Colour l r side) (root : U.normalized x ^ period = 1) :
      U.normalized x ^ multiple = 1 := by
    change U.normalized x ^ ((2*period)*R.shoreOrder side) = 1
    rw [mul_comm 2 period,pow_mul,pow_mul,root,one_pow,one_pow]
  have reciprocal (x : UnmarkedUnary.Colour l r side) :
      (word.map (fun i => value i x)).prod = (U.normalized x)⁻¹ := by
    simp only [word,List.map_replicate,List.prod_replicate,value]
    rcases (roots x).2 with h | h
    · rw [h,zero_pow pos.ne',inv_zero]
    · apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ,exactCount,whole x h]
  let placed := PlacedUnaryField.ofWordFamily grade value (fun _ => U.placement) word
  refine ⟨⟨charge ▸ (funext reciprocal) ▸ placed⟩,?_⟩
  constructor
  · intro x
    rcases (roots x).2 with h | h
    · simp only [h,map_zero,norm_zero,ite_eq_left ((roots x).1.mp h)]
    · have nz : U.normalized x ≠ 0 := by
        intro gone
        rw [gone,zero_pow positive.ne'] at h
        exact zero_ne_one h
      rw [ite_eq_right ((roots x).1.not.mp nz)]
      exact Complex.norm_eq_one_of_pow_eq_one
        (by rw [← map_pow,h,map_one]) positive.ne'
  · intro x
    rcases (roots x).2 with h | h
    · simp only [h,inv_zero,map_zero,star_zero]
    · rw [map_inv₀]
      change (P.field.complexEmbedding (U.normalized x))⁻¹ = star (P.field.complexEmbedding (U.normalized x))
      have root : (P.field.complexEmbedding (U.normalized x)) ^ period = 1 := by rw [← map_pow,h,map_one]
      have unit : ‖P.field.complexEmbedding (U.normalized x)‖ = 1 :=
        Complex.norm_eq_one_of_pow_eq_one root positive.ne'
      exact Complex.inv_eq_conj unit

end SymPlGH.TwoSorted.SelectedUnary
