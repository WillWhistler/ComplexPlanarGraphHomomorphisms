module

public import SymPlGH.Core.GramComponentProjectorPhase
public import SymPlGH.Core.QbarComponentPhaseGauge
public import SymPlGH.Problem.GramComponentCapNormalization

/-!
# Exact projection rows and caps on a physical component

A row of the top projector uses only its own support component.
Its algebraic phase gauge factors from every projected column;
dividing the original column by that read gives the physical
component size as the sum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.Core SymPlGH.Bridge
open SymPlGH.Statement (Qbar qbarComplexPhase)
open scoped Classical Matrix

variable {X Y I : Type} [Fintype X]

private theorem gramRowSupport_card
    (H : Matrix X X Qbar) (C : GramComponentPhaseChart (H.map qbarComplexEmbedding) I) (x : X) :
    (gramRowSupport H x).card = Fintype.card {y // C.component y = C.component x} := by
  rw [Fintype.card_subtype]
  congr 1
  ext y
  simp only [gramRowSupport,Finset.mem_filter,Finset.mem_univ,true_and]
  have support := (map_ne_zero qbarComplexEmbedding (a := H x y)).symm.trans (C.support x y)
  exact support.trans eq_comm

/-- The top Gram projection is, up to phases, the normalized indicator of each component. -/
theorem exists_qbarGramTopProjection_componentRead
    (H : Matrix X X Qbar) (C : GramComponentPhaseChart (H.map qbarComplexEmbedding) I) :
    ∃ phase : X → Qbarˣ, ∀ x y,
      qbarGramTopProjection H x y = if C.component x = C.component y then
        ((phase x / phase y : Qbarˣ) : Qbar) /
          (Fintype.card {z // C.component z = C.component x} : Qbar) else 0 := by
  obtain ⟨phase,read⟩ := exists_qbarComponentPhaseGauge H C
  refine ⟨phase,fun x y => ?_⟩
  unfold qbarGramTopProjection
  rw [read,gramRowSupport_card H C x]
  by_cases same : C.component x = C.component y <;> simp only [same,ite_true,ite_false,zero_div]

/-- Restricting the projector and a column to the component
leaves the projected entry at each of its rows unchanged. -/
theorem qbarGramTopProjection_restrict_mul
    (H : Matrix X X Qbar) (C : GramComponentPhaseChart (H.map qbarComplexEmbedding) I)
    (A : Matrix X Y Qbar) (i : I) (x : {x // C.component x = i}) (y : Y) :
    ((qbarGramTopProjection H).submatrix Subtype.val
        (Subtype.val : {x // C.component x = i} → X) *
      (A.submatrix (Subtype.val : {x // C.component x = i} → X) id)) x y =
    (qbarGramTopProjection H * A) x.val y := by
  obtain ⟨phase,read⟩ := exists_qbarGramTopProjection_componentRead H C
  change (∑ z : {x // C.component x = i}, qbarGramTopProjection H x.val z.val * A z.val y) =
    ∑ z : X, qbarGramTopProjection H x.val z * A z y
  rw [← Fintype.sum_subtype_add_sum_subtype (fun z => C.component z = i)]
  have outside (z : {x // C.component x ≠ i}) : qbarGramTopProjection H x.val z.val = 0 := by
    rw [read,ite_eq_right]
    intro eq
    exact z.property (eq.symm.trans x.property)
  simp only [outside,zero_mul,Finset.sum_const_zero,add_zero]

/-- Dividing by a zero-free projected column makes each physical
component sum equal to its number of colours. -/
theorem qbarGramTopProjection_component_cap
    (H : Matrix X X Qbar) (C : GramComponentPhaseChart (H.map qbarComplexEmbedding) I)
    (A : Matrix X Y Qbar) (nonzero : ∀ x y, (qbarGramTopProjection H * A) x y ≠ 0)
    (i : I) (y : Y) :
    (∑ x : {x // C.component x = i}, A x.val y / (qbarGramTopProjection H * A) x.val y) =
      (Fintype.card {x // C.component x = i} : Qbar) := by
  let S := {x // C.component x = i}
  let _ : Nonempty S := by obtain ⟨x,hx⟩ := C.onto i; exact ⟨⟨x,hx⟩⟩
  let P : Matrix S S Qbar := (qbarGramTopProjection H).submatrix Subtype.val Subtype.val
  let M := A.submatrix (Subtype.val : S → X) id
  have product (x : S) (j : Y) : (P * M) x j = (qbarGramTopProjection H * A) x.val j :=
    qbarGramTopProjection_restrict_mul H C A i x j
  obtain ⟨phase,read⟩ := exists_qbarGramTopProjection_componentRead H C
  have entry (x z : S) : P x z = (phase x.val : Qbar) /
      ((Fintype.card S : Qbar) * (phase z.val : Qbar)) := by
    change qbarGramTopProjection H x.val z.val = _
    rw [read,ite_eq_left (x.property.trans z.property.symm),x.property,
      Units.val_div_eq_div_val,div_div, mul_comm (phase z.val : Qbar)]
  have normal := gramComponent_normalized_cap M P (phase ∘ Subtype.val) entry
    (fun x j => (product x j).trans_ne (nonzero x.val j)) y
  simpa only [M,Matrix.submatrix_apply,id_eq,product] using normal

/-- The projected rows on a support component differ by the
fixed phase ratios of that component. -/
theorem exists_qbarGramTopProjection_componentRows
    (H : Matrix X X Qbar) (C : GramComponentPhaseChart (H.map qbarComplexEmbedding) I)
    (A : Matrix X Y Qbar) (i : I) :
    ∃ (phase : {x // C.component x = i} → Qbarˣ) (column : Y → Qbar),
      ∀ (x : {x // C.component x = i}) y,
        (qbarGramTopProjection H * A) x.val y = (phase x : Qbar) * column y := by
  obtain ⟨phase,read⟩ := exists_qbarGramTopProjection_componentRead H C
  let S := {x : X // C.component x = i}
  let P : Matrix S S Qbar := (qbarGramTopProjection H).submatrix Subtype.val Subtype.val
  let M := A.submatrix (Subtype.val : S → X) id
  let column (y : Y) := ∑ z : S, A z.val y / ((Fintype.card S : Qbar) * (phase z.val : Qbar))
  refine ⟨phase ∘ Subtype.val,column,fun x y => ?_⟩
  rw [← qbarGramTopProjection_restrict_mul H C A i x y]
  change (∑ z : S, P x z * A z.val y) = (phase x.val : Qbar) * column y
  rw [show column y = _ from rfl,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  change qbarGramTopProjection H x.val z.val * A z.val y = _
  rw [read,ite_eq_left (x.property.trans z.property.symm),x.property,Units.val_div_eq_div_val]
  ring

end SymPlGH.TwoSorted
