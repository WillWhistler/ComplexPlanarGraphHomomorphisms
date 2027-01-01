module

public import SymPlGH.Paper.Witnesses.RankOneProgram
public import SymPlGH.Evaluation.Ordinary.OrderOne

/-!
# Core order one

Section 48, the case of a Hadamard factor of order one: at core order one the sole core entry
is absorbed into the scale, and the matrix has rank one over its coefficient
field. Pinned one-face evaluation follows from the closed form.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly

variable {q : ℕ}

/-- A lift of order one makes the matrix rank one over its coefficient
field: `M(x, y) = M(x₀, x₀)⁻¹ · M(x, x₀) · M(y, x₀)`. -/
theorem exists_rankOne_of_orderOne (P : Presentation q)
    (L : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
    (order : L.order = 1) :
    ∃ (c : P.field.K) (v : Fin q → P.field.K), ∀ x y, P.interaction.table x y = c * v x * v y := by
  classical
  have single : ∀ a b : Fin L.order, a = b := fun a b => by
    apply Fin.ext
    have := a.isLt
    have := b.isLt
    omega
  obtain ⟨x0⟩ : Nonempty (Fin q) := by
    have card := L.row_card ⟨0, L.order_pos⟩
    have : 0 < Fintype.card {x // L.rowClass x = ⟨0, L.order_pos⟩} := card ▸ L.rowSize_pos
    obtain ⟨⟨x, _⟩⟩ := Fintype.card_pos_iff.mp this
    exact ⟨x⟩
  set c := L.core (L.rowClass x0) (L.rowClass x0)
  have entry : ∀ x y, P.field.complexEmbedding (P.interaction.table x y) =
      L.scale * L.rowPhase x * L.rowPhase y * c := by
    intro x y
    rw [OrdinaryLift.entry' L, single (L.rowClass x) (L.rowClass x0),
      single (L.rowClass y) (L.rowClass x0)]
  have hc : c ≠ 0 := SymPlGH.Hardness.Ordinary.IsTorsion.ne_zero (L.core_torsion _ _)
  have hβ : ∀ x, L.rowPhase x ≠ 0 := fun x => SymPlGH.Hardness.Ordinary.IsTorsion.ne_zero
    (L.rowPhase_torsion x)
  set s := P.interaction.table x0 x0
  have hs : s ≠ 0 := by
    intro zero
    have := entry x0 x0
    rw [show P.interaction.table x0 x0 = 0 from zero, map_zero] at this
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero L.scale_ne_zero (hβ x0)) (hβ x0)) hc this.symm
  refine ⟨s⁻¹, fun x => P.interaction.table x x0, fun x y => ?_⟩
  apply P.field.complexEmbedding_injective
  simp only [map_mul, map_inv₀]
  rw [show s = P.interaction.table x0 x0 from rfl, entry, entry, entry, entry]
  have := L.scale_ne_zero
  have := hβ x0
  field_simp

/-- **Core order one** (Section 48): an ordinary presentation with a
lift of order one has pinned one-face evaluation. -/
theorem pinnedOneFaceEvaluation_of_orderOne (P : Presentation q)
    (L : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
    (order : L.order = 1) : PinnedOneFaceEvaluation P := by
  obtain ⟨c, v, h⟩ := exists_rankOne_of_orderOne P L order
  exact pinnedOneFaceEvaluation_of_rankOne P c v h

/-- The ordinary sheet of a presentation with a lift of order one has pinned
one-face evaluation. -/
theorem pinnedSheetEvaluation_ordinary_of_orderOne (P : Presentation q)
    (L : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
    (order : L.order = 1) : PinnedSheetEvaluation (.ordinary P) :=
  pinnedOneFaceEvaluation_of_orderOne P L order

end SymPlGH.Paper.Witnesses
