module

public import SymPlGH.Evaluation.Ordinary.Record.PhysFrameEvaluation

/-!
# Theorem 17.23 (Table), as printed

For the record tables of Section 17 with any family of tags resolving the identity on every
letter (the labels of Section 17 are one such family), the value of every nonempty connected
input is the scalar `c(G)` times the sum over all tuples of tags of the table of its diagram:
`ι(Z(G)) = c(G) · ∑_z F(z)`. The role matrices, the zero case of nontrivial total charge and the
plane tree code are all discharged.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section17Table

open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Ordinary SymPlGH.Geometry

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

/-- **Theorem 17.23 (Table)**: for every nonempty connected input `G`,
`ι(Z(G)) = c(G) · ∑_z F(z)`, the sum running over all tuples of tags of the diagram of `G`. -/
theorem theorem_17_23_core (G : NonemptyConnectedPublicGraphInput) :
    R.ι (value P G.val.val) = physScalar T R G *
      ∑ z, (physTables T R).record
        (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) z := by
  rw [TypedRecordTables.record_sum]
  exact phys_value T R G

end SymPlGH.Paper.Section17Table
