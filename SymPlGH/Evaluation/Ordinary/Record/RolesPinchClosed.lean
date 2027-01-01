module

public import SymPlGH.Evaluation.Ordinary.Record.RolesPinch
public import SymPlGH.Evaluation.Ordinary.OddExtraPinch

/-!
# The roles are passed by the aggregate probe, closed

Lemma 17.7 read on the probe, Lemmas 17.8 and 17.9. The split
tilde on `X` and the left action tilde on `Xᵛ` at the reference odd state `refPhi` are passed by the
aggregate probe (`splitTilde_pinchPasses`, `leftActDualTilde_pinchPasses`, with the nonzero scale
`√(evenLineNorm)`), so the physical coupons of all roles of correct parity other than the blocks are
passed by the aggregate probe (`rolesPass_pinch_lift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Frames
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} (P : Presentation q)
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

include hW₀ in
/-- The scale of the reference odd state is nonzero. -/
theorem refScale_ne_zero : ((Real.sqrt (evenLineNorm Lf r₀) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (evenLineNorm_pos Lf hW₀))

include scale hr₀ hrh₀ hW₀

/-- **The split tilde on `X` is passed by the aggregate probe** (Lemma 17.7 on the probe). -/
theorem splitTildePinchPasses_lift : SplitTildePinchPasses P Lf hdiag frt (r₀ := r₀) :=
  splitTilde_pinchPasses Lf hdiag scale frt hr₀ hrh₀ (refScale_ne_zero P Lf hW₀) hW₀

/-- **The left action tilde on `Xᵛ` is passed by the aggregate probe.** -/
theorem leftActTildePinchPasses_lift : LeftActTildePinchPasses P Lf hdiag frt (r₀ := r₀) :=
  leftActDualTilde_pinchPasses Lf hdiag scale frt hr₀ hrh₀ (refScale_ne_zero P Lf hW₀) hW₀

/-- **The roles of correct parity other than the blocks are passed by the aggregate probe** (Lemma 17.8). -/
theorem rolesPass_pinch_lift :
    RolesPass P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := Lf.period) (pinchChannel (liftAtoms Lf frt)) :=
  rolesPass_pinch_of_tildes P Lf hdiag scale frt hr₀ hrh₀ hW₀
    (splitTildePinchPasses_lift P Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (leftActTildePinchPasses_lift P Lf hdiag scale frt hr₀ hrh₀ hW₀)

end SymPlGH.Evaluation.Ordinary.TypedRecord
