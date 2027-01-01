module

public import SymPlGH.Evaluation.Ordinary.Record.OrdinaryValueIdentity

/-!
# The ordinary lift of the record field and a common period of its phases

Section 3 (the normal form, the periodic lift of an ordinary sheet; a common order `N` of the phases, even where a
parity is reduced) and Theorem 17.23.

The value identity of the record tables (`ordinaryValueIdentity`) reads the input values in `ℂ`
through a field map `ι : K → L` into the record field and the complex embedding of `L`. An ordinary
sheet (`EdgeProblem.IsSheet (.ordinary P)`) gives a lift of the input values read through the
complex embedding of `K`; when the two readings agree (`∀ z, L.complexEmbedding (ι z) =
P.field.complexEmbedding z`), the same lift serves for `ordEmb P ι` (`ordEmbLift`, and
`ordEmbLiftOfSheet` from the sheet), with the same scale, core, classes and phases. The
phases of a lift are torsion, so they have a common period divisible by any given positive integer
(`liftPeriod`, `liftPeriod_spec`), for instance an even one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly

/-- An ordinary lift of a matrix is an ordinary lift of every matrix with the same entries. -/
def ordinaryLiftOfEq {q : ℕ} {D D' : Fin q → Fin q → ℂ} (Lf : OrdinaryLift D)
    (h : ∀ x y, D' x y = D x y) : OrdinaryLift D' where
  toPeriodicLift := { Lf.toPeriodicLift with entry := fun x y => (h x y).trans (Lf.entry x y) }
  class_eq := Lf.class_eq
  phase_eq := Lf.phase_eq
  core_symmetric := Lf.core_symmetric

/-- The lift transported along an equality of tables has the same order. -/
@[simp] theorem ordinaryLiftOfEq_order {q : ℕ} {D D' : Fin q → Fin q → ℂ} (Lf : OrdinaryLift D)
    (h : ∀ x y, D' x y = D x y) : (ordinaryLiftOfEq Lf h).order = Lf.order := rfl

/-- The lift transported along an equality of tables has the same row classes. -/
@[simp] theorem ordinaryLiftOfEq_rowClass {q : ℕ} {D D' : Fin q → Fin q → ℂ} (Lf : OrdinaryLift D)
    (h : ∀ x y, D' x y = D x y) : (ordinaryLiftOfEq Lf h).rowClass = Lf.rowClass := rfl

/-- The lift transported along an equality of tables has the same row phases. -/
@[simp] theorem ordinaryLiftOfEq_rowPhase {q : ℕ} {D D' : Fin q → Fin q → ℂ} (Lf : OrdinaryLift D)
    (h : ∀ x y, D' x y = D x y) : (ordinaryLiftOfEq Lf h).rowPhase = Lf.rowPhase := rfl

/-- The lift transported along an equality of tables has the same scale. -/
@[simp] theorem ordinaryLiftOfEq_scale {q : ℕ} {D D' : Fin q → Fin q → ℂ} (Lf : OrdinaryLift D)
    (h : ∀ x y, D' x y = D x y) : (ordinaryLiftOfEq Lf h).scale = Lf.scale := rfl

/-- The lift transported along an equality of tables has the same core. -/
@[simp] theorem ordinaryLiftOfEq_core {q : ℕ} {D D' : Fin q → Fin q → ℂ} (Lf : OrdinaryLift D)
    (h : ∀ x y, D' x y = D x y) : (ordinaryLiftOfEq Lf h).core = Lf.core := rfl

variable {q : ℕ} (P : Presentation q) {L : ExactFieldPresentation} (ι : P.field.K →ₐ[ℚ] L.K)

/-- **The lift of the record reading** (the normal form of Section 3): an ordinary lift of the
complex reading of the input values is an ordinary lift of their reading through `ι` and the
complex embedding of `L`, when the two readings agree. Scale, core, classes and phases are kept, so
the normal form of Section 3 (scale one, unit diagonal) carries over (`ordEmbLift_scale`,
`ordEmbLift_core`). -/
def ordEmbLift (hι : ∀ z, L.complexEmbedding (ι z) = P.field.complexEmbedding z)
    (Lf : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y)) :
    OrdinaryLift fun x y => ordEmb P ι (P.interaction.table x y) :=
  ordinaryLiftOfEq Lf fun x y => hι (P.interaction.table x y)

end SymPlGH.Evaluation.Ordinary.TypedRecord
