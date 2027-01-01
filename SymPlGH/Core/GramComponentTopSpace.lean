module

public import SymPlGH.Core.GramComponentRowSumSpace

/-!
# Top eigenvalue and component count on the two Gram shores

Each phase chart has one positive cap. The cap is a largest
eigenvalue with exactly one independent vector per component.
The two rectangular Gram products have the same top eigenvalue
and therefore the same number of components.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core

open Module.End
open scoped Classical Matrix

variable {X Y I J : Type} [Fintype X] [Fintype Y]

/-- A phase factorization of the actual modulus of each component. -/
structure GramComponentPhaseChart (H : Matrix X X ℂ) (I : Type) where
  component : X → I
  onto : Function.Surjective component
  phase : X → ℂ
  unitPhase : ∀ x, phase x * star (phase x) = 1
  phased : ∀ x y, H x y = phase x * (‖H x y‖ : ℂ) * star (phase y)
  support : ∀ x y, H x y ≠ 0 ↔ component x = component y
  cap : ℝ
  positiveCap : 0 < cap
  rowCap : ∀ x, (∑ y, ‖H x y‖) = cap

namespace GramComponentPhaseChart

variable {H : Matrix X X ℂ} (C : GramComponentPhaseChart H I)

/-- Every eigenvalue of the Gram matrix has norm at most the cap. -/
theorem norm_eigenvalue_le (value : ℂ) (u : X → ℂ) (live : u ≠ 0)
    (eigen : H.mulVec u = value • u) : ‖value‖ ≤ C.cap :=
  norm_eigenvalue_le_gauged_rowSum H (fun x y => ‖H x y‖) C.phase C.unitPhase C.phased
    C.cap (fun _ _ => norm_nonneg _) C.rowCap value u live eigen

/-- A vector is an eigenvector of the Gram block at the cap value exactly when its dephased entries
    are constant on each component. -/
theorem atCap_iff (u : X → ℂ) :
    H.mulVec u = (C.cap : ℂ) • u ↔
      ∀ x y, C.component x = C.component y → star (C.phase x) * u x = star (C.phase y) * u y :=
  gaugedRowSumEigenvector_iff H (fun x y => ‖H x y‖) C.phase C.unitPhase C.phased C.component
    C.cap (fun _ _ => norm_nonneg _) C.rowCap
    (fun x y => norm_pos_iff.trans (C.support x y)) u

/-- The Gram matrix has a nonzero eigenvector at the cap. -/
theorem exists_atCap [Nonempty X] : ∃ v : X → ℂ, v ≠ 0 ∧ H.mulVec v = (C.cap : ℂ) • v := by
  refine ⟨C.phase, ?_, (C.atCap_iff _).mpr ?_⟩
  · intro zero
    have dead := congrFun zero (Classical.choice inferInstance)
    exact (by simpa [dead] using C.unitPhase (Classical.choice inferInstance) : False)
  · intro x y _
    rw [mul_comm _ (C.phase x), mul_comm _ (C.phase y), C.unitPhase, C.unitPhase]

/-- Read a top eigenvector by one complex coefficient per genuine
component. -/
def capSpaceEquiv : eigenspace (Matrix.toLin' H) (C.cap : ℂ) ≃ₗ[ℂ] (I → ℂ) :=
  gaugedComponentEigenspaceEquiv H (fun x y => ‖H x y‖) C.phase C.unitPhase C.phased C.component
    C.onto C.cap (fun _ _ => norm_nonneg _) C.rowCap (fun x y => norm_pos_iff.trans (C.support x y))

/-- A unit phase gauge needs no amplitude compensation. -/
def rowSumChart : GramComponentRowSumChart H I where
  component := C.component
  onto := C.onto
  gauge := C.phase
  gaugeLive x := gauge_ne_zero_of_unit _ (C.unitPhase x)
  kernel x y := ‖H x y‖
  nonnegative _ _ := norm_nonneg _
  support x y := norm_pos_iff.trans (C.support x y)
  read x y := (C.phased x y).trans (by rw [star_eq_inv_of_unitGauge _ (C.unitPhase y)])
  cap := C.cap
  positiveCap := C.positiveCap
  rowCap := C.rowCap

end GramComponentPhaseChart

/-- The two Gram matrices of a matrix have the same cap. -/
theorem gramComponentCaps_eq [Nonempty X] [Nonempty Y]
    (D : Matrix X Y ℂ) (left : GramComponentPhaseChart (D * Dᴴ) I)
    (right : GramComponentPhaseChart (Dᴴ * D) J) :
    left.cap = right.cap :=
  gramSimilarityCaps_eq D left.rowSumChart right.rowSumChart

/-- The two Gram matrices of a matrix have the same number of top components. -/
theorem gramComponentCount_eq [Nonempty X] [Nonempty Y] [Fintype I] [Fintype J]
    (D : Matrix X Y ℂ) (left : GramComponentPhaseChart (D * Dᴴ) I)
    (right : GramComponentPhaseChart (Dᴴ * D) J) :
    Fintype.card I = Fintype.card J :=
  gramSimilarityComponentCount_eq D left.rowSumChart right.rowSumChart

end SymPlGH.Core
