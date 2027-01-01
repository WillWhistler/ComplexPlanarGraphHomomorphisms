module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueIdentity
public import SymPlGH.FiniteType.SheetAlgebra
public import SymPlGH.Evaluation.Parity.Moments

@[expose] public section

attribute [local simp] Function.swap

/-!
# The physical link from an ordinary lift

Theorem 17.23 (`U = S/√q`, the weights with their line normalizations),
Section 17. For an ordinary lift
`ι(M x y) = a β_x β_y H(C x, C y)` of the presentation, the edge matrix `U = a H / s` and the
weights `wt(ℓ, C) = W_C(ℓ.1) / κ(ℓ)` with the class moments `W_C(r) = Σ_{x ∈ C} β_x^r`
(`liftMoment`), satisfy the physical link with
`S = a H` (`physicalLink_of_lift`), for nonzero `s` and line normalizations, a common period `N`
of the phases and the single-vertex scalar with `single · (number of classes) = q`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly

variable {N : ℕ} {q : ℕ} (P : Presentation q) {L : ExactFieldPresentation}
  (ι' : P.field.K →+* ℂ) (κ' : L.K →+* ℂ)
  (Lf : OrdinaryLift fun x y => ι' (P.interaction.table x y))

/-- The edge matrix `a H / s` of the lift. -/
def liftU (s : L.K) (C D : Fin Lf.order) : ℂ := Lf.scale * Lf.core C D / κ' s

/-- The weights `W_C(ℓ.1) / κ(ℓ)` of the lift. -/
def liftWt (κ : LineLetter N → L.K) (ℓ : LineLetter N) (C : Fin Lf.order) : ℂ :=
  SymPlGH.Evaluation.Parity.liftMoment Lf C ℓ.1 / κ' (κ ℓ)

/-- **The physical link of an ordinary lift.** -/
theorem physicalLink_of_lift (s single : L.K) (κ : LineLetter N → L.K) (hs : κ' s ≠ 0)
    (hκ : ∀ ℓ, κ' (κ ℓ) ≠ 0) (hper : ∀ x, Lf.rowPhase x ^ N = 1)
    (hsingle : κ' single * (Lf.order : ℂ) = (q : ℂ)) :
    PhysicalLink P ι' κ' (liftU P ι' κ' Lf s) (liftWt P ι' κ' Lf κ) s single κ Lf.rowClass
      Lf.rowPhase (fun C D => Lf.scale * Lf.core C D) where
  table x y := by rw [Lf.entry' x y]; ring
  period := hper
  edge C D := by unfold liftU; field_simp
  weight ℓ C := by
    unfold liftWt SymPlGH.Evaluation.Parity.liftMoment
    rw [Finset.sum_filter]
    field_simp [hκ ℓ]
  single := hsingle
  symm C D := by
    unfold liftU
    have := congrFun (congrFun Lf.core_symmetric C) D
    simp only [Matrix.transpose_apply] at this
    rw [this]

end SymPlGH.Evaluation.Ordinary.TypedRecord
