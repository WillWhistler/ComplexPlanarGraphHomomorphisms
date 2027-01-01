module

public import SymPlGH.Evaluation.Symmetric.CentreCopyPoints

/-!
# Points of a neutral part inside the range of a grade projection

See Lemmas 17.19 and 17.16. Orthonormal points of an
object lie in the range of a projection `g` of trivial grade (`NeutralPin`) when each point is fixed by `g`, every
state fixed by `g` is fixed by the projection `P` onto the points, and `P` is closed under a product `μ`. Without a
fermion `P = g` (`NeutralPin.of_eq`); at a fermionic cut `g` also contains the odd part, which has no states. The
projection `P` lies in the range of `g` (`NeutralPin.proj_comp`), the points and their combinations are fixed by `g`
(`NeutralPin.coordPt`), and `P` commutes with every endomorphism commuting with a self-adjoint `g`
(`NeutralPin.comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

variable (d : MonoidalDagger Q) {V : Q} {k : ℕ} (u : Fin k → (𝟙_ Q ⟶ V))

/-- **Points of the neutral part in the range of a grade projection**: each point is fixed by `g`, every state fixed by
`g` is fixed by the projection onto the points, and the projection onto the points is closed under `μ`. -/
structure NeutralPin (g : V ⟶ V) (μ : V ⊗ V ⟶ V) : Prop where
  point : ∀ i, u i ≫ g = u i
  state : ∀ s : 𝟙_ Q ⟶ V, s ≫ g = s → s ≫ pointsProj d u = s
  mul : (pointsProj d u ⊗ₘ pointsProj d u) ≫ μ ≫ pointsProj d u = (pointsProj d u ⊗ₘ pointsProj d u) ≫ μ

variable {d u}

/-- **Orthonormal points whose projection is the grade projection** are the points of the neutral part in its range,
when the projection is closed under the product. -/
theorem NeutralPin.of_eq (horth : ∀ i j, u j ≫ d.adjoint (u i) = if i = j then 𝟙 _ else 0) {g : V ⟶ V}
    {μ : V ⊗ V ⟶ V} (h : pointsProj d u = g) (hμ : (g ⊗ₘ g) ≫ μ ≫ g = (g ⊗ₘ g) ≫ μ) : NeutralPin d u g μ where
  point i := by rw [← h]; exact point_comp_pointsProj horth i
  state s hs := by rw [h]; exact hs
  mul := by rw [h]; exact hμ

variable {g : V ⟶ V} {μ : V ⊗ V ⟶ V}

/-- The projection onto the points lies in the range of the grade projection. -/
theorem NeutralPin.proj_comp (hP : NeutralPin d u g μ) : pointsProj d u ≫ g = pointsProj d u := by
  rw [pointsProj, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, hP.point i]

/-- A combination of the points is fixed by the grade projection. -/
theorem NeutralPin.coordPt (hP : NeutralPin d u g μ) (x : Fin k → ℂ) : coordPt u x ≫ g = coordPt u x := by
  rw [coordPt_apply, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [Linear.smul_comp, hP.point i]

/-- A state fixed by the projection onto the points is fixed by the grade projection. -/
theorem NeutralPin.of_proj (hP : NeutralPin d u g μ) {s : 𝟙_ Q ⟶ V} (hs : s ≫ pointsProj d u = s) : s ≫ g = s := by
  rw [← hs, Category.assoc, hP.proj_comp]

/-- **The projection onto the points commutes with every endomorphism commuting with a self-adjoint grade
projection**: the images of the points stay in the range of the grade projection, hence in the span of the points,
and so do those of the adjoint. -/
theorem NeutralPin.comm (hP : NeutralPin d u g μ) (hg : d.adjoint g = g) {T : V ⟶ V} (hT : g ≫ T = T ≫ g) :
    pointsProj d u ≫ T = T ≫ pointsProj d u := by
  have key : ∀ T' : V ⟶ V, g ≫ T' = T' ≫ g → pointsProj d u ≫ T' ≫ pointsProj d u = pointsProj d u ≫ T' := by
    intro T' hT'
    rw [pointsProj, Preadditive.sum_comp, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Category.assoc, Category.assoc]
    congr 1
    rw [← Category.assoc]
    refine hP.state _ ?_
    rw [Category.assoc, ← hT', ← Category.assoc, hP.point i]
  have hTa : g ≫ d.adjoint T = d.adjoint T ≫ g := by
    have h := congrArg d.adjoint hT
    rw [d.adjoint_comp, d.adjoint_comp, hg] at h
    exact h.symm
  have h1 := key T hT
  have h2 := congrArg d.adjoint (key (d.adjoint T) hTa)
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, pointsProj_adjoint] at h2
  exact h1.symm.trans ((Category.assoc _ _ _).symm.trans h2)

end SymPlGH.Evaluation.Symmetric
