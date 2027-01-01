module

public import SymPlGH.Literature.CompactOpeningSourceInclusion
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Positivity of the maximal completion

The maximal norm sees every Hilbert representation. The adjoint
square and its scalar complement are positive in each such
representation, so the norm bound on the complement proves
positivity in the completed endomorphism algebra.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ComplexDagger

open CategoryTheory UniformSpace

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
variable (d : ComplexDagger C)
  (bounds : ∀ {X Y : C} (f : X ⟶ Y), ∃ r : ℝ, d.SquareBound f r)

include bounds in
private theorem norm_completedSquare_complement_le {X Y : C} (f : X ⟶ Y) :
    let a := f ≫ d.adjoint f
    let r := maximalNorm.{u,v,v} d a
    maximalNorm.{u,v,v} d ((r : ℂ) • 𝟙 X - a) ≤ r := by
  let a := f ≫ d.adjoint f
  let r := maximalNorm.{u,v,v} d a
  have hr : 0 ≤ r := maximalNorm_nonneg d bounds a
  apply maximalNorm_le_of_forall
  intro R
  let H := R.obj X →L[ℂ] R.obj X
  have pos : 0 ≤ R.map a := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    change (R.map (f ≫ d.adjoint f)).IsPositive
    rw [R.map_comp, R.map_adjoint]
    exact (R.map f).isPositive_adjoint_comp_self
  have le : R.map a ≤ algebraMap ℝ H r :=
    (CStarAlgebra.norm_le_iff_le_algebraMap _ hr pos).mp (norm_map_le_maximalNorm d bounds R a)
  have adm : ‖algebraMap ℝ H r - R.map a‖ ≤ r :=
    (CStarAlgebra.norm_le_iff_le_algebraMap _ hr (sub_nonneg.mpr le)).mpr (sub_le_self _ pos)
  have mapComplement : R.map ((r : ℂ) • 𝟙 X - a) = algebraMap ℝ H r - R.map a := by
    rw [map_sub, map_smul, R.map_id, IsScalarTower.algebraMap_apply ℝ ℂ H, Algebra.algebraMap_eq_smul_one]
    rfl
  rwa [mapComplement]

variable (N : CStarNorm d)
  (isMaximal : ∀ {X Y : C} (f : X ⟶ Y), N.homNorm X Y f = maximalNorm.{u,v,v} d f)

noncomputable local instance (X : C) : CStarAlgebra (N.CompletedEnd X) :=
  N.completedEndCStarAlgebra X

noncomputable local instance (X : C) : PartialOrder (N.CompletedEnd X) := CStarAlgebra.spectralOrder _
local instance (X : C) : StarOrderedRing (N.CompletedEnd X) := CStarAlgebra.spectralOrderedRing _

include bounds isMaximal in
/-- The adjoint square of an algebraic arrow is positive in the completed
endomorphism algebra. -/
private theorem completed_embedSquare_nonneg {X Y : C} (f : X ⟶ Y) :
    0 ≤ End.of (N.toCompleted.map (f ≫ d.adjoint f)) := by
  let a : N.CompletedEnd X := End.of (N.toCompleted.map (f ≫ d.adjoint f))
  let r := maximalNorm.{u,v,v} d (f ≫ d.adjoint f)
  have ha : IsSelfAdjoint a := by
    apply End.ext
    change N.completedAdjoint (N.embed (f ≫ d.adjoint f)) = N.embed (f ≫ d.adjoint f)
    rw [N.completedAdjoint_embed, d.adjoint_comp, d.adjoint_adjoint]
  let c := algebraMap ℝ (N.CompletedEnd X) r
  have hc : IsSelfAdjoint c := IsSelfAdjoint.algebraMap _ (by rfl : IsSelfAdjoint r)
  have eq : c - a = End.of (N.toCompleted.map ((r : ℂ) • 𝟙 X - f ≫ d.adjoint f)) := by
    apply End.ext
    change c.asHom - N.toCompleted.map (f ≫ d.adjoint f) = _
    have hs : c.asHom = (r : ℂ) • 𝟙 (N.toCompleted.obj X) := by
      change (algebraMap ℝ (N.CompletedEnd X) r).asHom = _
      rw [IsScalarTower.algebraMap_apply ℝ ℂ (N.CompletedEnd X), Algebra.algebraMap_eq_smul_one]
      rfl
    rw [hs, N.toCompleted.map_sub, N.toCompleted.map_smul, N.toCompleted.map_id]
  have hn : ‖c - a‖ ≤ r := by
    rw [eq]
    change ‖N.embed ((r : ℂ) • 𝟙 X - f ≫ d.adjoint f)‖ ≤ r
    rw [N.norm_embed, isMaximal]
    exact norm_completedSquare_complement_le d bounds f
  have hle : c - a ≤ c :=
    ((hc.sub ha).le_algebraMap_norm_self).trans (algebraMap_mono _ hn)
  exact (sub_le_self_iff c).mp hle

include bounds isMaximal in
private theorem completed_adjointSquare_nonneg {X Y : C} (f : N.toCompleted.obj X ⟶ N.toCompleted.obj Y) :
    0 ≤ End.of (f ≫ N.dagger.adjoint f) := by
  change 0 ≤ (End.of (N.completedComp (X := X) (Y := Y) (Z := X) f (N.completedAdjoint f)) : N.CompletedEnd X)
  induction f using Completion.induction_on with
  | hp =>
      have closed : IsClosed (Set.Ici (0 : N.CompletedEnd X)) := isClosed_Ici
      have hElem : Isometry (End.of : (N.toCompleted.obj X ⟶ N.toCompleted.obj X) → N.CompletedEnd X) :=
        Isometry.of_dist_eq (fun _ _ => rfl)
      exact closed.preimage (hElem.continuous.comp
        ((N.completedComp (X := X) (Y := Y) (Z := X)).continuous.clm_apply
          (N.completedAdjoint (X := X) (Y := Y)).continuous))
  | ih f =>
      change X ⟶ Y at f
      change 0 ≤ (End.of (N.completedComp (X := X) (Y := Y) (Z := X) (N.embed f)
        (N.completedAdjoint (N.embed f))) : N.CompletedEnd X)
      rw [N.completedAdjoint_embed, N.completedComp_embed]
      exact completed_embedSquare_nonneg d bounds N isMaximal f

include bounds isMaximal in
private theorem completed_adjointSquare_exists {X Y : C} (f : N.toCompleted.obj X ⟶ N.toCompleted.obj Y) :
    ∃ g : N.toCompleted.obj X ⟶ N.toCompleted.obj X, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g := by
  obtain ⟨g, hg⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (completed_adjointSquare_nonneg d bounds N isMaximal f)
  exact ⟨g.asHom, congrArg End.asHom hg⟩

variable (rows : ∀ X : C, RowState d X)

local notation "M" => maximalCStarNorm d bounds rows

/-- Positivity in the maximal completion supplies an endomorphism square
on the source of every arrow. -/
theorem maximalCompletion_adjointSquare_exists {X Y : (M).Completed} (f : X ⟶ Y) :
    ∃ g : X ⟶ X, f ≫ (M).dagger.adjoint f = g ≫ (M).dagger.adjoint g :=
  completed_adjointSquare_exists d bounds (M) (fun _ => rfl) (X := (show C from X)) (Y := (show C from Y)) f

end SymPlGH.ComplexDagger
