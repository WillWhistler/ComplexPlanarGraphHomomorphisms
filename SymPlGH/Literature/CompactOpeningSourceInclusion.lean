module

public import SymPlGH.Literature.CompactOpeningCompletion
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Algebra.Algebra.Spectrum.Pi
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Isometric
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Isometric and rigid source inclusion

A faithful linear dagger functor preserves the operator norm if the
source endomorphism spaces are complete. Apply this to the algebraic
coend inclusion before taking its maximal completion.
-/

@[expose] public section

noncomputable section

open CategoryTheory UniformSpace

namespace SymPlGH.ComplexDagger.CStarNorm

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  [Linear ℂ C] [Linear ℂ D] {dC : ComplexDagger C} {dD : ComplexDagger D}
  (N : CStarNorm dC) (M : CStarNorm dD)

private theorem completeEnd_bijective (X : C) [CompleteSpace (N.AlgebraicHom X X)] :
    Function.Bijective (N.toCompleted.mapEnd X) := by
  let embed : N.AlgebraicHom X X → Completion (N.AlgebraicHom X X) := Completion.coe'
  have h : Isometry embed := Completion.coe_isometry
  have closed := h.isClosedEmbedding.isClosed_range
  have onto : Function.Surjective embed := by
    intro f
    have mem := (Completion.denseRange_coe (α := N.AlgebraicHom X X)) f
    rwa [closed.closure_eq] at mem
  have bij : Function.Bijective embed := ⟨h.injective, onto⟩
  exact End.homEquiv.symm.bijective.comp (bij.comp End.homEquiv.bijective)

private def completeEndEquiv (X : C) [CompleteSpace (N.AlgebraicHom X X)] :
    End X ≃ N.CompletedEnd X :=
  Equiv.ofBijective (N.toCompleted.mapEnd X) (completeEnd_bijective N X)

variable (F : C ⥤ D) [F.Additive] [F.Linear ℂ]
  (preservesAdjoint : ∀ {X Y : C} (f : X ⟶ Y), dD.adjoint (F.map f) = F.map (dC.adjoint f))
  (X : C) [CompleteSpace (N.AlgebraicHom X X)]

local instance : CStarAlgebra (N.CompletedEnd X) := N.completedEndCStarAlgebra X
local instance : CStarAlgebra (M.CompletedEnd (F.obj X)) := M.completedEndCStarAlgebra (F.obj X)

local notation "e" => N.completeEndEquiv X
local notation "G" => F ⋙ M.toCompleted

variable [F.Faithful]

variable {X}

end SymPlGH.ComplexDagger.CStarNorm

namespace SymPlGH.CompactOpening

open MonoidalCategory ComplexDagger

variable {S C : Type*} [Category S] [Category C] [MonoidalCategory S] [MonoidalCategory C]
  [BraidedCategory S] [Preadditive S] [Preadditive C] [Linear ℂ S] [Linear ℂ C]
  [RightRigidCategory S] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {dS : MonoidalDagger S} {d : MonoidalDagger C} {F : S ⥤ ModuleCat.{0} ℂ}
  [F.Braided] {J : S ⥤ Center C} [J.Braided] (K : DaggerFibre dS d (centralImage J) F)

local notation "inc" => inclusion (centralImage J) F

variable (M : CStarNorm K.daggerOpened)

noncomputable local instance : MonoidalCategory (Opened (centralImage J) F) := monoidalOpened J F
local instance : MonoidalPreadditive (Opened (centralImage J) F) := monoidal_opened_preadditive J F
local instance : MonoidalLinear ℂ (Opened (centralImage J) F) := monoidal_opened_linear J F

variable [H : M.TensorContractive]

noncomputable local instance : MonoidalCategory M.Completed := M.monoidalCompleted H
noncomputable local instance : (inc).Monoidal := inclusionMonoidal J F
noncomputable local instance : M.toCompleted.Monoidal := M.monoidalToCompleted H

/-- The source cup and cap give a completed exact pairing. -/
@[instance_reducible]
def completedSourcePairing (X Y : C) [ExactPairing X Y] :
    ExactPairing (((inc) ⋙ M.toCompleted).obj X) (((inc) ⋙ M.toCompleted).obj Y) :=
  transportedExactPairing (I := (inc) ⋙ M.toCompleted) X Y

/-- Every completed object retains its chosen right dual from the source. -/
@[instance_reducible]
def completedSourceRightRigid [RightRigidCategory C] : RightRigidCategory M.Completed where
  rightDual X := by
    let x : C := X
    exact { rightDual := ((inc) ⋙ M.toCompleted).obj (xᘁ)
            exact := completedSourcePairing K M x (xᘁ) }

/-- Every completed object retains its chosen left dual from the source. -/
@[instance_reducible]
def completedSourceLeftRigid [LeftRigidCategory C] : LeftRigidCategory M.Completed where
  leftDual X := by
    let x : C := X
    exact { leftDual := ((inc) ⋙ M.toCompleted).obj (ᘁx)
            exact := completedSourcePairing K M (ᘁx) x }

end SymPlGH.CompactOpening
