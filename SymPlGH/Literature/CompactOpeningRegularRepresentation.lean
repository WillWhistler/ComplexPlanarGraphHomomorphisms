module

public import SymPlGH.Literature.CompactOpeningSquareBounds
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Batteries.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Regular representations of a complex dagger category

At a fixed object, a positive faithful functional equips the outgoing
Hom spaces with inner products. An algebraic square bound gives a
uniform bound for postcomposition, which extends to their completions.
The row at the source object detects the arrow on the identity vector.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ComplexDagger

open CategoryTheory UniformSpace Completion ContinuousLinearMap
open scoped InnerProductSpace

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
variable {d : ComplexDagger C} {P X Y Z : C}

/-- Data of a Hermitian functional that is faithful on outgoing adjoint squares. -/
structure RowState (d : ComplexDagger C) (P : C) where
  functional : (P ⟶ P) →ₗ[ℂ] ℂ
  hermitian : ∀ a, functional (d.adjoint a) = star (functional a)
  positive : ∀ (X : C) (f : P ⟶ X), 0 ≤ (functional (f ≫ d.adjoint f)).re
  faithful : ∀ (X : C) (f : P ⟶ X), functional (f ≫ d.adjoint f) = 0 → f = 0

namespace RowState

variable (h : RowState d P)

/-- The arrows from the fixed object, equipped with the state norm. -/
@[nolint unusedArguments]
def Vectors (_ : RowState d P) (X : C) := P ⟶ X

instance : AddCommGroup (h.Vectors X) := inferInstanceAs (AddCommGroup (P ⟶ X))
instance : Module ℂ (h.Vectors X) := inferInstanceAs (Module ℂ (P ⟶ X))

/-- Regard a source arrow as a vector in its pre-Hilbert space. -/
def vector (X : C) : (P ⟶ X) ≃ₗ[ℂ] h.Vectors X := LinearEquiv.refl ℂ _

@[instance_reducible]
def core (X : C) : InnerProductSpace.Core ℂ (h.Vectors X) where
  inner x y := h.functional ((h.vector X).symm y ≫ d.adjoint ((h.vector X).symm x))
  conj_inner_symm x y := by
    change star (h.functional ((h.vector X).symm x ≫ d.adjoint ((h.vector X).symm y))) = _
    rw [← h.hermitian, d.adjoint_comp, d.adjoint_adjoint]
  re_inner_nonneg x := h.positive X ((h.vector X).symm x)
  add_left x y z := by rw [map_add, map_add, Preadditive.comp_add, map_add]
  smul_left x y r := by
    change h.functional ((h.vector X).symm y ≫ d.adjoint ((h.vector X).symm (r • x))) =
      star r * h.functional ((h.vector X).symm y ≫ d.adjoint ((h.vector X).symm x))
    rw [map_smul, map_smulₛₗ, starRingEnd_apply, Linear.comp_smul, map_smul, smul_eq_mul]
  definite x hx := (h.vector X).symm.map_eq_zero_iff.mp (h.faithful X _ hx)

instance : NormedAddCommGroup (h.Vectors X) := (h.core X).toNormedAddCommGroup

instance : InnerProductSpace ℂ (h.Vectors X) := by
  letI : InnerProductSpace.Core ℂ (h.Vectors X) := h.core X
  exact
    { toNormedSpace := InnerProductSpace.Core.toNormedSpace
      inner := (h.core X).inner
      norm_sq_eq_re_inner x := Real.sq_sqrt ((h.core X).re_inner_nonneg x)
      conj_inner_symm := (h.core X).conj_inner_symm
      add_left := (h.core X).add_left
      smul_left := (h.core X).smul_left }

/-- The inner product of two regular vectors is the functional of `b a*`. -/
theorem inner_vector (a b : P ⟶ X) : ⟪h.vector X a, h.vector X b⟫_ℂ = h.functional (b ≫ d.adjoint a) := rfl

/-- The squared norm of a vector is the functional of `a a†`. -/
theorem norm_vector_sq (a : P ⟶ X) : ‖h.vector X a‖ ^ 2 = (h.functional (a ≫ d.adjoint a)).re :=
  InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (h.vector X a)

/-- Postcomposition on the pre-Hilbert vectors. -/
def right (f : X ⟶ Y) : h.Vectors X →ₗ[ℂ] h.Vectors Y :=
  (h.vector Y).toLinearMap ∘ₗ Linear.rightComp ℂ P f ∘ₗ (h.vector X).symm.toLinearMap

/-- Right action by `f` sends the regular vector of `a` to that of `a f`. -/
@[simp]
theorem right_vector (f : X ⟶ Y) (a : P ⟶ X) : h.right f (h.vector X a) = h.vector Y (a ≫ f) := rfl

/-- The same square bound works in every row of the regular representation. -/
theorem norm_right_le_of_squareBound {f : X ⟶ Y} {r : ℝ} (hf : d.SquareBound f r) (x : h.Vectors X) :
    ‖h.right f x‖ ≤ Real.sqrt r * ‖x‖ := by
  obtain ⟨a, rfl⟩ := (h.vector X).surjective x
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    right_vector, norm_vector_sq, mul_pow, Real.sq_sqrt hf.1, norm_vector_sq]
  have bound := d.nonneg_on_squares h.functional h.positive (d.comp_adjoint_mem_squares a hf.2)
  simp only [Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp, Category.id_comp,
    Category.assoc, map_sub, map_smul, Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at bound
  rw [d.adjoint_comp, Category.assoc]
  exact sub_nonneg.mp bound

/-- The Hilbert completion of the row at the specified target object. -/
abbrev Hilbert (X : C) := Completion (h.Vectors X)

variable (bounds : ∀ {X Y : C} (f : X ⟶ Y), ∃ r : ℝ, d.SquareBound f r)

def rightContinuous (f : X ⟶ Y) : h.Vectors X →L[ℂ] h.Vectors Y :=
  (h.right f).mkContinuous (Real.sqrt ((bounds f).choose)) (h.norm_right_le_of_squareBound (bounds f).choose_spec)

/-- Postcomposition by a bounded arrow on the completed row. -/
def regular (f : X ⟶ Y) : h.Hilbert X →L[ℂ] h.Hilbert Y := (h.rightContinuous bounds f).completion

/-- The regular representation acts on vectors by postcomposition. -/
@[simp]
theorem regular_vector (f : X ⟶ Y) (a : P ⟶ X) :
    h.regular bounds f (h.vector X a) = (h.vector Y (a ≫ f) : h.Hilbert Y) := by
  rw [regular, completion_apply_coe]
  rfl

private theorem regular_ext {T S : h.Hilbert X →L[ℂ] h.Hilbert Y}
    (eq : ∀ a : P ⟶ X, T (h.vector X a) = S (h.vector X a)) : T = S := by
  apply ContinuousLinearMap.ext
  intro x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq T.continuous S.continuous
  | ih x =>
    obtain ⟨a, rfl⟩ := (h.vector X).surjective x
    exact eq a

/-- The regular representation sends the identity to the identity. -/
theorem regular_id (X : C) : h.regular bounds (𝟙 X) = ContinuousLinearMap.id ℂ (h.Hilbert X) := by
  apply h.regular_ext
  intro a
  simp only [regular_vector, ContinuousLinearMap.id_apply, Category.comp_id]

/-- The regular representation is multiplicative. -/
theorem regular_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    h.regular bounds (f ≫ g) = (h.regular bounds g).comp (h.regular bounds f) := by
  apply h.regular_ext
  intro a
  simp only [regular_vector, ContinuousLinearMap.comp_apply, Category.assoc]

/-- The regular representation is additive. -/
theorem regular_add (f g : X ⟶ Y) : h.regular bounds (f + g) = h.regular bounds f + h.regular bounds g := by
  apply h.regular_ext
  intro a
  simp only [regular_vector, add_apply, Preadditive.comp_add, map_add, Completion.coe_add]

/-- The regular representation is linear over `ℂ`. -/
theorem regular_smul (r : ℂ) (f : X ⟶ Y) : h.regular bounds (r • f) = r • h.regular bounds f := by
  apply h.regular_ext
  intro a
  simp only [regular_vector, smul_apply, Linear.comp_smul, map_smul, Completion.coe_smul]

/-- The regular representation of the adjoint of `f` is the adjoint of the regular representation
    of `f`. -/
theorem regular_adjoint (f : X ⟶ Y) : h.regular bounds (d.adjoint f) = (h.regular bounds f).adjoint := by
  apply (eq_adjoint_iff _ _).mpr
  intro x y
  induction x, y using Completion.induction_on₂ with
  | hp => apply isClosed_eq <;> fun_prop
  | ih x y =>
    obtain ⟨a, rfl⟩ := (h.vector Y).surjective x
    obtain ⟨b, rfl⟩ := (h.vector X).surjective y
    simp only [regular_vector, Completion.inner_coe, inner_vector, d.adjoint_comp,
      d.adjoint_adjoint, Category.assoc]

/-- The identity vector in the row at the source detects the original arrow. -/
theorem regular_injective (hX : RowState d X) :
    Function.Injective (fun f : X ⟶ Y => hX.regular bounds f) := by
  intro f g hf
  have hfg := congrArg (fun op : hX.Hilbert X →L[ℂ] hX.Hilbert Y => op (hX.vector X (𝟙 X))) hf
  rw [regular_vector, regular_vector, Category.id_comp, Category.id_comp] at hfg
  exact (hX.vector Y).injective (Completion.coe_injective (hX.Vectors Y) hfg)

end RowState

end SymPlGH.ComplexDagger
