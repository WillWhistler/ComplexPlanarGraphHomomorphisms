module

public import SymPlGH.Diagram.OrderedGadgetIdentity

/-!
# Closed scalar gadgets

A nullary internal vertex realizes any specified coefficient as the value
of a closed planar gadget. This includes zero and does not require a
nonempty edge domain.
-/

@[expose] public section

namespace SymPlGH.Diagram

namespace ShapeCode

/-- One isolated nullary tensor vertex, with no flags or boundary ports. -/
def scalar : ShapeCode where
  flag_count := 0
  vertexCount := 1
  boundaryCount := 0
  attach := Fin.elim0
  pairing := Fin.elim0
  arity := fun _ => 0
  portFlag := fun _ => Fin.elim0
  boundaryFlag := Fin.elim0
  circles := 0

/-- The scalar gadget is well formed. -/
theorem scalar_wellFormed : scalar.WellFormed := by decide

end ShapeCode

namespace OrderedGadget

universe u

/-- A typed zero-port gadget with one nullary vertex of weight `value`. -/
def scalar (R : Type u) (domainCardinality : ℕ) (value : R) :
    OrderedGadget R domainCardinality 0 where
  shape := ShapeCode.scalar
  boundaryCount_eq := rfl
  wellFormed := ShapeCode.scalar_wellFormed
  signature := fun _ _ => value

/-- The scalar gadget has one item. -/
@[simp]
theorem scalar_itemCount
    (R : Type u) (domainCardinality : ℕ) (value : R) :
    (scalar R domainCardinality value).itemCount = 1 := rfl

/-- The scalar gadget is componentwise outer plane. -/
theorem scalar_isComponentwiseOuterPlane
    (R : Type u) (domainCardinality : ℕ) (value : R) :
    (scalar R domainCardinality value).IsComponentwiseOuterPlane := by
  change (Source.canonicalMap ShapeCode.scalar
    ShapeCode.scalar_wellFormed).HasTotalGenus 0
  decide

/-- A nullary tensor evaluates to its given coefficient, even when the
edge domain is empty. -/
@[simp]
theorem evaluate_scalar
    {R : Type u} [CommSemiring R]
    (domainCardinality : ℕ) (value : R)
    (assignment : Fin 0 → Domain domainCardinality) :
    (scalar R domainCardinality value).evaluate assignment = value := by
  let diagram :=
    (scalar R domainCardinality value).shape.denote
      (scalar R domainCardinality value).wellFormed
      (scalar R domainCardinality value).signature
  have hcompatible (flags : diagram.FlagAssignment) :
      diagram.Compatible flags
        (assignment ∘ (scalar R domainCardinality value).boundaryEquiv) := by
    constructor
    · intro flag
      exact flag.elim0
    · intro boundary
      exact boundary.elim0
  have hweight (flags : diagram.FlagAssignment) :
      diagram.assignmentWeight flags = value := by
    change (∏ _vertex : Fin 1, value) = value
    simp
  have hcircle : diagram.circles = 0 := rfl
  change diagram.evaluate
    (assignment ∘ (scalar R domainCardinality value).boundaryEquiv) = value
  unfold HalfEdge.evaluate
  simp only [hcompatible, ite_true, hcircle, pow_zero, one_mul, hweight]
  change (∑ _flags : Fin 0 → Domain domainCardinality, value) = value
  simp

/-- Juxtaposition with a scalar gadget scales every value of an ordered
open gadget. -/
theorem evaluate_scalar_juxtapose
    {R : Type u} [CommSemiring R]
    {domainCardinality boundaryCount : ℕ}
    (value : R)
    (gadget : OrderedGadget R domainCardinality boundaryCount)
    (assignment : Fin (0 + boundaryCount) → Domain domainCardinality) :
    ((scalar R domainCardinality value).juxtapose gadget).evaluate
        assignment =
      value * gadget.evaluate
        (assignment ∘ Fin.natAdd 0) := by
  rw [evaluate_juxtapose, evaluate_scalar]

/-- Attach a nullary scalar vertex while retaining the gadget's typed
external boundary. -/
def scale {R : Type u} {domainCardinality boundaryCount : ℕ}
    (value : R)
    (gadget : OrderedGadget R domainCardinality boundaryCount) :
    OrderedGadget R domainCardinality boundaryCount :=
  ((scalar R domainCardinality value).juxtapose gadget).castPortCount
    (by omega)

/-- Scaling keeps a gadget componentwise outer plane. -/
theorem scale_isComponentwiseOuterPlane
    {R : Type u} {domainCardinality boundaryCount : ℕ}
    (value : R)
    (gadget : OrderedGadget R domainCardinality boundaryCount)
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    (gadget.scale value).IsComponentwiseOuterPlane := by
  unfold scale
  apply castPortCount_isComponentwiseOuterPlane
  exact juxtapose_isComponentwiseOuterPlane
    _ _ (scalar_isComponentwiseOuterPlane R domainCardinality value) hplanar

/-- The nullary vertex gives literal scalar multiplication of the entire
open tensor, even for the empty edge domain. -/
theorem evaluate_scale
    {R : Type u} [CommSemiring R]
    {domainCardinality boundaryCount : ℕ}
    (value : R)
    (gadget : OrderedGadget R domainCardinality boundaryCount)
    (assignment : Fin boundaryCount → Domain domainCardinality) :
    (gadget.scale value).evaluate assignment =
      value * gadget.evaluate assignment := by
  unfold scale
  rw [evaluate_castPortCount, evaluate_scalar_juxtapose]
  congr 1
  apply congrArg gadget.evaluate
  funext index
  apply congrArg assignment
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_natAdd]
  omega

/-- Scaling by zero evaluates to zero. -/
@[simp]
theorem evaluate_scale_zero
    {R : Type u} [CommSemiring R]
    {domainCardinality boundaryCount : ℕ}
    (gadget : OrderedGadget R domainCardinality boundaryCount)
    (assignment : Fin boundaryCount → Domain domainCardinality) :
    (gadget.scale 0).evaluate assignment = 0 := by
  rw [evaluate_scale, zero_mul]

/-- Scaling by one keeps the evaluation. -/
@[simp]
theorem evaluate_scale_one
    {R : Type u} [CommSemiring R]
    {domainCardinality boundaryCount : ℕ}
    (gadget : OrderedGadget R domainCardinality boundaryCount)
    (assignment : Fin boundaryCount → Domain domainCardinality) :
    (gadget.scale 1).evaluate assignment = gadget.evaluate assignment := by
  rw [evaluate_scale, one_mul]

end OrderedGadget

end SymPlGH.Diagram
