module

public import Mathlib

/-!
# The two-unit Temperley–Lieb plane

Coordinates `(a, b)` represent `a I + b e`, where `I` is the vertical
unit, `e` is the horizontal unit and `e * e = δ e`. The vertical and
horizontal products are distinct. Quarter-turn exchanges their two
coordinates, and the vertical product is diagonalized by the two
characters `a` and `a + δ b`.

This module proves the algebraic formulas used by the two-unit-plane
rigidity argument. Connecting these coordinates to the physical cup-cap
operator of a palette is a separate geometric step.
-/

@[expose] public section

namespace SymPlGH.TwoUnitPlane

variable {F : Type} [Field F]

/-- Vertical stacking in the basis `(I, e)`. -/
def vertical (δ : F) (x y : F × F) : F × F :=
  (x.1 * y.1, x.1 * y.2 + x.2 * y.1 + δ * x.2 * y.2)

/-- Quarter-turn restricted to the two-unit plane. It exchanges `I`
and `e`, so its square is the identity on this plane. -/
def quarterTurn (x : F × F) : F × F := (x.2, x.1)

/-- Horizontal stacking is vertical stacking conjugated by quarter-turn. -/
def horizontal (δ : F) (x y : F × F) : F × F :=
  quarterTurn (vertical δ (quarterTurn x) (quarterTurn y))

/-- The vertical unit `I`. -/
def identity : F × F := (1, 0)

/-- The horizontal unit and cup-cap `e`. -/
def cup : F × F := (0, 1)

omit [Field F] in
/-- The quarter turn is an involution. -/
@[simp] theorem quarterTurn_quarterTurn (x : F × F) :
    quarterTurn (quarterTurn x) = x := by
  cases x
  rfl

omit [Field F] in
/-- The quarter turn is injective. -/
theorem quarterTurn_injective :
    Function.Injective (quarterTurn : F × F → F × F) := by
  intro x y h
  exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

/-- The quarter turn of the identity is the cup. -/
@[simp] theorem quarterTurn_identity :
    quarterTurn (identity : F × F) = cup := rfl

/-- The quarter turn of the cup is the identity. -/
@[simp] theorem quarterTurn_cup :
    quarterTurn (cup : F × F) = identity := rfl

/-- Vertical composition is commutative. -/
theorem vertical_comm (δ : F) (x y : F × F) :
    vertical δ x y = vertical δ y x := by
  ext <;> simp [vertical] <;> ring

/-- The identity is a left unit for vertical composition. -/
@[simp] theorem vertical_identity_left (δ : F) (x : F × F) :
    vertical δ identity x = x := by
  ext <;> simp [vertical, identity]

/-- The identity is a right unit for vertical composition. -/
@[simp] theorem vertical_identity_right (δ : F) (x : F × F) :
    vertical δ x identity = x := by
  rw [vertical_comm, vertical_identity_left]

/-- The quarter turn exchanges horizontal and vertical composition. -/
@[simp] theorem quarterTurn_horizontal (δ : F) (x y : F × F) :
    quarterTurn (horizontal δ x y) =
      vertical δ (quarterTurn x) (quarterTurn y) := by
  simp [horizontal]

/-- Horizontal composition is commutative. -/
theorem horizontal_comm (δ : F) (x y : F × F) :
    horizontal δ x y = horizontal δ y x := by
  simp [horizontal, vertical_comm]

/-- The cup is a left unit for horizontal composition. -/
@[simp] theorem horizontal_cup_left (δ : F) (x : F × F) :
    horizontal δ cup x = x := by
  apply quarterTurn_injective
  simp [horizontal, vertical_identity_left]

/-- The cup is a right unit for horizontal composition. -/
@[simp] theorem horizontal_cup_right (δ : F) (x : F × F) :
    horizontal δ x cup = x := by
  rw [horizontal_comm, horizontal_cup_left]

/-- The eigenvalue on the complement of the cup-cap line. -/
def baseCharacter (x : F × F) : F := x.1

/-- The eigenvalue on the cup-cap line. -/
def cupCharacter (δ : F) (x : F × F) : F := x.1 + δ * x.2

/-- The base character is multiplicative for vertical composition. -/
@[simp] theorem baseCharacter_vertical (δ : F) (x y : F × F) :
    baseCharacter (vertical δ x y) =
      baseCharacter x * baseCharacter y := rfl

/-- The two vertical eigenvalue characters as a linear coordinate map. -/
def spectralLinear (δ : F) : (F × F) →ₗ[F] (Fin 2 → F) where
  toFun x i := if i = 0 then baseCharacter x else cupCharacter δ x
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp [baseCharacter, cupCharacter] <;> ring
  map_smul' := by
    intro scalar x
    funext i
    fin_cases i <;> simp [baseCharacter, cupCharacter] <;> ring

/-- The spectral map at `0` is the base character. -/
@[simp] theorem spectralLinear_zero (δ : F) (x : F × F) :
    spectralLinear δ x 0 = baseCharacter x := by
  simp [spectralLinear]

/-- The spectral map at `1` is the cup character. -/
@[simp] theorem spectralLinear_one (δ : F) (x : F × F) :
    spectralLinear δ x 1 = cupCharacter δ x := by
  simp [spectralLinear]

end SymPlGH.TwoUnitPlane
