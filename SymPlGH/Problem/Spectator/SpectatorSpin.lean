module

public import SymPlGH.Problem.BooleanBilinearSum

/-!
# The two spin spaces of the positive spectator

The unrestricted spins are the two-bit vectors. A restricted site
uses the diagonal line. Its single basis vector is (1,1). The
two physical twins give a factor two on the allowed spin space.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.Spectator

open SymPlGH.BooleanBilinear
open scoped Classical BigOperators

noncomputable section

/-- A spin: a pair of elements of `ZMod 2`. -/
abbrev Spin := Fin 2 → ZMod 2

/-- A spin is on the diagonal when its two coordinates agree. -/
def OnDiagonal (x : Spin) : Prop := x 0 = x 1

/-- A spin is allowed when it is on the diagonal or the site is unrestricted. -/
def allowed (restricted : Bool) (x : Spin) : Prop :=
  restricted = true → OnDiagonal x

/-- The allowed spins at a site. -/
abbrev AllowedSpin (restricted : Bool) := {x : Spin // allowed restricted x}

/-- `AllowedSpin restricted` is finite. -/
instance allowedSpinFintype (restricted : Bool) : Fintype (AllowedSpin restricted) :=
  Fintype.ofFinite _

/-- The mask that a placement contributes to the spectator. -/
def mask (restricted : Bool) (x : Spin) : ℚ :=
  if allowed restricted x then 1 else 0

/-- The four-state Walsh interaction. -/
def walsh (x y : Spin) : ℚ :=
  sign (∑ bit, x bit * y bit)

/-- The second physical phase is negative away from the diagonal
line. Both copies on the line have phase one. -/
def twinPhase (x : Spin) (copy : Fin 2) : ℚ :=
  if copy = 0 ∨ OnDiagonal x then 1 else -1

/-- The dimension of the allowed spins: two when unrestricted, one when restricted. -/
abbrev spinDimension : Bool → ℕ
  | false => 2
  | true => 1

/-- Explicit coordinates for the two allowed local vector spaces. -/
def spinEquiv (restricted : Bool) : (Fin (spinDimension restricted) → ZMod 2) ≃ AllowedSpin restricted :=
  match restricted with
  | false => {
      toFun := fun x => ⟨x,by simp [allowed]⟩
      invFun := fun x => x.val
      left_inv := fun _ => rfl
      right_inv := fun x => Subtype.ext rfl }
  | true => {
      toFun := fun x => ⟨fun _ => x 0,fun _ => rfl⟩
      invFun := fun x _ => x.val 0
      left_inv := fun x => funext fun i => congrArg x (Fin.eq_zero i).symm
      right_inv := fun x => by
        apply Subtype.ext
        funext i
        fin_cases i
        · rfl
        · exact x.property rfl }

/-- Columns of the identity basis or of the single diagonal basis. -/
def spinBasis (restricted : Bool) : Matrix (Fin 2) (Fin (spinDimension restricted)) (ZMod 2) :=
  match restricted with
  | false => 1
  | true => fun _ _ => 1

/-- Coordinates are packed by vertices, with one or two slots each. -/
abbrev Coordinates {V : Type} (restricted : V → Bool) :=
  Σ vertex : V, Fin (spinDimension (restricted vertex))

/-- The spin at one vertex is the linear read of its basis coordinates. -/
def spinAt {V : Type} (restricted : V → Bool) (v : V) :
    (Coordinates restricted → ZMod 2) →ₗ[ZMod 2] Spin := by
  let restrict : (Coordinates restricted → ZMod 2) →ₗ[ZMod 2] (Fin (spinDimension (restricted v)) → ZMod 2) := {
    toFun := fun x i => x ⟨v,i⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact (spinBasis (restricted v)).mulVecLin.comp restrict

/-- The spin at a vertex is the linear combination of its coordinates by the spin basis. -/
@[simp] theorem spinAt_apply {V : Type} (restricted : V → Bool) (v : V)
    (coordinates : Coordinates restricted → ZMod 2) (bit : Fin 2) :
    spinAt restricted v coordinates bit =
      ∑ i, spinBasis (restricted v) bit i * coordinates ⟨v,i⟩ := rfl

end
end SymPlGH.TwoSorted.Spectator
