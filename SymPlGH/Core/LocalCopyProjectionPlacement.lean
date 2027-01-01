module

public import SymPlGH.Core.LocalizedPortMatrices
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Ring.Torsion

/-!
# The coordinate COPY equality projection

A COPY test projects onto the assignments equal at its two ports.
Localizing it carries the two tested ports along the embedding.
Naturality for the COPY coproduct transports its range projection.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {I J C K : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

/-- The coordinate equality test on two specified ports. -/
def coordinateEqualityProjection [CommSemiring K] (i j : I) :
    Matrix (I → C) (I → C) K :=
  diagonal (fun x => if x i = x j then 1 else 0)

/-- The coordinate equality projection is idempotent. -/
theorem coordinateEqualityProjection_idempotent [CommSemiring K] (i j : I) :
    coordinateEqualityProjection (C := C) (K := K) i j *
      coordinateEqualityProjection i j = coordinateEqualityProjection i j := by
  unfold coordinateEqualityProjection
  rw [Matrix.diagonal_mul_diagonal]
  congr
  funext x
  by_cases eq : x i = x j <;> simp [eq]

omit [DecidableEq I] [Fintype C] in
/-- The coordinate equality projection is self-adjoint. -/
theorem coordinateEqualityProjection_adjoint (i j : I) :
    (coordinateEqualityProjection (C := C) (K := ℂ) i j)ᴴ = coordinateEqualityProjection i j := by
  ext x y
  by_cases h : x = y
  · subst y
    by_cases same : x i = x j
    · simp [coordinateEqualityProjection, same]
    · simp [coordinateEqualityProjection, same]
  · simp [coordinateEqualityProjection, h, Ne.symm h]

/-- Coordinate equality projections commute. -/
theorem coordinateEqualityProjection_commute [CommSemiring K] (i j k l : I) :
    Commute (coordinateEqualityProjection (C := C) (K := K) i j)
      (coordinateEqualityProjection k l) :=
  Matrix.commute_diagonal _ _

/-- Localizing a COPY equality projection gives the coordinate
projection at the two placed ports. -/
theorem localizeMatrix_coordinateEqualityProjection [Fintype J] [DecidableEq J] [CommSemiring K]
    (f : I ↪ J) (i j : I) :
    localizeMatrix f (coordinateEqualityProjection (C := C) (K := K) i j) =
      coordinateEqualityProjection (f i) (f j) := by
  ext a b
  rw [localizeMatrix_apply]
  by_cases hab : a = b
  · subst b
    have off : EqualOffPorts f a a := fun _ _ => rfl
    simp [off, coordinateEqualityProjection]
  · by_cases off : EqualOffPorts f a b
    · have restricted : a ∘ f ≠ b ∘ f := fun he => hab (funext fun k => by
        by_cases mem : k ∈ Set.range f
        · obtain ⟨v, rfl⟩ := mem
          exact congrFun he v
        · exact off k mem)
      simp [off, hab, restricted, coordinateEqualityProjection]
    · simp [off, hab, coordinateEqualityProjection]

variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)

/-- An exchange that fixes constant words, multiplied by the coordinate equality projection, gives
    that projection. -/
theorem exchange_mul_coordinateEqualityProjection
    (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0) :
    R * coordinateEqualityProjection (0 : Fin 2) 1 = coordinateEqualityProjection (0 : Fin 2) 1 := by
  ext x y
  rw [coordinateEqualityProjection, Matrix.mul_diagonal]
  by_cases h : y 0 = y 1
  · have const : (fun _ => y 0) = y := by
      funext i
      fin_cases i
      · rfl
      · exact h
    have col := fix (y 0) x
    rw [const] at col
    by_cases eq : x = y
    · subst x
      simp [col, h]
    · simp [col, h, eq]
  · by_cases eq : x = y
    · subst x
      simp [h]
    · simp [h, eq]

/-- A self-adjoint exchange fixing the copied basis vectors
commutes with the two-wire COPY projection. -/
theorem exchange_commute_coordinateEqualityProjection
    (self : Rᴴ = R)
    (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0) :
    Commute R (coordinateEqualityProjection (0 : Fin 2) 1) := by
  have left := exchange_mul_coordinateEqualityProjection R fix
  have right := congrArg Matrix.conjTranspose left
  rw [Matrix.conjTranspose_mul, self, coordinateEqualityProjection_adjoint] at right
  exact left.trans right.symm

/-- Naturality carries the range projection of the copied strand
through the exchange. The local identity on the right is
unitarity of the two-wire exchange before copying. -/
theorem move_copied_projection {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] (left right : Matrix Y X ℂ) (wide : Matrix Y Y ℂ) (narrow : Matrix X X ℂ)
    (unitary : narrow * narrowᴴ = 1) (natural : wide * left = right * narrow) :
    wide * (left * leftᴴ) * wideᴴ = right * rightᴴ := by
  have together : wide * (left * leftᴴ) * wideᴴ = (wide * left) * (wide * left)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [together, natural, Matrix.conjTranspose_mul]
  rw [Matrix.mul_assoc right, ← Matrix.mul_assoc narrow, unitary, Matrix.one_mul]

end SymPlGH.CopyPartition
