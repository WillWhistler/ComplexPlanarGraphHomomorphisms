module

public import SymPlGH.Core.LocalCopyProjectionPlacement
public import SymPlGH.Core.Physical.PhysicalExchangeRepresentation
public import Mathlib.Data.Fin.VecNotation

/-!
# Moving a COPY projection across one wire

The two placements of the COPY coproduct on three wires have
range the adjacent equality subspaces. Naturality of the exchange
for this coproduct gives the corresponding transport of projections.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C]

def duplicateFirst : (Fin 2 → C) ↪ (Fin 3 → C) :=
  ⟨fun x => ![x 0, x 0, x 1], by
    intro x y equal
    funext i
    fin_cases i
    · exact congrFun equal 0
    · exact congrFun equal 2⟩

def duplicateLast : (Fin 2 → C) ↪ (Fin 3 → C) :=
  ⟨fun x => ![x 0, x 1, x 1], by
    intro x y equal
    funext i
    fin_cases i
    · exact congrFun equal 0
    · exact congrFun equal 2⟩

def LocalCopyNaturality.embeddingMatrix {X Y : Type*} [DecidableEq Y] (f : X ↪ Y) : Matrix Y X ℂ :=
  fun y x => if y = f x then 1 else 0
open LocalCopyNaturality

private theorem embeddingMatrix_mul_adjoint {X Y : Type*} [DecidableEq Y] [Fintype X]
    (f : X ↪ Y) :
    embeddingMatrix f * (embeddingMatrix f)ᴴ =
      diagonal (fun y => if y ∈ Set.range f then (1 : ℂ) else 0) := by
  ext y z
  by_cases inRange : z ∈ Set.range f
  · obtain ⟨x, rfl⟩ := inRange
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · by_cases equal : y = f x
      · subst y
        simp [embeddingMatrix]
      · simp [embeddingMatrix, equal]
    · intro u _ une
      exact mul_eq_zero_of_right _ (by simp [embeddingMatrix, Ne.symm une])
    · simp
  · have zero (x : X) : z ≠ f x := fun h => inRange ⟨x, h.symm⟩
    by_cases equal : y = z
    · subst y
      simp [embeddingMatrix, Matrix.mul_apply, zero, fun x => Ne.symm (zero x)]
    · simp [embeddingMatrix, Matrix.mul_apply, zero, equal]

/-- Copy the first of two incoming wires. -/
def copyFirstOfTwo : Matrix (Fin 3 → C) (Fin 2 → C) ℂ :=
  embeddingMatrix duplicateFirst

/-- Copy the second of two incoming wires. -/
def copyLastOfTwo : Matrix (Fin 3 → C) (Fin 2 → C) ℂ :=
  embeddingMatrix duplicateLast

/-- The first copy times its adjoint is the equality projection of coordinates `0` and `1`. -/
theorem copyFirstOfTwo_mul_adjoint :
    copyFirstOfTwo (C := C) * (copyFirstOfTwo (C := C))ᴴ =
      coordinateEqualityProjection (0 : Fin 3) 1 := by
  rw [copyFirstOfTwo, embeddingMatrix_mul_adjoint, coordinateEqualityProjection]
  congr 1
  funext y
  have eq : y ∈ Set.range (duplicateFirst (C := C)) ↔ y 0 = y 1 := by
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · intro h
      refine ⟨![y 0, y 2], ?_⟩
      funext i
      fin_cases i
      · rfl
      · exact h
      · rfl
  simp only [eq]

/-- The last copy times its adjoint is the equality projection of coordinates `1` and `2`. -/
theorem copyLastOfTwo_mul_adjoint :
    copyLastOfTwo (C := C) * (copyLastOfTwo (C := C))ᴴ =
      coordinateEqualityProjection (1 : Fin 3) 2 := by
  rw [copyLastOfTwo, embeddingMatrix_mul_adjoint, coordinateEqualityProjection]
  congr 1
  funext y
  have eq : y ∈ Set.range (duplicateLast (C := C)) ↔ y 1 = y 2 := by
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · intro h
      refine ⟨![y 0, y 1], ?_⟩
      funext i
      fin_cases i
      · rfl
      · rfl
      · exact h
  simp only [eq]

/-- Moving a copied first wire past the other wire agrees with
moving the original wire first and then copying it. -/
def SatisfiesCopyNaturality (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) : Prop :=
  (placedExchange R (0 : Fin 2) * placedExchange R (1 : Fin 2)) * copyFirstOfTwo =
    copyLastOfTwo * R

/-- Conjugating by the placed exchanges at positions `0` and `1` of an involutive self-adjoint
    exchange with copy naturality turns the equality projection of coordinates `0` and `1` into
    that of coordinates `1` and `2`. -/
theorem placedExchange_move_coordinateEqualityProjection
    (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
    (square : R * R = 1) (self : Rᴴ = R) (natural : SatisfiesCopyNaturality R) :
    let L := placedExchange R (0 : Fin 2)
    let M := placedExchange R (1 : Fin 2)
    (L * M) * coordinateEqualityProjection (0 : Fin 3) 1 * (M * L) =
      coordinateEqualityProjection 1 2 := by
  dsimp only
  have h := move_copied_projection copyFirstOfTwo copyLastOfTwo
    (placedExchange R (0 : Fin 2) * placedExchange R (1 : Fin 2)) R (by rw [self, square]) natural
  have placedSelf (i : Fin 2) : (placedExchange R i)ᴴ = placedExchange R i := by
    rw [placedExchange, ← localizeMatrix_conjTranspose, self]
  rwa [copyFirstOfTwo_mul_adjoint, copyLastOfTwo_mul_adjoint, Matrix.conjTranspose_mul,
    placedSelf, placedSelf] at h

end SymPlGH.CopyPartition
