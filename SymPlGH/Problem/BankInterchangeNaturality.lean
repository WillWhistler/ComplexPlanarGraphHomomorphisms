module

public import SymPlGH.Core.OldCarrierSourceCube

/-!
# Turn the own square of a bank interchange

The physical own passage of the old current is already
oriented as a passage through the whole carrier. Turning
its inverse gives the ordinary carrier naturality equation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Kronecker

variable {I A B : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

local notation "idI" => (1 : Matrix I I ℂ)
local notation "idB" => (1 : Matrix B B ℂ)

/-- Turn the own square into the two physical word orders
for the carrier map. -/
theorem bankInterchange_ownNaturality
    (P Q : Matrix (A × I) (I × A) ℂ) (U : Matrix (I × B) (B × I) ℂ)
    (β : Matrix (A × B) (B × A) ℂ)
    (pCoiso : P * Pᴴ = 1) (qIso : Qᴴ * Q = 1)
    (iso : βᴴ * β = 1) (coiso : β * βᴴ = 1)
    (square : successiveCarrierPassage β U * (idB ⊗ₖ P) =
      (Q ⊗ₖ idB) * successiveCarrierPassage U β) :
    successiveCarrierPassage Q Uᴴ * (idI ⊗ₖ β) =
      (β ⊗ₖ idI) * successiveCarrierPassage Uᴴ P := by
  have reflected := congrArg Matrix.conjTranspose square
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    successiveCarrierPassage_adjoint] at reflected
  let S := successiveCablePassage βᴴ Uᴴ
  let T := successiveCablePassage Uᴴ βᴴ
  change (idB ⊗ₖ Pᴴ) * S = T * (Qᴴ ⊗ₖ idB) at reflected
  have cube : OldCarrierSourceCube β Uᴴ Q P := by
    change S * (Q ⊗ₖ idB) = (idB ⊗ₖ P) * T
    calc
      _ = ((idB ⊗ₖ P) * (idB ⊗ₖ Pᴴ)) * (S * (Q ⊗ₖ idB)) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, pCoiso, Matrix.one_kronecker_one, Matrix.one_mul]
      _ = (idB ⊗ₖ P) * ((T * (Qᴴ ⊗ₖ idB)) * (Q ⊗ₖ idB)) := by
        rw [Matrix.mul_assoc (idB ⊗ₖ P), ← Matrix.mul_assoc (idB ⊗ₖ Pᴴ), reflected]
      _ = _ := by
        rw [Matrix.mul_assoc T, ← Matrix.mul_kronecker_mul, qIso, Matrix.one_mul,
          Matrix.one_kronecker_one, Matrix.mul_one]
  exact cube.slide iso coiso

/-- The genuine inverse of a unitary carrier map preserves
its square on the same two word passages. -/
theorem unitaryCarrierMap_adjoint {X Y : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (P : Matrix (X × I) (I × X) ℂ) (Q : Matrix (Y × I) (I × Y) ℂ)
    (U : Matrix Y X ℂ) (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1)
    (forward : Q * (idI ⊗ₖ U) = (U ⊗ₖ idI) * P) :
    P * (idI ⊗ₖ Uᴴ) = (Uᴴ ⊗ₖ idI) * Q := by
  apply (matrixCarrierNaturality_iff_block Q P Uᴴ).2
  intro i j
  have block := (matrixCarrierNaturality_iff_block P Q U).1 forward i j
  calc
    _ = (Uᴴ * U) * (passageBlock P i j * Uᴴ) := by rw [iso, Matrix.one_mul]
    _ = Uᴴ * (passageBlock Q i j * (U * Uᴴ)) := by
      rw [Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc U, ← block, Matrix.mul_assoc (passageBlock Q i j)]
    _ = _ := by rw [coiso, Matrix.mul_one]

end SymPlGH.CopyPartition
