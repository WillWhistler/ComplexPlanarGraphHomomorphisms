module

public import SymPlGH.Core.DoubleHadamardNeutralPassage

/-!
# Support and coisometry in changed carrier coordinates

Transport acts on the carrier factor at each end, so it
preserves base naturality. An isometric and coisometric carrier
chart also preserves the passage's coisometry.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Kronecker

variable {U X Y : Type*} [Fintype U] [DecidableEq U]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

local notation "Id[" A "]" => (1 : Matrix A A ℂ)

/-- The transported code passage is a coisometry. -/
theorem transportCodePassage_coisometry (chart : Matrix Y X ℂ)
    (pass : Matrix (X × U) (U × X) ℂ)
    (chartSource : chartᴴ * chart = 1) (chartTarget : chart * chartᴴ = 1)
    (passTarget : pass * passᴴ = 1) :
    transportCodePassage chart pass * (transportCodePassage chart pass)ᴴ = 1 := by
  let A := chart ⊗ₖ Id[U]
  let B := Id[U] ⊗ₖ chartᴴ
  have source : B * Bᴴ = Id[U × X] := by
    dsimp only [B]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      chartSource, Matrix.one_kronecker_one]
  have target : A * Aᴴ = Id[Y × U] := by
    dsimp only [A]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, chartTarget, Matrix.one_kronecker_one]
  change A * pass * B * (A * pass * B)ᴴ = 1
  calc
    _ = A * (pass * (B * Bᴴ) * passᴴ) * Aᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by first | rw [source, Matrix.mul_one, passTarget, Matrix.mul_one, target] | (rw [source]; dsimp only; rw [Matrix.mul_one, passTarget, Matrix.mul_one, target])

end SymPlGH.CopyPartition
