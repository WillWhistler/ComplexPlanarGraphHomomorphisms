module

public import SymPlGH.Core.Physical.PhysicalRegularProductSupport
public import SymPlGH.Core.ProjectedCablePassageProduct

/-!
# Product naturality for the regular opening

An ambient product natural for successive passages restricts to
the supported product and the successive supported passages.
The support is the physical distinct-tuple projection.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {C Y : Type*} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "H" => (Fin (n + 2) → C)
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "D" => physicalCableCopy (n := n) R square braid
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural

/-- The regular product intertwines the passage through two
regular cables with the passage through one regular cable. -/
theorem physicalRegularProduct_projectedPassNatural
    (pass : Matrix (Y × H) (H × Y) ℂ)
    (supportNatural : MatrixPassNatural pass pass P)
    (productNatural : MatrixPassNatural (successiveCablePassage pass pass) pass Dᴴ) :
    MatrixPassNatural (successiveCablePassage (projectedMatrixPassage P pass) (projectedMatrixPassage P pass))
      (projectedMatrixPassage P pass) m := by
  have supportedInput : m * (P ⊗ₖ P) = m :=
    physicalRegularProduct_supported R square braid self fix natural
  have supportedOutput : P * m = m := by
    change P * (P * Dᴴ) = P * Dᴴ
    rw [← Matrix.mul_assoc]
    exact congrArg (fun Q => Q * Dᴴ) (congrArg Subtype.val
      (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural))
  have project : MatrixPassNatural (successiveCablePassage pass pass) pass m :=
    MatrixPassNatural.mul supportNatural productNatural
  rw [successiveCablePassage_projectedMatrixPassage]
  exact project.projected_passage (P ⊗ₖ P) P supportedInput supportedOutput

end SymPlGH.CopyPartition
