module

public import SymPlGH.Core.OpenedStaticHostChart
public import SymPlGH.Core.Physical.PhysicalRegularBalancedTensoratorRead
public import SymPlGH.Core.Physical.PhysicalRegularMatrixModel

/-!
# A two-child message in the physical regular opening

The inverse tensorator puts the chosen parent column on the
balanced source. Both selected child maps then act there in
their original order. Its Gram message is computed in the
common port chart, with the root column left explicit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {C X X' Y : Type*} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] [Fintype Y] [DecidableEq Y] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "H" => (Fin (n+2) → C)
local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural

variable (source : Matrix (X × (Fin (n+2) → C)) ((Fin (n+2) → C) × X) ℂ)
variable (target : Matrix (X' × (Fin (n+2) → C)) ((Fin (n+2) → C) × X') ℂ)

local notation "A" => openingTensoratorMatrix (Z := Y) O m (projectedMatrixPassage O source)
local notation "B" => openingTensoratorMatrix (Z := X') O m (projectedMatrixPassage O target)

variable {I J Gamma Port : Type*}
variable (first : I → Matrix X' X ℂ) (second : J → Matrix X' Y ℂ)
variable (parent : Matrix ((Fin (n+2) → C) × (X × Y)) (Port × Gamma) ℂ)

end SymPlGH.CopyPartition
