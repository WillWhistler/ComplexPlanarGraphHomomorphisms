module

public import SymPlGH.Core.Physical.PhysicalRegularOpeningPassageRead
public import SymPlGH.Core.SuccessiveCarrierPassage

/-!
# An opened slot passing through two carriers

The regular slot morphism commutes with each carrier passage.
Their ordered composite has the corresponding slot equation.
Undoing the supported composite is the right action of the
base, so the opened read is the slot read tensored with the
identity on the two carriers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]

/-- A rectangular map of base words remains natural along the
ordered pair of carrier passages. -/
theorem MatrixPassNatural.successiveCarrier
    {l : Matrix (X × U) (U × X) ℂ} {r : Matrix (Y × U) (U × Y) ℂ}
    {L : Matrix (X × V) (V × X) ℂ} {R : Matrix (Y × V) (V × Y) ℂ}
    {M : Matrix V U ℂ} (first : MatrixPassNatural l L M) (second : MatrixPassNatural r R M) :
    MatrixPassNatural (successiveCarrierPassage l r) (successiveCarrierPassage L R) M := by
  have dualL : lᴴ * ((1 : Matrix X X ℂ) ⊗ₖ Mᴴ) = (Mᴴ ⊗ₖ (1 : Matrix X X ℂ)) * Lᴴ := by
    unfold MatrixPassNatural at first
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
      using (congrArg Matrix.conjTranspose first).symm
  have dualR : rᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Mᴴ) = (Mᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * Rᴴ := by
    unfold MatrixPassNatural at second
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
      using (congrArg Matrix.conjTranspose second).symm
  have moved := successiveCablePassage_carrierNaturality Lᴴ Rᴴ lᴴ rᴴ Mᴴ dualL dualR
  unfold MatrixPassNatural
  simpa only [successiveCarrierPassage,Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose]
    using (congrArg Matrix.conjTranspose moved).symm

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
  (S : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (involution : S * S = 1)
  (braid : SatisfiesAdjacentBraid S) (self : Sᴴ = S)
  (fix : ∀ c x, S x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality S) (flip : SatisfiesCopyUnitFlip S)

local notation "H" => (Fin (n+2) → C)
local notation "D" => (Fin 1 → C)
local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) S involution braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) S involution braid self fix natural
local notation "slot" => physicalRegularSlotMap (n := n) S involution braid self fix natural
local notation "B" => physicalRegularOpeningMatrix (n := n) S involution braid self fix natural

end SymPlGH.CopyPartition
