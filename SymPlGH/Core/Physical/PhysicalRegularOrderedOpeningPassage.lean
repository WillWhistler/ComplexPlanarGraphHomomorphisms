module

public import SymPlGH.Core.Physical.PhysicalRegularGeneratorPassage
public import SymPlGH.Core.Physical.PhysicalRegularOrderedUnit
public import SymPlGH.Core.Physical.PhysicalCarrierUnitPassage
public import SymPlGH.Core.Physical.PhysicalRegularSuccessiveWord

/-!
# The passage data of an ordered regular opening

The one-port laws for the crossing extend to the supported
regular cable. Its successive carrier word then has the
unitary, support and tensorator coherence laws of the opening.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

/-- The passage laws for the supported opening and its
successive two-carrier word. -/
structure RegularOpeningPassageLaws {H X : Type*} [Fintype H] [DecidableEq H] [Fintype X] [DecidableEq X]
    (P : Matrix H H ℂ) (m : Matrix H (H × H) ℂ)
    (u : Matrix H Unit ℂ) (D : Matrix (H × H) H ℂ) (η : Matrix X Unit ℂ)
    (pass : Matrix (X × H) (H × X) ℂ) : Prop where
  sourceUnit : passᴴ * pass = 1
  targetUnit : pass * passᴴ = 1
  supportNatural : MatrixPassNatural pass pass P
  baseUnitNatural : MatrixPassNatural unitCarrierPassage pass u
  carrierUnitNatural : MatrixPassNatural unitCarrierPassage passᴴ η
  baseCopyNatural : MatrixPassNatural pass (successiveCablePassage pass pass) D
  wordSourceUnit : (successiveCarrierPassage pass pass)ᴴ * successiveCarrierPassage pass pass = 1
  wordTargetUnit : successiveCarrierPassage pass pass * (successiveCarrierPassage pass pass)ᴴ = 1
  wordSupportNatural : MatrixPassNatural (successiveCarrierPassage pass pass) (successiveCarrierPassage pass pass) P
  coherent : openingTripleTensoratorMatrixOnFirst P m pass (successiveCarrierPassage pass pass) =
    openingTripleTensoratorMatrix P m pass

variable {C X : Type*} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "D" => physicalCableCopy (n := n) R square braid
local notation "u" => physicalRegularProductUnit (n := n) R square braid self fix natural

end SymPlGH.CopyPartition
