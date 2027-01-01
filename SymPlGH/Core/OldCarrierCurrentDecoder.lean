module

public import SymPlGH.Core.OldCarrierDiagonalNaturality

/-!
# The original decoders on transported current charts

The source and target decoders first include their occupied current,
then read the diagonal. The original passage through the physical
strand agrees with crossing the current and applying the target
decoder.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Kronecker

variable {I D U V : Type*} [Fintype I] [Fintype D] [DecidableEq I] [DecidableEq D]
  (A : Matrix (I × D) (D × I) ℂ)

local notation "Id" => (1 : Matrix D D ℂ)
local notation "δ" => coordinateCopy (C := I)
local notation "C" => mixedProbePassage A (oppositeProbePassage A)
local notation "h" => oldCarrierPassageBlock A

/-- Compress the exact ambient diagonal read to the source and
target current charts. The spectator remains the whole old word. -/
theorem old_carrier_current_decoder
    [Fintype V]
    (iso : Aᴴ * A = 1) (coiso : A * Aᴴ = 1)
    (column : ∀ i w z, (h) w i * (h) z i = if w = z then (h) w i else 0)
    (source : Matrix (I × I) U ℂ) (target : Matrix (I × I) V ℂ)
    (β : Matrix (V × D) (D × U) ℂ)
    (slide : (C) * ((Id) ⊗ₖ source) = (target ⊗ₖ (Id)) * β) :
    A * ((Id) ⊗ₖ ((δ)ᴴ * source)) = (((δ)ᴴ * target) ⊗ₖ (Id)) * β := by
  have read := oldCarrierTwoRail_diagonalRead A iso coiso column
  calc
    _ = (A * ((Id) ⊗ₖ (δ)ᴴ)) * ((Id) ⊗ₖ source) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    _ = ((δ)ᴴ ⊗ₖ (Id)) * ((C) * ((Id) ⊗ₖ source)) := by rw [read, Matrix.mul_assoc]
    _ = _ := by rw [slide, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- The two occupied charts use the original physical COPY law
and the exact restricted transport, with no choice of a vector
of the old carrier. -/
theorem oldCarrierCurrentDecoder_of_copyNatural
    [Fintype V]
    (iso : Aᴴ * A = 1) (coiso : A * Aᴴ = 1)
    (copy : let S := secondProbeExchange A
      MatrixPassNatural (successiveCablePassage S S) S (δ)ᴴ)
    (source : Matrix (I × I) U ℂ) (target : Matrix (I × I) V ℂ)
    (β : Matrix (V × D) (D × U) ℂ)
    (slide : (C) * ((Id) ⊗ₖ source) = (target ⊗ₖ (Id)) * β) :
    A * ((Id) ⊗ₖ ((δ)ᴴ * source)) = (((δ)ᴴ * target) ⊗ₖ (Id)) * β :=
  old_carrier_current_decoder A iso coiso (oldCarrierPhysicalColumn_mul_of_copyNatural A iso coiso copy)
    source target β slide

end SymPlGH.CopyPartition
