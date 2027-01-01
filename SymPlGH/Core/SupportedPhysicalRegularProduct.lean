module

public import SymPlGH.Core.RegularProductMatchingSupport
public import SymPlGH.Core.SupportedFrobeniusProduct

/-!
# Frobenius equations on the regular summand

The two input placements of the regular projection have the
same effect on the physical cable coproduct. It suffices to
intertwine one placement with the original regular projection.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "H" => (Fin (n + 2) → C)
local notation "I" => (1 : Matrix H H ℂ)
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "D" => physicalCableCopy (n := n) R square braid

/-- The regular projection is absorbed through the product from
both inputs if the coproduct intertwines its first placement. -/
theorem physicalRegularProduct_absorption
    (firstAbsorption : (P ⊗ₖ I) * D = D * P) :
    Dᴴ * (P ⊗ₖ I) = P * Dᴴ ∧ Dᴴ * (I ⊗ₖ P) = P * Dᴴ := by
  have adj : Pᴴ = P := physicalDistinctTupleProjection_adjoint R square braid self fix natural
  have second : (I ⊗ₖ P) * D = D * P :=
    (physicalCableCopy_regularSupport_agree R square braid self fix natural).symm.trans firstAbsorption
  constructor
  · simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, adj]
      using congrArg Matrix.conjTranspose firstAbsorption
  · simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, adj]
      using congrArg Matrix.conjTranspose second

/-- The regular product is supported on the tensor square of the
regular summand. -/
theorem physicalRegularProduct_tensorSupport
    (firstAbsorption : (P ⊗ₖ I) * D = D * P) :
    physicalRegularProduct (n := n) R square braid self fix natural * (P ⊗ₖ P) =
      physicalRegularProduct (n := n) R square braid self fix natural := by
  have ⟨left, right⟩ := physicalRegularProduct_absorption R square braid self fix natural firstAbsorption
  have sq : P * P = P := congrArg Subtype.val
    (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural)
  exact projectedProduct_tensorSupport Dᴴ P sq left right

/-- The ambient special dagger Frobenius laws restrict to the
physical regular product and unit under the COPY support law. -/
theorem physicalRegularProduct_frobenius
    (firstAbsorption : (P ⊗ₖ I) * D = D * P)
    (ambient : SpecialDaggerFrobeniusMatrix Dᴴ (Matrix.of (fun (_ : H) (_ : Unit) => (1 : ℂ))) I) :
    SpecialDaggerFrobeniusMatrix (physicalRegularProduct (n := n) R square braid self fix natural)
      (physicalRegularProductUnit (n := n) R square braid self fix natural) P := by
  have ⟨left, right⟩ := physicalRegularProduct_absorption R square braid self fix natural firstAbsorption
  have adj : Pᴴ = P := physicalDistinctTupleProjection_adjoint R square braid self fix natural
  have sq : P * P = P := congrArg Subtype.val
    (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural)
  exact specialDaggerFrobeniusMatrix_project _ _ _ ambient adj sq left right

end SymPlGH.CopyPartition
