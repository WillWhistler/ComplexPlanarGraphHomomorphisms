module

public import SymPlGH.Evaluation.Frames.CodeLibrary
public import SymPlGH.Core.Physical.PhysicalRegularGeneratorPassage
public import SymPlGH.Core.Physical.PhysicalDistinctTupleTrace

/-!
# The regular projection of a code and its passage through a carrier

See Lemma 13.19: the frame splits by the equality patterns. The regular part `K = OA` consists of
bijective lists, and any passage through a carrier compatible with the code operations and
crossings transports each pattern unchanged (Lemma 13.28).

For a code `s` of a `CodeFamily` and `n + 2` slots, the regular projection
(`CodeFamily.regularProjection`) is the distinct-tuple projection `∏_{i<j} (1 − e_ij)` of
the physical pair tests built with the self-passage (Core/PhysicalCopyPartitionComparison), at the
two-port self-passage `selfPorts` (Frames/CodeLibrary). It is a self-adjoint idempotent.

The cabled passage of the slots through a carrier of the family commutes with it
(`CodeFamily.cable_regular`). The magic array of the carrier passage gives its naturality for COPY
and the product, and the half-braid of the code with itself through the carrier gives its
naturality for the self-passage (`ordered_copy_squares`, `ordered_exchange_square`).
`physicalDistinctTupleProjection_generatorPassNatural` then gives the commutation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

namespace CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ)

/-- **The regular projection** of the code `s` on `n + 2` slots: the distinct-tuple projection of
the physical pair tests (Lemma 13.19). -/
def regularProjection (n : ℕ) : Matrix (Fin (n + 2) → F.X s) (Fin (n + 2) → F.X s) ℂ :=
  (physicalDistinctTupleProjection (n := n) (F.selfPorts s) (F.selfPorts_square s)
    (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)).val

/-- The regular projection of a code is idempotent. -/
theorem regularProjection_idem (n : ℕ) :
    F.regularProjection s n * F.regularProjection s n = F.regularProjection s n :=
  congrArg Subtype.val (physicalDistinctTupleProjection_idempotent (n := n) (F.selfPorts s)
    (F.selfPorts_square s) (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s)
    (F.selfPorts_natural s))

/-- The regular projection of a code is self-adjoint. -/
theorem regularProjection_adjoint (n : ℕ) :
    (F.regularProjection s n)ᴴ = F.regularProjection s n :=
  physicalDistinctTupleProjection_adjoint (n := n) (F.selfPorts s) (F.selfPorts_square s)
    (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)

/-- **The cabled passage through a carrier transports the regular pattern** (Lemma 13.28):
`c (O ⊗ 1) = (1 ⊗ O) c` for the passage `c` of `n + 2` slots of the code `s` through a carrier of
the family. -/
theorem cable_regular {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (n : ℕ) :
    orderedCablePassage (P.pass s) (n + 2) * (F.regularProjection s n ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ F.regularProjection s n) * orderedCablePassage (P.pass s) (n + 2) := by
  have squares := (P.magic s).ordered_copy_squares
  exact physicalDistinctTupleProjection_generatorPassNatural (F.selfPorts s) (F.selfPorts_square s)
    (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)
    (P.pass s) squares.1 squares.2 (P.braid s s).ordered_exchange_square

end CodeFamily

end SymPlGH.Evaluation.Frames
