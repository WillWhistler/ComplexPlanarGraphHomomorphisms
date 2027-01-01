module

public import SymPlGH.Core.Checkerboard.CheckerboardCompleteEncoder
public import SymPlGH.Core.Physical.PhysicalRegularCentralPoints

/-!
# The uniform counit as a complete encoder

The target is the monoidal unit, with its identity passage.
The Hadamard row resolution makes the Fourier column a
single coordinate, so the opposite square holds as well.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The physical uniform counit in the original colour basis. -/
def checkerboardEncoderCounit : Matrix Unit C ℂ := Matrix.of fun _ _ => 1

end SymPlGH.CopyPartition
