module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithPrintedDiagonalCount
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnInverseReplayFold

/-!
# Source-paid count from the pre-replay Smith diagonal

The public final coset may no longer be diagonal after inverse column
replay. The physically printed diagonal coset and replay transcript
are sufficient source data for a count program: it reads the former.
The exactness theorem states the remaining algebraic obligation as a
kernel-preserving additive transport through replay.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCyclicSmithReplayKernelCountProgram := natBitEncoding
abbrev FiniteNetworkCyclicSmithReplayKernelCountProgram.EntryEncoding :=
  prodBitEncoding boolBitEncoding
    (prodBitEncoding (prodBitEncoding N_finiteNetworkCyclicSmithReplayKernelCountProgram N_finiteNetworkCyclicSmithReplayKernelCountProgram) N_finiteNetworkCyclicSmithReplayKernelCountProgram)
open FiniteNetworkCyclicSmithReplayKernelCountProgram
abbrev EntriesEncoding := listBitEncoding EntryEncoding
noncomputable abbrev ReplayEncoding :=
  prodBitEncoding cosetEncoding EntriesEncoding

/-- Count the generator kernel from the pre-replay printed diagonal
coset. The transcript remains physically present in the source; the
program reads the coset component and has standard polynomial bit
cost. -/
noncomputable def preReplayDiagonalKernelCountProgram
    (modulus : ℕ) [NeZero modulus] :
    Program
      (CosetWord × List (Bool × ((ℕ × ℕ) × ℕ)))
      ℕ ReplayEncoding N_finiteNetworkCyclicSmithReplayKernelCountProgram :=
  (cosetPrintedDiagonalKernelCountProgram modulus).comp
    (projectFirst cosetEncoding EntriesEncoding)

/-- The kernel count program before replay computes the diagonal kernel count. -/
@[simp] theorem preReplayDiagonalKernelCountProgram_run
    (modulus : ℕ) [NeZero modulus]
    (initial : CosetWord)
    (entries : List (Bool × ((ℕ × ℕ) × ℕ))) :
    (preReplayDiagonalKernelCountProgram modulus).run
      (initial, entries) =
        (cosetPrintedDiagonalKernelCountProgram modulus).run
          initial := rfl

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
