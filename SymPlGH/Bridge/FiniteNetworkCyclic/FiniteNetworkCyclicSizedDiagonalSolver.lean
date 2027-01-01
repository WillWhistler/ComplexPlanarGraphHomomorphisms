module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicDenseDiagonalSolverProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedValidityProgram

/-!
# Sparse systems whose dense normalization is diagonal

The physical validity scan, dense normalization, rectangular zero-tail
check, and scalar coset lookup compose into one source-paid solver.
Its exact solver laws use the explicit hypothesis that the dense
normalization has the diagonal support profile.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- A complete costed program on dimension-paid sparse systems whose
normalized dense matrix is diagonal. The program remains total on
all numeric inputs and rejects malformed systems. -/
noncomputable def sizedDiagonalSolverProgram
    (modulus : ℕ) (hpositive : 0 < modulus) :
    Program SystemWord (Option CosetWord)
      sizedSystemEncoding (optionBitEncoding cosetEncoding) := by
  let I := sizedSystemEncoding
  let O := optionBitEncoding cosetEncoding
  let valid : Program SystemWord Bool I boolBitEncoding :=
    cyclicSizedSystemValidProgram modulus
  let solved : Program SystemWord (Option CosetWord) I O :=
    (denseDiagonalSolverProgram modulus hpositive).comp
      (denseCyclicSystemProgram modulus)
  let failed : Program SystemWord (Option CosetWord) I O :=
    constant I O none
  exact (selectByBool O).comp
    (valid.fanout (solved.fanout failed))

/-- The sized diagonal solver runs the dense diagonal solver on the dense form of the system if the
    system is valid and returns `none` otherwise. -/
@[simp] theorem sizedDiagonalSolverProgram_run
    (modulus : ℕ) (hpositive : 0 < modulus)
    (system : SystemWord) :
    (sizedDiagonalSolverProgram modulus hpositive).run system =
      if (cyclicSizedSystemValidProgram modulus).run system then
        (denseDiagonalSolverProgram modulus hpositive).run
          (denseCyclicSystem modulus system)
      else none := by
  simp [sizedDiagonalSolverProgram]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
