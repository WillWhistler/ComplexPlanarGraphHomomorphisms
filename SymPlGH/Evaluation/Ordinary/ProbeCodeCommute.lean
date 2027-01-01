module

public import SymPlGH.Evaluation.Ordinary.ProbeCommuteAll
public import SymPlGH.Evaluation.Ordinary.ProbeVacuumTest
public import SymPlGH.Evaluation.Ordinary.ProbeCodeCharge
public import SymPlGH.Evaluation.Structural.ReaderLaws

/-!
# Code charges natural for the passage commute

Lemma 17.8: for two fields `w` and `w'`, applying this to `Pi_w` at the input `z ⊗ w'` shows
that the charges commute, and they lie in the finite group of permutations of `k` points. In the basis `e_a =
vec P_a / √d` of the code (`codeIso`), the passage of the pair over a strand has blocks `Uᴴ M_y(x) U`
(`probeCodeBlock`); read with the code points as outer indices these are the blocks `L_b(a)` of
Lemma 17.8. A transport `T` acting on the code points by a permutation `π`
(`T U = U Π`, `probePermMat`) with `L_(π b)(π a) = L_b(a)` commutes with every block on the code
(`commute_of_invariant`), hence on the code with the transport of every state the probe passes
(`transport_commute_code`). With the vacuum test (`PermTest`) this gives 4.4
(`transport_commute_code_of_test`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix ChannelProjection
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} {D : TriangleData n} {PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
  {C : CodeAtoms (Fin n)}

variable (D PK C)

/-- The permutation matrix of a permutation of the code points, `Pm e_a = e_(π a)`. -/
def probePermMat (π : Equiv.Perm C.A) : Matrix C.A C.A ℂ := fun c a => if c = π a then 1 else 0

variable {D PK C}

end SymPlGH.Evaluation.Ordinary
