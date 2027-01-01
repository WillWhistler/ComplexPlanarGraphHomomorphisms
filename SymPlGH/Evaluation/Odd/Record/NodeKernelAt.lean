module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerNodeAt
public import SymPlGH.Evaluation.Odd.Record.NodeKernel

/-!
# The kernel of the compressed tests as a matrix kernel, at a member

See Section 15.

At a member `C` of the phase calculation over an abstract action, for candidates `c_j` and a finite list of test
operators `W_q` consisting exactly of the actions of the states of the class three-cycles, the compressed tests of
`NodeTests` are the vanishing of the test matrix (`nodeTests_iff_list`, `testMatrix_mulVec_eq_zero_iff`), so the
kernel vectors of the unflagged columns of the test matrix (`kerVecs`) are the coefficient vectors `K` of
`node_family` (`node_family_kerVecs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (testMatrix testMatrix_mulVec_eq_zero_iff classThreeCycles kerVecs testMatrix_mulVec_kerVecs
  mem_span_kerVecs)
open VerShared (classAverageOp permOp opCoords chainOn blockAverageOp)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- **The compressed tests by a list of test operators** at the member: when the list consists exactly of the actions
of the states of the class three-cycles, the tests of `NodeTests` are those of the list. -/
theorem nodeTests_iff_list (U : List (Fin V.pieces)) {Cl : Type} [DecidableEq Cl] (cls : Fin U.length → Cl)
    {n r : ℕ} (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (W : Fin r → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K)
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] U, S.ω = opCoords U (V.permOp U g) →
      ∃ q, stateMat U S = W q)
    (hW2 : ∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] U, S.ω = opCoords U (V.permOp U g) ∧
      stateMat U S = W q) (x : Fin n → L.K) :
    C.NodeTests U cls c x ↔ testMatrix R c W *ᵥ x = 0 := by
  rw [testMatrix_mulVec_eq_zero_iff]
  constructor
  · intro h q i
    obtain ⟨g, hg, S, hS, e⟩ := hW2 q
    rw [← e]
    exact h g hg S hS i
  · intro h g hg S hS i
    obtain ⟨q, e⟩ := hW1 g hg S hS
    rw [e]
    exact h q i

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
