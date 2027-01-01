module

public import SymPlGH.Evaluation.Frames.RegularProjection
public import SymPlGH.Core.Physical.PhysicalRegularSlotPassage
public import SymPlGH.Core.OrderedTwoPortPassage

/-!
# The slot maps of a code are natural for the passages through carriers (Lemma 13.19)

Lemma 13.19, opened points: through any other carrier the passage of the copy `i` is the unit identification,
by the passage identity for `γ_i`; more explicitly, moving `γ_i(d)` from the left to the right of `Y` by `c_Y`
equals passing `d` through `Y` and merging it into that same slot there; and each coordinate embedding
`γ_i : D_s → K` intertwines the passages.

For a carrier of a `CodeFamily`, the passage of the code unit is trivial (`Carrier.unitSquare`, the
row sums of the magic array), and the slot map of the regular algebra at slot `i` intertwines the
passage of one code wire with the cabled passage of the `n + 2` slots (`slotMap_passNatural`).
The proof applies `physicalRegularSlotMap_orderedPassNatural`, with the exchange
law from the half-braid of the code with itself through the carrier and the support law
`cable_regular`.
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

/-- The unit of a code passes every carrier of the family trivially. -/
theorem Carrier.unitSquare {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) :
    MatrixPassNatural (orderedCablePassage (P.pass s) 0) (orderedCablePassage (P.pass s) 1)
      (cableUnitMatrix (C := F.X s) 1) := by
  unfold MatrixPassNatural
  rw [orderedCablePassage_one]
  ext ⟨y', a'⟩ ⟨e, y⟩
  have row := congrFun (congrFun ((P.magic s).rowSum (a' 0)) y') y
  simp only [Matrix.sum_apply, Matrix.one_apply] at row
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, cableUnitMatrix,
    Matrix.of_apply, Matrix.one_apply, one_mul, mul_one, reindexMatrixPassage, Matrix.submatrix_apply]
  have rhs : (∑ x, ∑ x_1, (if y' = x then (1 : ℂ) else 0) *
      orderedCablePassage (P.pass s) 0 (x, x_1) (e, y)) = if y' = y then 1 else 0 := by
    simp [orderedCablePassage, Matrix.one_apply]
  rw [rhs, ← row]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Fintype.sum_equiv (oneCodeIndex (F.X s)) _ _ (fun x => rfl)

/-- **The slot maps are natural for the passages through carriers** (Lemma 13.19, opened points):
the slot map at slot `i` intertwines the passage of one code wire through a carrier with the
cabled passage of the `n + 2` slots. -/
theorem slotMap_passNatural {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (n : ℕ)
    (i : Fin (n + 2)) :
    MatrixPassNatural (orderedCablePassage (P.pass s) 1) (orderedCablePassage (P.pass s) (n + 2))
      (physicalRegularSlotMap (n := n) (F.selfPorts s) (F.selfPorts_square s) (F.selfPorts_braid s)
        (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s) i) :=
  physicalRegularSlotMap_orderedPassNatural (n := n) (F.selfPorts s) (F.selfPorts_square s)
    (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)
    (P.pass s) (Carrier.unitSquare F s P)
    (fun j => (P.braid s s).ordered_exchange_square.localize_adjacent_wire_ports (P.pass s) _ j)
    (F.cable_regular s P n) i

end CodeFamily

end SymPlGH.Evaluation.Frames
