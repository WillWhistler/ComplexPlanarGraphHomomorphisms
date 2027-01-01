module

public import SymPlGH.Evaluation.Odd.Record.TermSlotMove

@[expose] public section

attribute [local simp] Function.swap

/-!
# The opened maps and the densities moved by a slot permutation (Section 15)

See Section 15.

The slot move `RecordDatum.moveRef x` of opened maps (`α_x` on the reference of the output, `α_x⁻¹ ⊗ α_x⁻¹` on the
reference pair of the input) commutes with the operations of the opened calculus: composition, tensor product, the
identities and completions, the adjoint (`moveRef_oadj`, `α_x` being unitary) and the casts; a cut by `z` is carried
to the cut by `α_x z` (`moveRef_ocut`). The value at the unit of a moved map is conjugate to that of the map, so its
trace is kept (`trace_atUnit_moveRef`).

With the readers of the pieces slot covariant (`VerificationInput.ReaderSlotCovariant`: the reader of a moved piece is
the moved reader), the projection onto a moved word of pieces is the moved projection at a cut fixed by the slot move
(`pieceProj_pieceTw_heq`). With the terms of the moved keys (`RecordDatum.termOf_movedLabels`), the densities of a
moved tree key and of a moved cap key are the moved densities (`treeDensity_moved_heq`, `capDensity_moved_heq`), with
the same traces (`trace_treeDensity_moved`, `trace_capDensity_moved`), and so is the Gram of a moved tree state
(`treeGram_moved`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker
open RecordDatum

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The tensor product of opened maps commutes with the slot moves.** -/
theorem moveRef_otensor (x : R.Perms) {u v u' v' : List (Fin R.letters)} (f : R.OMap u v) (g : R.OMap u' v') :
    R.moveRef x (otensor laws f g) = otensor laws (R.moveRef x f) (R.moveRef x g) := by
  unfold otensor
  rw [moveRef_submatrix, moveRef_tensorNode laws x (slotNatural_wordPassage R laws u)]

/-- **The opened identities are kept by the slot moves.** -/
theorem moveRef_oid (x : R.Perms) (u : List (Fin R.letters)) : R.moveRef x (oid laws u) = oid laws u :=
  moveRef_completion laws (slotNatural_wordPassage R laws u) (slotNatural_wordPassage R laws u) x 1

include laws in
/-- The adjoint of a moved map `F(Y) → F(V)` is the moved adjoint (`α_x` is unitary). -/
theorem adj_moveRef₁ (x : R.Perms) {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
    (X : Matrix (R.Reg × V) (R.Reg × Y) L.K) : R.adj (R.moveRef₁ x X) = R.moveRef₁ x (R.adj X) := by
  unfold moveRef₁
  rw [R.adj_mul, R.adj_mul, R.adj_kronecker, R.adj_kronecker, R.adj_slotAction laws, R.adj_slotAction laws, inv_inv,
    R.adj_one, R.adj_one, Matrix.mul_assoc]

/-- **The adjoint of opened maps commutes with the slot moves.** -/
theorem moveRef_oadj (x : R.Perms) {u v : List (Fin R.letters)} (f : R.OMap u v) :
    R.moveRef x (oadj laws f) = oadj laws (R.moveRef x f) := by
  unfold oadj
  rw [moveRef_leftExtend, atUnit_moveRef, adj_moveRef₁ laws]

include laws in
/-- **A cut by `z` is carried to the cut by `α_x z`.** -/
theorem moveRef_ocut (x : R.Perms) {u v : List (Fin R.letters)} (z : R.Reg → L.K) (f : R.OMap u v) :
    R.moveRef x (ocut R z f) = ocut R (R.slotAction x *ᵥ z) (R.moveRef x f) := by
  have hc : ∀ (z' : R.Reg → L.K) (f' : R.OMap u v),
      ocut R z' f' = (leftMulR (R.regAlgebra laws) z' ⊗ₖ (1 : Matrix (WordIdx R.letterDim v)
        (WordIdx R.letterDim v) L.K)) * f' := by
    intro z' f'
    ext ⟨p1, p2⟩ q
    simp only [ocut, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, R.leftMulR_eq laws]
  rw [hc, hc]
  unfold moveRef
  rw [← Matrix.mul_assoc, R.slotAction_leftMul_kron laws]
  simp only [Matrix.mul_assoc]

/-- **The value at the unit of a moved map is conjugate to that of the map, so its trace is kept.** -/
theorem trace_atUnit_moveRef (x : R.Perms) {u : List (Fin R.letters)} (M : R.OMap u u) :
    (atUnit (R.regAlgebra laws) (R.moveRef x M)).trace = (atUnit (R.regAlgebra laws) M).trace := by
  rw [atUnit_moveRef]
  unfold moveRef₁
  rw [Matrix.trace_mul_cycle, ← Matrix.mul_kronecker_mul, R.slotAction_inv_mul laws, Matrix.mul_one,
    Matrix.one_kronecker_one, Matrix.one_mul]

end RecordDatum

namespace VerificationInput

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (I : VerificationInput R laws)

variable (laws) in
/-- **The readers of the pieces are slot covariant** (Lemma 13.27): the reader of a piece moved by `g` is the
reader of the piece moved by `g`. -/
def ReaderSlotCovariant : Prop :=
  ∀ (g : R.Perms) (a : Fin I.pieces),
    I.reader (I.pieceTw g a) = ocast R (congrArg (fun y => [y]) (I.base_pieceTw g a)).symm
      (congrArg (fun y => [y]) (I.base_pieceTw g a)).symm (R.moveRef g (I.reader a))

end VerificationInput

end SymPlGH.Evaluation.Odd.Record
