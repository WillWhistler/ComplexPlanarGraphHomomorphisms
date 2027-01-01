module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerNode
public import SymPlGH.Statement.FieldKernelBasis

@[expose] public section

attribute [local simp] Function.swap

/-!
# The kernel of the compressed tests as a matrix kernel

See Section 15.

For candidates `c_j` and a finite list of test operators `W_q` (one action for each class three-cycle), the
compressed tests on `x` are the vanishing of `T x` for the matrix `T` with rows `(q, i, t, t')` and entries
`(c_i^* W_q c_j − c_i^* c_j)(t, t')` (`testMatrix_mulVec_eq_zero_iff`). With the tests listed exactly
(`nodeTests_iff_list`), the kernel vectors of the unflagged columns of `T` (the output of `kernelBasisProgram`)
solve the tests and span their solutions (`kerVec_nodeTests`, `mem_span_kerVecs_of_nodeTests`), so they are the
coefficient vectors `K` of `node_family`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Statement.FieldSolve (Flagged kerVec mulVec_kerVec mem_span_kerVec)
open RecordDatum
open scoped BigOperators

namespace VerificationData
open VerShared (blockAverageOp chainOn classAverageOp opCoords permOp)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

variable (R) in
/-- **The matrix of the compressed tests**: rows `(q, i, t, t')`, columns `j`, entries
`(c_i^* W_q c_j − c_i^* c_j)(t, t')`. -/
def testMatrix {m : Type} [Fintype m] {n r : ℕ} (c : Fin n → Matrix m (R.Reg × Unit) L.K)
    (W : Fin r → Matrix m m L.K) : Matrix (Fin r × Fin n × R.Reg × R.Reg) (Fin n) L.K :=
  Matrix.of fun q j => (R.adj (c q.2.1) * (W q.1 * c j) - R.adj (c q.2.1) * c j) (q.2.2.1, ()) (q.2.2.2, ())

/-- **The compressed tests are the kernel of the test matrix.** -/
theorem testMatrix_mulVec_eq_zero_iff {m : Type} [Fintype m] {n r : ℕ} (c : Fin n → Matrix m (R.Reg × Unit) L.K)
    (W : Fin r → Matrix m m L.K) (x : Fin n → L.K) :
    testMatrix R c W *ᵥ x = 0 ↔
      ∀ q i, R.adj (c i) * (W q * ∑ j, x j • c j) = R.adj (c i) * ∑ j, x j • c j := by
  have key : ∀ q i t t', (testMatrix R c W *ᵥ x) (q, i, t, t') =
      (R.adj (c i) * (W q * ∑ j, x j • c j) - R.adj (c i) * ∑ j, x j • c j) (t, ()) (t', ()) := by
    intro q i t t'
    simp only [testMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.mul_sum, Matrix.mul_smul,
      Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  constructor
  · intro h q i
    refine sub_eq_zero.mp ?_
    ext ⟨t, ⟨⟩⟩ ⟨t', ⟨⟩⟩
    rw [← key]
    exact congrFun h (q, i, t, t')
  · intro h
    funext ⟨q, i, t, t'⟩
    rw [key, h q i, sub_self]
    rfl

/-- **The compressed tests by a list of test operators**: when the list consists exactly of the actions of the
states of the class three-cycles, the tests of `NodeTests` are those of the list. -/
theorem nodeTests_iff_list (U : List (Fin V.pieces)) {C : Type} [DecidableEq C] (cls : Fin U.length → C) {n r : ℕ}
    (c : Fin n → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (W : Fin r → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K)
    (hW1 : ∀ g ∈ classThreeCycles cls, ∀ S : V.NMor [] U, S.ω = opCoords U (V.permOp U g) →
      ∃ q, V.stateMat U S = W q)
    (hW2 : ∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : V.NMor [] U, S.ω = opCoords U (V.permOp U g) ∧
      V.stateMat U S = W q) (x : Fin n → L.K) :
    V.NodeTests U cls c x ↔ testMatrix R c W *ᵥ x = 0 := by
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

variable (R) in
/-- The test matrix with its rows numbered. -/
def testMatrixFin {m : Type} [Fintype m] {n r : ℕ} (c : Fin n → Matrix m (R.Reg × Unit) L.K)
    (W : Fin r → Matrix m m L.K) : Matrix (Fin (Fintype.card (Fin r × Fin n × R.Reg × R.Reg))) (Fin n) L.K :=
  (testMatrix R c W).submatrix (Fintype.equivFin _).symm id

/-- A coefficient vector is in the kernel of the test matrix exactly when the corresponding
combination of compressed tests vanishes. -/
theorem testMatrixFin_mulVec_eq_zero_iff {m : Type} [Fintype m] {n r : ℕ} (c : Fin n → Matrix m (R.Reg × Unit) L.K)
    (W : Fin r → Matrix m m L.K) (x : Fin n → L.K) :
    testMatrixFin R c W *ᵥ x = 0 ↔ testMatrix R c W *ᵥ x = 0 := by
  constructor
  · intro h
    funext p
    have := congrFun h (Fintype.equivFin _ p)
    simpa [testMatrixFin, Matrix.mulVec, dotProduct] using this
  · intro h
    funext k
    have := congrFun h ((Fintype.equivFin _).symm k)
    simpa [testMatrixFin, Matrix.mulVec, dotProduct] using this

variable (R) in
/-- **The unflagged columns of the test matrix**, in increasing order (the order of `kernelBasisProgram`). -/
def kerCols {m : Type} [Fintype m] {n r : ℕ} (c : Fin n → Matrix m (R.Reg × Unit) L.K) (W : Fin r → Matrix m m L.K) :
    List (Fin n) :=
  open scoped Classical in (List.finRange n).filter fun k => ¬ Flagged (testMatrixFin R c W) k

variable (R) in
/-- **The coefficient vectors of a node**: the kernel vectors of the unflagged columns of the test matrix. -/
def kerVecs {m : Type} [Fintype m] {n r : ℕ} (c : Fin n → Matrix m (R.Reg × Unit) L.K) (W : Fin r → Matrix m m L.K) :
    Fin (kerCols R c W).length → Fin n → L.K :=
  fun k => kerVec (testMatrixFin R c W) ((kerCols R c W).get k)

/-- A column index is a kernel column exactly when it is not flagged by the tests. -/
theorem mem_kerCols {m : Type} [Fintype m] {n r : ℕ} (c : Fin n → Matrix m (R.Reg × Unit) L.K)
    (W : Fin r → Matrix m m L.K) (k : Fin n) :
    k ∈ kerCols R c W ↔ ¬ Flagged (testMatrixFin R c W) k := by
  classical
  simp [kerCols]

/-- **The kernel vectors lie in the kernel of the test matrix.** -/
theorem testMatrix_mulVec_kerVecs {m : Type} [Fintype m] {n r : ℕ} (c : Fin n → Matrix m (R.Reg × Unit) L.K)
    (W : Fin r → Matrix m m L.K) (k : Fin (kerCols R c W).length) :
    testMatrix R c W *ᵥ kerVecs R c W k = 0 :=
  (testMatrixFin_mulVec_eq_zero_iff c W _).mp
    (mulVec_kerVec _ _ ((mem_kerCols c W _).mp (List.get_mem _ _)))

/-- **The kernel vectors span the kernel of the test matrix.** -/
theorem mem_span_kerVecs {m : Type} [Fintype m] {n r : ℕ} (c : Fin n → Matrix m (R.Reg × Unit) L.K)
    (W : Fin r → Matrix m m L.K) (x : Fin n → L.K) (hx : testMatrix R c W *ᵥ x = 0) :
    x ∈ Submodule.span L.K (Set.range (kerVecs R c W)) := by
  classical
  rw [mem_span_kerVec (testMatrixFin R c W) x ((testMatrixFin_mulVec_eq_zero_iff c W x).mpr hx)]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  obtain ⟨i, hi⟩ := List.get_of_mem ((mem_kerCols c W k.1).mpr k.2)
  exact ⟨i, by simp only [kerVecs, hi]⟩

end VerificationData

end SymPlGH.Evaluation.Odd.Record
