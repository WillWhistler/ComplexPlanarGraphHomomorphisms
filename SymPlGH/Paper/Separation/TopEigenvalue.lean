module

public import SymPlGH.Problem.Public.PublicGramAnchor

/-!
# The largest eigenvalue of a Gram matrix, simple on each Gram class

The step after Lemma 22.1 of the paper (Section 22). For a zero-free block
`B` whose bipartite problem is not `#P`-hard, `B B^*` is diagonally similar to
a nonnegative matrix that is positive inside each Gram class, zero between
Gram classes, and has one common row sum `α`; the same holds for `B^* B` with
the same `α`. Then `α` is the largest eigenvalue of `B B^*`; on each Gram
class it is the largest eigenvalue of the block of `B B^*` on that class, and
it is simple there; its multiplicity in `B B^*` is the number of Gram classes.
The same holds for `B^* B`.

Multiplicities are algebraic: root multiplicities in the characteristic
polynomial. For a Hermitian matrix they agree with the dimensions of the
eigenspaces (`hermitian_finrank_eigenspace_eq_rootMultiplicity`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.Core
open Module.End
open scoped Classical Matrix ComplexOrder

variable {X I : Type} [Fintype X]

/-- `α` is the largest eigenvalue of `H`: it is an eigenvalue, and every
eigenvalue of `H` has absolute value at most `α`. -/
def IsLargestEigenvalue (H : Matrix X X ℂ) (α : ℝ) : Prop :=
  (∃ v : X → ℂ, v ≠ 0 ∧ H *ᵥ v = (α : ℂ) • v) ∧
    ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 → H *ᵥ v = μ • v → ‖μ‖ ≤ α

/-- The block of `H` on the class `c` of a labelling `component`. -/
def classBlock (H : Matrix X X ℂ) (component : X → I) (c : I) :
    Matrix {x // component x = c} {x // component x = c} ℂ :=
  H.submatrix Subtype.val Subtype.val

/-- `α` is the largest eigenvalue of `H`, its multiplicity is the number of
classes of `component`, and on each class the block of `H` there has `α` as
its largest eigenvalue, of multiplicity one. -/
def IsSimpleTopOnClasses [Fintype I] (H : Matrix X X ℂ) (component : X → I) (α : ℝ) : Prop :=
  IsLargestEigenvalue H α ∧ H.charpoly.rootMultiplicity (α : ℂ) = Fintype.card I ∧
    ∀ c, IsLargestEigenvalue (classBlock H component c) α ∧
      (classBlock H component c).charpoly.rootMultiplicity (α : ℂ) = 1

/-- A Hermitian matrix that kills a vector after two applications kills it
after one. -/
theorem hermitian_mulVec_eq_zero_of_sq {K : Matrix X X ℂ} (hK : K.IsHermitian)
    {w : X → ℂ} (h : K *ᵥ (K *ᵥ w) = 0) : K *ᵥ w = 0 := by
  apply dotProduct_star_self_eq_zero.mp
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hK.eq, h, dotProduct_zero]

/-- A Hermitian matrix that kills a vector after some positive number of
applications kills it after one. -/
theorem hermitian_mulVec_eq_zero_of_pow {K : Matrix X X ℂ} (hK : K.IsHermitian) :
    ∀ (k : ℕ) {w : X → ℂ}, (K ^ (k + 1)) *ᵥ w = 0 → K *ᵥ w = 0
  | 0, w, h => by rwa [zero_add, pow_one] at h
  | k + 1, w, h => by
      apply hermitian_mulVec_eq_zero_of_pow hK k
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      apply hermitian_mulVec_eq_zero_of_sq hK
      rwa [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h

/-- For a Hermitian matrix and a real number `α`, the dimension of the
eigenspace for `α` is the multiplicity of `α` as a root of the characteristic
polynomial. -/
theorem hermitian_finrank_eigenspace_eq_rootMultiplicity {H : Matrix X X ℂ}
    (hH : H.IsHermitian) (α : ℝ) :
    Module.finrank ℂ (eigenspace (Matrix.toLin' H) (α : ℂ)) =
      H.charpoly.rootMultiplicity (α : ℂ) := by
  rw [← Matrix.charpoly_mulVecLin, ← Matrix.toLin'_apply', ← LinearMap.finrank_maxGenEigenspace_eq]
  suffices same : eigenspace (Matrix.toLin' H) (α : ℂ) = maxGenEigenspace (Matrix.toLin' H) (α : ℂ) by
    rw [same]
  refine le_antisymm eigenspace_le_maxGenEigenspace (fun v hv => ?_)
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ v).mp hv
  let K : Matrix X X ℂ := H - (α : ℂ) • 1
  have lin : Matrix.toLin' H - (α : ℂ) • (1 : Module.End ℂ (X → ℂ)) = Matrix.toLin' K := by
    rw [map_sub, map_smul, Matrix.toLin'_apply' 1, Matrix.mulVecLin_one, Module.End.one_eq_id]
  have herm : K.IsHermitian := by
    refine hH.sub ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  have hpow : Matrix.toLin' (K ^ k) = Matrix.toLin' K ^ k :=
    map_pow (Matrix.toLinAlgEquiv' (R := ℂ) (n := X)) K k
  rw [lin, ← hpow, Matrix.toLin'_apply', Matrix.mulVecLin_apply] at hk
  have kill : K *ᵥ v = 0 := by
    cases k with
    | zero => rw [pow_zero, Matrix.one_mulVec] at hk; rw [hk, Matrix.mulVec_zero]
    | succ k => exact hermitian_mulVec_eq_zero_of_pow herm k hk
  rw [mem_eigenspace_iff, Matrix.toLin'_apply', Matrix.mulVecLin_apply, ← sub_eq_zero]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at kill
  exact kill

namespace RowSumChart

variable {H : Matrix X X ℂ}

/-- The restriction of a row-sum chart to one of its classes: a chart of the
block on that class with a single class and the same row sum. -/
def classChart (C : GramComponentRowSumChart H I) (c : I) :
    GramComponentRowSumChart (classBlock H C.component c) Unit where
  component _ := ()
  onto _ := by
    obtain ⟨x, hx⟩ := C.onto c
    exact ⟨⟨x, hx⟩, rfl⟩
  gauge x := C.gauge x.1
  gaugeLive x := C.gaugeLive x.1
  kernel x y := C.kernel x.1 y.1
  nonnegative x y := C.nonnegative x.1 y.1
  support x y := ⟨fun _ => rfl, fun _ => (C.support x.1 y.1).mpr (x.2.trans y.2.symm)⟩
  read x y := C.read x.1 y.1
  cap := C.cap
  positiveCap := C.positiveCap
  rowCap x := by
    rw [← C.rowCap x.1, ← Fintype.sum_subtype_add_sum_subtype (fun y => C.component y = c),
      left_eq_add]
    refine Finset.sum_eq_zero (fun y _ => le_antisymm ?_ (C.nonnegative _ _))
    refine not_lt.mp (fun pos => y.2 ?_)
    exact ((C.support x.1 y.1).mp pos).symm.trans x.2

theorem classChart_cap (C : GramComponentRowSumChart H I) (c : I) :
    (classChart C c).cap = C.cap := rfl

theorem is_largest_eigenvalue [Nonempty X] (C : GramComponentRowSumChart H I) :
    IsLargestEigenvalue H C.cap :=
  ⟨C.exists_atCap, C.norm_eigenvalue_le⟩

theorem rootMultiplicity_cap [Fintype I] (C : GramComponentRowSumChart H I)
    (hH : H.IsHermitian) : H.charpoly.rootMultiplicity (C.cap : ℂ) = Fintype.card I := by
  rw [← hermitian_finrank_eigenspace_eq_rootMultiplicity hH, LinearEquiv.finrank_eq C.capSpaceEquiv,
    Module.finrank_fintype_fun_eq_card]

/-- For a Hermitian matrix with a row-sum chart, the common row sum is the
largest eigenvalue; its multiplicity is the number of classes; on each class it
is the largest eigenvalue of the block there, and simple. -/
theorem isSimpleTopOnClasses [Fintype I] [Nonempty X] (C : GramComponentRowSumChart H I)
    (hH : H.IsHermitian) : IsSimpleTopOnClasses H C.component C.cap := by
  refine ⟨is_largest_eigenvalue C, rootMultiplicity_cap C hH, fun c => ?_⟩
  obtain ⟨x, hx⟩ := C.onto c
  have : Nonempty {x // C.component x = c} := ⟨⟨x, hx⟩⟩
  rw [← classChart_cap C c]
  refine ⟨is_largest_eigenvalue (classChart C c), ?_⟩
  have h := rootMultiplicity_cap (classChart C c) (hH.submatrix Subtype.val)
  rw [Fintype.card_unit] at h
  convert h using 3

end RowSumChart

variable {l r : ℕ}

/-- The largest eigenvalue, the step after Lemma 22.1. Let `B` be a zero-free block whose
bipartite problem is not `#P`-hard. There are charts of `B B^*` and `B^* B`
with equally many classes, which are the Gram classes of the two sides (the
support of the Gram matrix is the relation of lying in one class), and with one
common row sum `α`. This number `α` is the largest eigenvalue of `B B^*`, its
multiplicity there is the number of Gram classes, and on each Gram class it is
the largest eigenvalue of the block of `B B^*` there and is simple. The same
holds for `B^* B` with the same `α`. -/
theorem publicZeroFreeBlock_topEigenvalue_simple
    [Nonempty (Fin l)] [Nonempty (Fin r)] (P : Presentation l r)
    (zeroFree : ∀ i j, P.block i j ≠ 0)
    (notHard : ¬ IsTuringHard P.symmetricBlockPresentation) :
    let A := P.complexMatrix
    ∃ (m : ℕ) (left : GramComponentRowSumChart (A * Aᴴ) (Fin m))
      (right : GramComponentRowSumChart (Aᴴ * A) (Fin m)),
      (∀ x x', (A * Aᴴ) x x' ≠ 0 ↔ left.component x = left.component x') ∧
      (∀ y y', (Aᴴ * A) y y' ≠ 0 ↔ right.component y = right.component y') ∧
      left.cap = right.cap ∧
      IsSimpleTopOnClasses (A * Aᴴ) left.component left.cap ∧
      IsSimpleTopOnClasses (Aᴴ * A) right.component left.cap := by
  intro A
  obtain ⟨m, left, right, cap, -, -⟩ := publicZeroFreeBlock_topGramAnchor_core P zeroFree notHard
  refine ⟨m, left, right, left.matrix_support, right.matrix_support, cap,
    RowSumChart.isSimpleTopOnClasses left (Matrix.isHermitian_mul_conjTranspose_self A), ?_⟩
  rw [cap]
  exact RowSumChart.isSimpleTopOnClasses right (Matrix.isHermitian_conjTranspose_mul_self A)

end SymPlGH.Paper
