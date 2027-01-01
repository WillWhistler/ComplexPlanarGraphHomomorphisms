module

public import SymPlGH.Problem.AllOnesFrameComponent
public import SymPlGH.Problem.NumberFieldRoots
public import SymPlGH.Hardness.Ordinary.ClassFormLifted

/-!
# The ordinary frame is the scalar line

Lemma 10.8, last paragraph: the whole ordinary frame is the scalar line. Over a number
field, the matrices with a zero entry or with all ratios of nonzero entries
roots of unity form a closed set: the union of the coordinate hyperplanes
and of the finitely many lines through matrices of roots of unity
(`isClosed_zeroOrTorsion`). An irreducible set through `J` inside it lies on
the line `kJ` (`allOnesComponent_subset_scalar`). With Lemma 31.4, the
component through `J` of the closure of the scalar multiples of the actual
binaries is the scalar line (`ordinaryFrame_scalar`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH SymPlGH.TwoSorted SymPlGH
open scoped BigOperators Classical

variable {X K : Type} [Fintype X] [Field K]

/-- A zero entry, or root-of-unity ratios between nonzero entries. -/
def ZeroOrTorsion (T : Matrix X X K) : Prop :=
  (∃ i j, T i j = 0) ∨ HasTorsionRatios (fun p : X × X => T p.1 p.2)

/-- The hyperplane `T i j = 0`. -/
def hyperplane (p : X × X) : Set (Matrix X X K) := {T | T p.1 p.2 = 0}

/-- The line through `N`, by its two-by-two minors. -/
def lineThrough (N : Matrix X X K) : Set (Matrix X X K) :=
  {T | ∀ p p' : X × X, T p.1 p.2 * N p'.1 p'.2 = T p'.1 p'.2 * N p.1 p.2}

/-- Matrices of roots of unity. -/
def rootMatrices (K : Type) [Field K] (X : Type) : Set (Matrix X X K) :=
  {N | ∀ i j, ∃ k : ℕ, 0 < k ∧ N i j ^ k = 1}

/-- Over a number field, there are finitely many root matrices. -/
theorem rootMatrices_finite [NumberField K] : (rootMatrices K X).Finite := by
  have hR := SymPlGH.Problem.finite_roots_of_unity_in_number_field K
  have hrow : ({r : X → K | ∀ j, r j ∈ {z : K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1}}).Finite := by
    have := Set.Finite.pi (t := fun _ : X => {z : K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1}) (fun _ => hR)
    simpa [Set.pi] using this
  have := Set.Finite.pi (t := fun _ : X => {r : X → K | ∀ j,
    r j ∈ {z : K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1}}) (fun _ => hrow)
  apply this.subset
  intro N hN i _
  exact hN i

omit [Fintype X] in
/-- The zero locus of a polynomial in the matrix coordinates is closed in the frame topology. -/
theorem isClosed_zeroLocusMatrix (P : MvPolynomial (X × X) K) :
    @IsClosed (Matrix X X K) (matrixFrameTopology X K)
      {T | MvPolynomial.eval (matrixCoordinates T) P = 0} := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  let : TopologicalSpace (X × X → K) := affinePolynomialTopology (X × X) K
  have hc : IsClosed {x : X × X → K | MvPolynomial.eval x P = 0} :=
    (isClosed_affinePolynomialTopology_iff _).mpr (polynomialClosure_zeroLocus P)
  exact hc.preimage continuous_induced_dom

omit [Fintype X] in
/-- Each coordinate hyperplane of matrices is closed in the frame topology. -/
theorem isClosed_hyperplane (p : X × X) :
    @IsClosed (Matrix X X K) (matrixFrameTopology X K) (hyperplane p) := by
  have := isClosed_zeroLocusMatrix (X := X) (K := K) (MvPolynomial.X p)
  simpa [hyperplane, matrixCoordinates] using this

omit [Fintype X] in
/-- The line through a matrix is closed in the frame topology. -/
theorem isClosed_lineThrough (N : Matrix X X K) :
    @IsClosed (Matrix X X K) (matrixFrameTopology X K) (lineThrough N) := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  have : lineThrough N = ⋂ p : X × X, ⋂ p' : X × X,
      {T | MvPolynomial.eval (matrixCoordinates T)
        (MvPolynomial.X p * MvPolynomial.C (N p'.1 p'.2) -
          MvPolynomial.X p' * MvPolynomial.C (N p.1 p.2)) = 0} := by
    ext T
    simp [lineThrough, matrixCoordinates, sub_eq_zero]
  rw [this]
  exact isClosed_iInter fun p => isClosed_iInter fun p' => isClosed_zeroLocusMatrix _

/-- `ZeroOrTorsion` is the union of the hyperplanes and the lines through
matrices of roots of unity. -/
theorem zeroOrTorsion_eq :
    {T : Matrix X X K | ZeroOrTorsion T} =
      (⋃ p : X × X, hyperplane p) ∪ ⋃ N ∈ rootMatrices K X, lineThrough N := by
  ext T
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, ZeroOrTorsion, hyperplane,
    exists_prop]
  constructor
  · rintro (⟨i, j, h⟩ | h)
    · exact Or.inl ⟨(i, j), h⟩
    · by_cases hz : ∃ i j, T i j = 0
      · obtain ⟨i, j, h0⟩ := hz
        exact Or.inl ⟨(i, j), h0⟩
      push Not at hz
      by_cases hX : Nonempty X
      · obtain ⟨x0⟩ := hX
        right
        refine ⟨fun i j => T i j / T x0 x0, fun i j => ?_, fun p p' => ?_⟩
        · obtain ⟨k, hk, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp
            (h (i, j) (x0, x0) (hz i j) (hz x0 x0))
          exact ⟨k, hk, hp⟩
        · have := hz x0 x0
          field_simp
      · right
        refine ⟨T, fun i => absurd ⟨i⟩ hX, fun p => absurd ⟨p.1⟩ hX⟩
  · rintro (⟨p, h⟩ | ⟨N, hN, hT⟩)
    · exact Or.inl ⟨p.1, p.2, h⟩
    · by_cases hz : ∃ i j, T i j = 0
      · exact Or.inl hz
      right
      intro p p' hp hp'
      have hNp : N p.1 p.2 ≠ 0 := by
        obtain ⟨k, hk, h⟩ := hN p.1 p.2
        intro h0; rw [h0, zero_pow hk.ne'] at h; exact zero_ne_one h
      have hNp' : N p'.1 p'.2 ≠ 0 := by
        obtain ⟨k, hk, h⟩ := hN p'.1 p'.2
        intro h0; rw [h0, zero_pow hk.ne'] at h; exact zero_ne_one h
      have e : T p.1 p.2 / T p'.1 p'.2 = N p.1 p.2 / N p'.1 p'.2 := by
        rw [div_eq_div_iff hp' hNp']
        rw [mul_comm (N p.1 p.2)]; exact hT p p'
      rw [e]
      obtain ⟨k, hk, h1⟩ := hN p.1 p.2
      obtain ⟨k', hk', h2⟩ := hN p'.1 p'.2
      have t1 : IsOfFinOrder (N p.1 p.2) := isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, h1⟩
      have t2 : IsOfFinOrder (N p'.1 p'.2) := isOfFinOrder_iff_pow_eq_one.mpr ⟨k', hk', h2⟩
      apply isOfFinOrder_iff_pow_eq_one.mpr
      refine ⟨k * k', Nat.mul_pos hk hk', ?_⟩
      rw [div_pow, pow_mul, h1, one_pow, mul_comm, pow_mul, h2, one_pow, div_one]

/-- **(Lemma 10.8), last paragraph**: the matrices with a zero or with torsion
ratios form a closed set. -/
theorem isClosed_zeroOrTorsion [NumberField K] :
    @IsClosed (Matrix X X K) (matrixFrameTopology X K) {T | ZeroOrTorsion T} := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  rw [zeroOrTorsion_eq]
  exact (isClosed_iUnion_of_finite fun p => isClosed_hyperplane p).union
    (rootMatrices_finite.isClosed_biUnion fun N _ => isClosed_lineThrough N)

/-! ### Corollary 31.5 at a presentation -/
open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement in
/-- The scalar multiples of the actual binaries of an ordinary
presentation, as matrices at two distinct marks. -/
def actualBinaryMatrices {q : ℕ} (P : Presentation q) : Set (Matrix (Fin q) (Fin q) P.field.K) :=
  {T | ∃ t ∈ ordinaryMarkedTensors (Matrix.of P.interaction.table) 2, ∃ c : P.field.K,
    T = c • Matrix.of fun x y => t ![x, y]}


end SymPlGH.Hardness.Ordinary
