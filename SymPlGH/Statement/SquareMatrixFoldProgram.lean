module

public import SymPlGH.Statement.FieldArithmeticProgram
public import SymPlGH.Statement.CoordinateVariableProduct
public import SymPlGH.Statement.CoordinateVariableProductSize
public import SymPlGH.Complexity.Structured.FinitePiGet
public import SymPlGH.Complexity.Structured.FinitePiSet
public import SymPlGH.Complexity.Structured.FinitePiPermutation
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Finite
public import Mathlib.Tactic

/-!
# Products of square matrices over a fixed presented field

For a fixed size `n` and a fixed number-field presentation `P`, an `n × n` matrix over `P.K` is
encoded as the nested finite-Pi word of its rows. This module gives standard-TM2 programs for

* one matrix product (`squareMatrixMulProgram`), each output entry a fixed sum of `n` exact
  field products;
* the product of an input-length list of matrices (`squareMatrixListProductProgram`), with the
  height bound that every prefix product has one common coordinate denominator whose binary
  length, with that of the numerator bound, is linear in the consumed input;
* the product of a word in a fixed finite table of matrices, given by its letters
  (`squareMatrixWordProgram`), and its trace (`squareMatrixWordTraceProgram`).

The case `n = 2` is the two-colour transfer fold of
`Problem/PlanarGHBinaryLowDegreeMatrixFoldProgram.lean`; the arguments are the same with the
two intermediate colours replaced by `n`.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.Statement

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open scoped Classical

variable {d : ℕ} (P : Presentation d) (n : ℕ)

/-! ## Encoding and one product -/

/-- The nested finite-Pi word of an `n × n` matrix, by rows. -/
noncomputable abbrev squareMatrixBits : BitEncoding (Matrix (Fin n) (Fin n) P.K) :=
  homogeneousFinitePiEncoding (homogeneousFinitePiEncoding P.bitEncoding n) n

/-- The row encoding. -/
noncomputable abbrev squareRowBits : BitEncoding (Fin n → P.K) :=
  homogeneousFinitePiEncoding P.bitEncoding n

/-- The encoding of a pair of matrices. -/
noncomputable abbrev squarePairBits :
    BitEncoding (Matrix (Fin n) (Fin n) P.K × Matrix (Fin n) (Fin n) P.K) :=
  prodBitEncoding (squareMatrixBits P n) (squareMatrixBits P n)

/-- Read one entry of the first or second matrix of a pair. -/
noncomputable def squareCell (which : Bool) (row column : Fin n) :
    Program (Matrix (Fin n) (Fin n) P.K × Matrix (Fin n) (Fin n) P.K) P.K
      (squarePairBits P n) P.bitEncoding := by
  let selected : Program _ _ (squarePairBits P n) (squareMatrixBits P n) :=
    if which then projectSecond (squareMatrixBits P n) (squareMatrixBits P n)
    else projectFirst (squareMatrixBits P n) (squareMatrixBits P n)
  exact (finitePiGet (fun _ : Fin n => P.bitEncoding) column).comp
    ((finitePiGet (fun _ : Fin n => squareRowBits P n) row).comp selected)

/-- The cell program reads the selected matrix entry. -/
@[simp] theorem squareCell_run (which : Bool) (row column : Fin n)
    (A B : Matrix (Fin n) (Fin n) P.K) :
    (squareCell P n which row column).run (A, B) = (if which then B else A) row column := by
  cases which <;> rfl

/-- The partial sum `∑_{k ∈ ks} A i k * B k j`. -/
noncomputable def squareCellSum (i j : Fin n) : List (Fin n) →
    Program (Matrix (Fin n) (Fin n) P.K × Matrix (Fin n) (Fin n) P.K) P.K
      (squarePairBits P n) P.bitEncoding
  | [] => constant (squarePairBits P n) P.bitEncoding 0
  | k :: ks => P.additionProgram.comp
      ((P.multiplicationProgram.comp
        ((squareCell P n false i k).fanout (squareCell P n true k j))).fanout
        (squareCellSum i j ks))

/-- The cell sum program computes the partial product entry. -/
theorem squareCellSum_run (i j : Fin n) (ks : List (Fin n))
    (A B : Matrix (Fin n) (Fin n) P.K) :
    (squareCellSum P n i j ks).run (A, B) = (ks.map fun k => A i k * B k j).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
      change P.additionProgram.run (P.multiplicationProgram.run (A i k, B k j),
        (squareCellSum P n i j ks).run (A, B)) = _
      rw [ih]
      simp

/-- Row `i` of the product, filled at the columns of a list. -/
noncomputable def squareRowProgram (i : Fin n) : List (Fin n) →
    Program (Matrix (Fin n) (Fin n) P.K × Matrix (Fin n) (Fin n) P.K) (Fin n → P.K)
      (squarePairBits P n) (squareRowBits P n)
  | [] => constant (squarePairBits P n) (squareRowBits P n) (fun _ => 0)
  | c :: cs => (finitePiSet (fun _ : Fin n => P.bitEncoding) c).comp
      ((squareRowProgram i cs).fanout (squareCellSum P n i c (List.finRange n)))

/-- Running `squareRowProgram` on `(A, B) c` returns `if c ∈ cs then (A * B) i c else 0`. -/
theorem squareRowProgram_run (i : Fin n) (cs : List (Fin n))
    (A B : Matrix (Fin n) (Fin n) P.K) (c : Fin n) :
    (squareRowProgram P n i cs).run (A, B) c = if c ∈ cs then (A * B) i c else 0 := by
  induction cs with
  | nil => rfl
  | cons c' cs ih =>
      change Function.update ((squareRowProgram P n i cs).run (A, B)) c'
        ((squareCellSum P n i c' (List.finRange n)).run (A, B)) c = _
      rw [squareCellSum_run]
      by_cases h : c = c'
      · subst h
        simp [Matrix.mul_apply, Fin.sum_univ_def]
      · rw [Function.update_of_ne h, ih]
        simp [h]

/-- The product, filled at the rows of a list. -/
noncomputable def squareMatProgram : List (Fin n) →
    Program (Matrix (Fin n) (Fin n) P.K × Matrix (Fin n) (Fin n) P.K)
      (Matrix (Fin n) (Fin n) P.K) (squarePairBits P n) (squareMatrixBits P n)
  | [] => constant (squarePairBits P n) (squareMatrixBits P n) (fun _ _ => 0)
  | r :: rs => (finitePiSet (fun _ : Fin n => squareRowBits P n) r).comp
      ((squareMatProgram rs).fanout (squareRowProgram P n r (List.finRange n)))

/-- Running `squareMatProgram` on `(A, B) r c` returns `if r ∈ rs then (A * B) r c else 0`. -/
theorem squareMatProgram_run (rs : List (Fin n)) (A B : Matrix (Fin n) (Fin n) P.K)
    (r c : Fin n) :
    (squareMatProgram P n rs).run (A, B) r c = if r ∈ rs then (A * B) r c else 0 := by
  induction rs with
  | nil => rfl
  | cons r' rs ih =>
      change Function.update (fun r₁ => (squareMatProgram P n rs).run (A, B) r₁) r'
        ((squareRowProgram P n r' (List.finRange n)).run (A, B)) r c = _
      by_cases h : r = r'
      · subst h
        rw [Function.update_self, squareRowProgram_run]
        simp
      · rw [Function.update_of_ne h, ih]
        simp [h]

/-- **One product of `n × n` matrices** as a standard-TM2 program. -/
noncomputable def squareMatrixMulProgram :
    Program (Matrix (Fin n) (Fin n) P.K × Matrix (Fin n) (Fin n) P.K)
      (Matrix (Fin n) (Fin n) P.K) (squarePairBits P n) (squareMatrixBits P n) :=
  (squareMatProgram P n (List.finRange n)).transport (fun pair => pair.1 * pair.2) (by
    intro pair
    rcases pair with ⟨A, B⟩
    funext r c
    rw [squareMatProgram_run]
    simp)

/-- Running `squareMatrixMulProgram` on `(A, B)` returns `A * B`. -/
@[simp] theorem squareMatrixMulProgram_run (A B : Matrix (Fin n) (Fin n) P.K) :
    (squareMatrixMulProgram P n).run (A, B) = A * B := rfl

/-! ## Coordinate bounds of products -/

/-- All rational coordinates of the entries of a matrix. -/
def squareMatrixCoordinateValues (M : Matrix (Fin n) (Fin n) P.K) : Finset ℚ :=
  Finset.univ.image (fun ij : Fin n × Fin n × Fin P.dimension =>
    P.coordinates (M ij.1 ij.2.1) ij.2.2)

/-- Coordinates of entries are coordinate values. -/
theorem squareMatrixCoordinate_mem (M : Matrix (Fin n) (Fin n) P.K) (i j : Fin n)
    (k : Fin P.dimension) :
    P.coordinates (M i j) k ∈ squareMatrixCoordinateValues P n M := by
  unfold squareMatrixCoordinateValues
  exact Finset.mem_image.mpr ⟨(i, j, k), Finset.mem_univ _, rfl⟩

/-- Every entry is bounded by the common denominator and numerator bound of the matrix. -/
theorem squareMatrix_coordinateBound_self (M : Matrix (Fin n) (Fin n) P.K) (i j : Fin n) :
    P.CoordinateBound
      (commonDenominator (squareMatrixCoordinateValues P n M))
      (commonNumeratorBound (squareMatrixCoordinateValues P n M))
      (M i j) := by
  refine ⟨commonDenominator_pos _, ?_⟩
  intro k
  let q := P.coordinates (M i j) k
  exact ⟨commonNumerator (squareMatrixCoordinateValues P n M) q,
    (commonNumerator_eq _ (squareMatrixCoordinate_mem P n M i j k)).symm,
    commonNumerator_natAbs_le _ (squareMatrixCoordinate_mem P n M i j k)⟩

/-- One product preserves a common bound across all entries; the factor `n` counts the
intermediate indices. -/
theorem squareMatrix_coordinateBound_mul (A B : Matrix (Fin n) (Fin n) P.K)
    (DA BA DB BB : ℕ)
    (hA : ∀ i j, P.CoordinateBound DA BA (A i j))
    (hB : ∀ i j, P.CoordinateBound DB BB (B i j))
    (hDA : 0 < DA) (hDB : 0 < DB) (i j : Fin n) :
    P.CoordinateBound
      (DA * DB * commonDenominator P.structureValues)
      (n * (P.dimension * P.dimension * BA * BB * commonNumeratorBound P.structureValues))
      ((A * B) i j) := by
  let D := DA * DB * commonDenominator P.structureValues
  let N := P.dimension * P.dimension * BA * BB * commonNumeratorBound P.structureValues
  have hterm (k : Fin n) : P.CoordinateBound D N (A i k * B k j) := by
    simpa only [D, N] using ((hA i k).mul P (hB k j))
  rw [Matrix.mul_apply]
  have hsum := Presentation.CoordinateBound.finset_sum P
    (Finset.univ : Finset (Fin n)) (fun k => A i k * B k j) D N
    (Nat.mul_pos (Nat.mul_pos hDA hDB) (commonDenominator_pos P.structureValues))
    (by intro k _; exact hterm k)
  simpa only [Finset.card_univ, Fintype.card_fin] using hsum

/-- The denominator factor contributed by one input matrix. -/
def squareMatrixDenFactor (M : Matrix (Fin n) (Fin n) P.K) : ℕ :=
  commonDenominator (squareMatrixCoordinateValues P n M) * commonDenominator P.structureValues

/-- The numerator factor contributed by one input matrix. -/
def squareMatrixNumFactor (M : Matrix (Fin n) (Fin n) P.K) : ℕ :=
  n * P.dimension * P.dimension * commonNumeratorBound (squareMatrixCoordinateValues P n M) *
    commonNumeratorBound P.structureValues

/-- **Every prefix product has a common coordinate denominator**, a product of one factor per
input matrix, and likewise a numerator bound. -/
theorem squareMatrixFold_coordinateBound (initial : Matrix (Fin n) (Fin n) P.K)
    (entries : List (Matrix (Fin n) (Fin n) P.K)) (D0 B0 : ℕ) (hD0 : 0 < D0)
    (hinitial : ∀ i j, P.CoordinateBound D0 B0 (initial i j)) (i j : Fin n) :
    P.CoordinateBound
      (D0 * (entries.map (squareMatrixDenFactor P n)).prod)
      (B0 * (entries.map (squareMatrixNumFactor P n)).prod)
      (entries.foldl (fun state entry => state * entry) initial i j) := by
  induction entries generalizing initial D0 B0 with
  | nil => simpa using hinitial i j
  | cons head tail ih =>
      have hpos : 0 < D0 * squareMatrixDenFactor P n head :=
        Nat.mul_pos hD0 (Nat.mul_pos (commonDenominator_pos _)
          (commonDenominator_pos P.structureValues))
      have hstep (a b : Fin n) :
          P.CoordinateBound (D0 * squareMatrixDenFactor P n head)
            (B0 * squareMatrixNumFactor P n head) ((initial * head) a b) := by
        have h := squareMatrix_coordinateBound_mul P n initial head D0 B0
          (commonDenominator (squareMatrixCoordinateValues P n head))
          (commonNumeratorBound (squareMatrixCoordinateValues P n head))
          hinitial (squareMatrix_coordinateBound_self P n head) hD0
          (commonDenominator_pos _) a b
        simpa [squareMatrixDenFactor, squareMatrixNumFactor, Nat.mul_assoc, Nat.mul_left_comm,
          Nat.mul_comm] using h
      have htail := ih (initial * head) (D0 * squareMatrixDenFactor P n head)
        (B0 * squareMatrixNumFactor P n head) hpos hstep
      simpa only [List.foldl_cons, List.map_cons, List.prod_cons, Nat.mul_assoc] using htail

/-! ## Sizes -/

/-- There are at most `n * n * d` coordinate values. -/
theorem squareMatrixCoordinateValues_card_le (M : Matrix (Fin n) (Fin n) P.K) :
    (squareMatrixCoordinateValues P n M).card ≤ n * n * P.dimension := by
  unfold squareMatrixCoordinateValues
  have h := Finset.card_image_le
    (s := (Finset.univ : Finset (Fin n × Fin n × Fin P.dimension)))
    (f := fun ij => P.coordinates (M ij.1 ij.2.1) ij.2.2)
  simpa [Fintype.card_prod, ← Nat.mul_assoc] using h

/-- Each coordinate is no larger than the matrix encoding. -/
theorem squareMatrix_coordinateSize_le_matrixSize (M : Matrix (Fin n) (Fin n) P.K)
    (i j : Fin n) (k : Fin P.dimension) :
    ratBitEncoding.size (P.coordinates (M i j) k) ≤ (squareMatrixBits P n).size M := by
  have hentry : P.bitEncoding.size (M i j) ≤ (squareMatrixBits P n).size M :=
    (finitePiBitEncoding_entry_size_le (fun _ : Fin n => P.bitEncoding) (M i) j).trans
      (finitePiBitEncoding_entry_size_le
        (fun _ : Fin n => homogeneousFinitePiEncoding P.bitEncoding n) M i)
  exact (P.coordinate_size_le_fieldSize (M i j) k).trans hentry

/-- The common denominator has size linear in the matrix size. -/
theorem squareMatrixDenominator_size_le (M : Matrix (Fin n) (Fin n) P.K) :
    Nat.size (commonDenominator (squareMatrixCoordinateValues P n M)) ≤
      1 + n * n * P.dimension * (squareMatrixBits P n).size M := by
  have hentry (q : ℚ) (hq : q ∈ squareMatrixCoordinateValues P n M) :
      Nat.size q.den ≤ (squareMatrixBits P n).size M := by
    obtain ⟨⟨i, j, k⟩, _, rfl⟩ := Finset.mem_image.mp hq
    exact (Nat.size_le_size (den_le_ratHeight _)).trans
      ((heightSize_le_rationalSize _).trans (squareMatrix_coordinateSize_le_matrixSize P n M i j k))
  have hsum : (∑ q ∈ squareMatrixCoordinateValues P n M, Nat.size q.den) ≤
      (squareMatrixCoordinateValues P n M).card * (squareMatrixBits P n).size M := by
    calc _ ≤ ∑ _q ∈ squareMatrixCoordinateValues P n M, (squareMatrixBits P n).size M :=
          Finset.sum_le_sum fun q hq => hentry q hq
      _ = _ := by simp
  have hmul := Nat.mul_le_mul_right ((squareMatrixBits P n).size M)
    (squareMatrixCoordinateValues_card_le P n M)
  exact (size_commonDenominator_le _).trans (Nat.add_le_add_left (hsum.trans hmul) 1)

/-- The numerator bound has size linear in the matrix size. -/
theorem squareMatrixNumerator_size_le (M : Matrix (Fin n) (Fin n) P.K) :
    Nat.size (commonNumeratorBound (squareMatrixCoordinateValues P n M)) ≤
      3 + (n * n * P.dimension + 1) * (squareMatrixBits P n).size M := by
  have hentry (q : ℚ) (hq : q ∈ squareMatrixCoordinateValues P n M) :
      Nat.size (ratHeight q) ≤ (squareMatrixBits P n).size M := by
    obtain ⟨⟨i, j, k⟩, _, rfl⟩ := Finset.mem_image.mp hq
    exact (heightSize_le_rationalSize _).trans
      (squareMatrix_coordinateSize_le_matrixSize P n M i j k)
  exact (size_commonNumeratorBound_le (squareMatrixCoordinateValues P n M)
    ((squareMatrixBits P n).size M) hentry).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.succ_le_succ (squareMatrixCoordinateValues_card_le P n M))) 3)

/-- A fixed coefficient for the encoded size of one product factor. -/
def squareMatrixFactorCost : ℕ :=
  12 + (2 * (n * n * P.dimension) + 1) + 2 * Nat.size P.dimension + Nat.size n +
    Nat.size (commonDenominator P.structureValues) +
    Nat.size (commonNumeratorBound P.structureValues)

/-- The denominator and numerator factors have size linear in the matrix size. -/
theorem squareMatrixFactors_size_le (M : Matrix (Fin n) (Fin n) P.K) :
    Nat.size (squareMatrixDenFactor P n M) + Nat.size (squareMatrixNumFactor P n M) ≤
      squareMatrixFactorCost P n * ((squareMatrixBits P n).size M + 1) := by
  have hden := squareMatrixDenominator_size_le P n M
  have hnum := squareMatrixNumerator_size_le P n M
  have h1 := natBitEncoding_size_mul_le (commonDenominator (squareMatrixCoordinateValues P n M))
    (commonDenominator P.structureValues)
  have h2 := natBitEncoding_size_mul_le n P.dimension
  have h3 := natBitEncoding_size_mul_le (n * P.dimension) P.dimension
  have h4 := natBitEncoding_size_mul_le (n * P.dimension * P.dimension)
    (commonNumeratorBound (squareMatrixCoordinateValues P n M))
  have h5 := natBitEncoding_size_mul_le
    (n * P.dimension * P.dimension * commonNumeratorBound (squareMatrixCoordinateValues P n M))
    (commonNumeratorBound P.structureValues)
  simp only [natBitEncoding_size_eq_natSize] at h1 h2 h3 h4 h5
  have hcoef : n * n * P.dimension * (squareMatrixBits P n).size M +
      (n * n * P.dimension + 1) * (squareMatrixBits P n).size M ≤
      squareMatrixFactorCost P n * (squareMatrixBits P n).size M := by
    rw [show n * n * P.dimension * (squareMatrixBits P n).size M +
        (n * n * P.dimension + 1) * (squareMatrixBits P n).size M =
        (2 * (n * n * P.dimension) + 1) * (squareMatrixBits P n).size M by ring]
    exact Nat.mul_le_mul_right _ (by unfold squareMatrixFactorCost; omega)
  have hK : 8 + 2 * Nat.size P.dimension + Nat.size n +
      Nat.size (commonDenominator P.structureValues) +
      Nat.size (commonNumeratorBound P.structureValues) ≤ squareMatrixFactorCost P n := by
    unfold squareMatrixFactorCost; omega
  rw [Nat.mul_add, Nat.mul_one]
  unfold squareMatrixDenFactor squareMatrixNumFactor
  omega

/-- The bound sizes of a product fold grow linearly. -/
theorem squareMatrixFold_boundSizes (initial : Matrix (Fin n) (Fin n) P.K)
    (entries : List (Matrix (Fin n) (Fin n) P.K)) :
    Nat.size (commonDenominator (squareMatrixCoordinateValues P n initial) *
        (entries.map (squareMatrixDenFactor P n)).prod) +
      Nat.size (commonNumeratorBound (squareMatrixCoordinateValues P n initial) *
        (entries.map (squareMatrixNumFactor P n)).prod) ≤
      6 + (2 * (n * n * P.dimension) + 1) * (squareMatrixBits P n).size initial +
        2 * squareMatrixFactorCost P n *
          listEncodingTokenCount (squareMatrixBits P n) entries := by
  have hden := squareMatrixDenominator_size_le P n initial
  have hnum := squareMatrixNumerator_size_le P n initial
  have hfactorD (M : Matrix (Fin n) (Fin n) P.K) :
      Nat.size (squareMatrixDenFactor P n M) ≤
        squareMatrixFactorCost P n * ((squareMatrixBits P n).size M + 1) := by
    have h := squareMatrixFactors_size_le P n M
    omega
  have hfactorB (M : Matrix (Fin n) (Fin n) P.K) :
      Nat.size (squareMatrixNumFactor P n M) ≤
        squareMatrixFactorCost P n * ((squareMatrixBits P n).size M + 1) := by
    have h := squareMatrixFactors_size_le P n M
    omega
  have hprodD := size_map_prod_le (squareMatrixBits P n) (squareMatrixDenFactor P n)
    (squareMatrixFactorCost P n) hfactorD entries
  have hprodB := size_map_prod_le (squareMatrixBits P n) (squareMatrixNumFactor P n)
    (squareMatrixFactorCost P n) hfactorB entries
  have hmulD := natBitEncoding_size_mul_le
    (commonDenominator (squareMatrixCoordinateValues P n initial))
    (entries.map (squareMatrixDenFactor P n)).prod
  have hmulB := natBitEncoding_size_mul_le
    (commonNumeratorBound (squareMatrixCoordinateValues P n initial))
    (entries.map (squareMatrixNumFactor P n)).prod
  simp only [natBitEncoding_size_eq_natSize] at hmulD hmulB
  have hcoeff : n * n * P.dimension * (squareMatrixBits P n).size initial +
      (n * n * P.dimension + 1) * (squareMatrixBits P n).size initial =
      (2 * (n * n * P.dimension) + 1) * (squareMatrixBits P n).size initial := by ring
  have htoken : squareMatrixFactorCost P n * listEncodingTokenCount (squareMatrixBits P n) entries +
      squareMatrixFactorCost P n * listEncodingTokenCount (squareMatrixBits P n) entries =
      2 * squareMatrixFactorCost P n * listEncodingTokenCount (squareMatrixBits P n) entries := by
    ring
  omega

/-- The encoded size of an `n` by `n` matrix is bounded in terms of an entry size bound. -/
theorem squareMatrixBits_size_le_of_entryBound (M : Matrix (Fin n) (Fin n) P.K) (bound : ℕ)
    (hentry : ∀ i j, P.bitEncoding.size (M i j) ≤ bound) :
    (squareMatrixBits P n).size M ≤ 2 * (n * (2 * (n * (bound + 1) + 1) + 1) + 1) := by
  have hrow (i : Fin n) :
      (homogeneousFinitePiEncoding P.bitEncoding n).size (M i) ≤ 2 * (n * (bound + 1) + 1) :=
    finitePiBitEncoding_size_le (fun _ : Fin n => P.bitEncoding) (M i) bound (hentry i)
  exact finitePiBitEncoding_size_le
    (fun _ : Fin n => homogeneousFinitePiEncoding P.bitEncoding n) M
    (2 * (n * (bound + 1) + 1)) hrow

/-! ## The fold -/

/-- An affine map `y ↦ p y + q` with natural coefficients carries a bound `y' ≤ y u` with
`u ≥ 1` to `p y' + q ≤ (p y + q) u`. -/
theorem squareAffine_le_mul (p q y y' u : ℕ) (hu : 1 ≤ u) (h : y' ≤ y * u) :
    p * y' + q ≤ (p * y + q) * u := by
  have h1 : p * y' ≤ p * (y * u) := Nat.mul_le_mul_left p h
  have h2 : q ≤ q * u := Nat.le_mul_of_pos_right q hu
  calc p * y' + q ≤ p * (y * u) + q * u := Nat.add_le_add h1 h2
    _ = (p * y + q) * u := by ring

/-- A linear budget for the two shared coordinate factors after a product. -/
def squareMatrixFoldHeightCost : ℕ :=
  6 + (2 * (n * n * P.dimension) + 1) + 2 * squareMatrixFactorCost P n

/-- The entry budget after a product: `2 (dim (3 x + 7) + 1)` at the height budget. -/
def squareMatrixEntryCost : ℕ :=
  (2 * P.dimension) * (3 * squareMatrixFoldHeightCost P n + 7) + 2

/-- A linear bit budget for the whole accumulator. -/
def squareMatrixFoldCost : ℕ :=
  (2 * n) * ((2 * n) * squareMatrixEntryCost P n + (2 * n + 2)) + (2 * n + 2)

/-- A product fold has size linear in the input size. -/
theorem squareMatrixFold_size_le (initial : Matrix (Fin n) (Fin n) P.K)
    (entries : List (Matrix (Fin n) (Fin n) P.K)) :
    (squareMatrixBits P n).size (entries.foldl (fun state entry => state * entry) initial) ≤
      squareMatrixFoldCost P n *
        ((squareMatrixBits P n).size initial +
          listEncodingTokenCount (squareMatrixBits P n) entries) := by
  have hfactor := squareMatrixFold_boundSizes P n initial entries
  have hT : 1 ≤ listEncodingTokenCount (squareMatrixBits P n) entries := by
    induction entries with
    | nil => simp [listEncodingTokenCount]
    | cons entry tail ih =>
        simp only [listEncodingTokenCount]
        omega
  have hu : 1 ≤ (squareMatrixBits P n).size initial +
      listEncodingTokenCount (squareMatrixBits P n) entries := by omega
  have hx : Nat.size (commonNumeratorBound (squareMatrixCoordinateValues P n initial) *
        (entries.map (squareMatrixNumFactor P n)).prod) +
      Nat.size (commonDenominator (squareMatrixCoordinateValues P n initial) *
        (entries.map (squareMatrixDenFactor P n)).prod) ≤
      squareMatrixFoldHeightCost P n * ((squareMatrixBits P n).size initial +
        listEncodingTokenCount (squareMatrixBits P n) entries) := by
    have a1 : 6 ≤ 6 * ((squareMatrixBits P n).size initial +
        listEncodingTokenCount (squareMatrixBits P n) entries) := Nat.le_mul_of_pos_right 6 hu
    have a2 := Nat.mul_le_mul_left (2 * (n * n * P.dimension) + 1)
      (Nat.le_add_right ((squareMatrixBits P n).size initial)
        (listEncodingTokenCount (squareMatrixBits P n) entries))
    have a3 := Nat.mul_le_mul_left (2 * squareMatrixFactorCost P n)
      (Nat.le_add_left (listEncodingTokenCount (squareMatrixBits P n) entries)
        ((squareMatrixBits P n).size initial))
    have hsplit : squareMatrixFoldHeightCost P n * ((squareMatrixBits P n).size initial +
          listEncodingTokenCount (squareMatrixBits P n) entries) =
        6 * ((squareMatrixBits P n).size initial +
          listEncodingTokenCount (squareMatrixBits P n) entries) +
        (2 * (n * n * P.dimension) + 1) * ((squareMatrixBits P n).size initial +
          listEncodingTokenCount (squareMatrixBits P n) entries) +
        2 * squareMatrixFactorCost P n * ((squareMatrixBits P n).size initial +
          listEncodingTokenCount (squareMatrixBits P n) entries) := by
      unfold squareMatrixFoldHeightCost; ring
    rw [hsplit]
    omega
  have hentry (i j : Fin n) :
      P.bitEncoding.size (entries.foldl (fun state entry => state * entry) initial i j) ≤
        (2 * P.dimension) * (3 * (Nat.size (commonNumeratorBound
          (squareMatrixCoordinateValues P n initial) *
          (entries.map (squareMatrixNumFactor P n)).prod) +
          Nat.size (commonDenominator (squareMatrixCoordinateValues P n initial) *
          (entries.map (squareMatrixDenFactor P n)).prod)) + 7) + 2 := by
    have h := P.fieldSize_le_of_coordinateBound
      (squareMatrixFold_coordinateBound P n initial entries
        (commonDenominator (squareMatrixCoordinateValues P n initial))
        (commonNumeratorBound (squareMatrixCoordinateValues P n initial))
        (commonDenominator_pos _)
        (squareMatrix_coordinateBound_self P n initial) i j)
    calc _ ≤ _ := h
      _ = _ := by ring
  have hmatrix := squareMatrixBits_size_le_of_entryBound P n
    (entries.foldl (fun state entry => state * entry) initial) _ hentry
  have l1 := squareAffine_le_mul 3 7 _ _ _ hu hx
  have l2 := squareAffine_le_mul (2 * P.dimension) 2 _ _ _ hu l1
  have l3 := squareAffine_le_mul (2 * n) (2 * n + 2) _ _ _ hu l2
  have l4 := squareAffine_le_mul (2 * n) (2 * n + 2) _ _ _ hu l3
  have hshape : ∀ y : ℕ, 2 * (n * (2 * (n * (y + 1) + 1) + 1) + 1) =
      (2 * n) * ((2 * n) * y + (2 * n + 2)) + (2 * n + 2) := fun y => by ring
  rw [hshape] at hmatrix
  unfold squareMatrixFoldCost squareMatrixEntryCost
  exact hmatrix.trans l4

/-- Matrix product steps have bounded intermediate size. -/
theorem squareMatrixStep_prefixBound :
    IntermediateStateSizeBound (squareMatrixBits P n) (squareMatrixBits P n)
      (fun pair : Matrix (Fin n) (Fin n) P.K × Matrix (Fin n) (Fin n) P.K => pair.1 * pair.2)
      (monomialMajorant (squareMatrixFoldCost P n) 1) := by
  intro initial entries consumed remaining hsplit
  have hprefix : listEncodingTokenCount (squareMatrixBits P n) consumed ≤
      listEncodingTokenCount (squareMatrixBits P n) entries := by
    have happend := listBitEncoding_size_append (squareMatrixBits P n) consumed remaining
    rw [← hsplit] at happend
    simp only [listBitEncoding_size] at happend
    have hremaining : 1 ≤ listEncodingTokenCount (squareMatrixBits P n) remaining := by
      induction remaining with
      | nil => simp [listEncodingTokenCount]
      | cons entry tail ih =>
          simp only [listEncodingTokenCount]
          omega
    omega
  have hstate := squareMatrixFold_size_le P n initial consumed
  have hmono := Nat.mul_le_mul_left (squareMatrixFoldCost P n)
    (show (squareMatrixBits P n).size initial +
        listEncodingTokenCount (squareMatrixBits P n) consumed ≤
      2 * (squareMatrixBits P n).size initial + 1 +
        2 * listEncodingTokenCount (squareMatrixBits P n) entries + 1 by omega)
  simp only [stateAfter] at hstate ⊢
  simp only [monomialMajorant_eval, pow_one, inputEncoding, prodBitEncoding_size,
    listBitEncoding_size]
  exact hstate.trans hmono

/-- **The product of an input-length list of `n × n` matrices** after an initial matrix. -/
noncomputable def squareMatrixFoldProgram :
    Program (Matrix (Fin n) (Fin n) P.K × List (Matrix (Fin n) (Fin n) P.K))
      (Matrix (Fin n) (Fin n) P.K)
      (inputEncoding (squareMatrixBits P n) (squareMatrixBits P n)) (squareMatrixBits P n) :=
  threadedListFold (squareMatrixBits P n) (squareMatrixBits P n) (squareMatrixMulProgram P n)
    (squareMatrixFoldCost P n) 1 (squareMatrixStep_prefixBound P n)

/-- Running `squareMatrixFoldProgram` on `(initial, entries)` returns `entries.foldl (fun state
    entry => state * entry) initial`. -/
@[simp] theorem squareMatrixFoldProgram_run (initial : Matrix (Fin n) (Fin n) P.K)
    (entries : List (Matrix (Fin n) (Fin n) P.K)) :
    (squareMatrixFoldProgram P n).run (initial, entries) =
      entries.foldl (fun state entry => state * entry) initial := rfl

/-- **The product of an input-length list of `n × n` matrices.** -/
noncomputable def squareMatrixListProductProgram :
    Program (List (Matrix (Fin n) (Fin n) P.K)) (Matrix (Fin n) (Fin n) P.K)
      (listBitEncoding (squareMatrixBits P n)) (squareMatrixBits P n) := by
  let E := listBitEncoding (squareMatrixBits P n)
  let initial := constant E (squareMatrixBits P n) 1
  exact (squareMatrixFoldProgram P n).comp (initial.fanout (Program.identity E))

/-- Running `squareMatrixListProductProgram` on `entries` returns `entries.prod`. -/
@[simp] theorem squareMatrixListProductProgram_run (entries : List (Matrix (Fin n) (Fin n) P.K)) :
    (squareMatrixListProductProgram P n).run entries = entries.prod := by
  change entries.foldl (fun state entry => state * entry) 1 = entries.prod
  exact List.prod_eq_foldl.symm

/-! ## Words in a fixed table -/

variable {m : ℕ} (table : Fin m → Matrix (Fin n) (Fin n) P.K)

/-- **The product of a word in a fixed finite table of `n × n` matrices**, the word given by
its letters. -/
noncomputable def squareMatrixWordProgram :
    Program (List (Fin m)) (Matrix (Fin n) (Fin n) P.K)
      (listBitEncoding (finBitEncoding m)) (squareMatrixBits P n) :=
  (squareMatrixListProductProgram P n).comp
    (mapFramedList (ofFiniteDomain (finBitEncoding m) (squareMatrixBits P n) table))

/-- Running `squareMatrixWordProgram` on `word` returns `(word.map table).prod`. -/
@[simp] theorem squareMatrixWordProgram_run (word : List (Fin m)) :
    (squareMatrixWordProgram P n table).run word = (word.map table).prod := by
  change (squareMatrixListProductProgram P n).run
    ((mapFramedList (ofFiniteDomain (finBitEncoding m) (squareMatrixBits P n) table)).run word) = _
  rw [mapFramedList_run, squareMatrixListProductProgram_run]
  rfl

/-- The trace of a matrix: a fixed sum of `n` entries. -/
noncomputable def squareTraceSum : List (Fin n) →
    Program (Matrix (Fin n) (Fin n) P.K) P.K (squareMatrixBits P n) P.bitEncoding
  | [] => constant (squareMatrixBits P n) P.bitEncoding 0
  | k :: ks => P.additionProgram.comp
      (((finitePiGet (fun _ : Fin n => P.bitEncoding) k).comp
        (finitePiGet (fun _ : Fin n => squareRowBits P n) k)).fanout (squareTraceSum ks))

/-- The trace program sums the diagonal entries. -/
theorem squareTraceSum_run (ks : List (Fin n)) (M : Matrix (Fin n) (Fin n) P.K) :
    (squareTraceSum P n ks).run M = (ks.map fun k => M k k).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
      change P.additionProgram.run (M k k, (squareTraceSum P n ks).run M) = _
      rw [ih]
      simp

/-- **The trace of a word in a fixed finite table of `n × n` matrices.** -/
noncomputable def squareMatrixWordTraceProgram :
    Program (List (Fin m)) P.K (listBitEncoding (finBitEncoding m)) P.bitEncoding :=
  (squareTraceSum P n (List.finRange n)).comp (squareMatrixWordProgram P n table)

/-- The program computes the trace of the product of the matrices of a word. -/
@[simp] theorem squareMatrixWordTraceProgram_run (word : List (Fin m)) :
    (squareMatrixWordTraceProgram P n table).run word = ((word.map table).prod).trace := by
  change (squareTraceSum P n (List.finRange n)).run ((squareMatrixWordProgram P n table).run word) = _
  rw [squareTraceSum_run, squareMatrixWordProgram_run]
  simp [Matrix.trace, Fin.sum_univ_def]

end SymPlGH.Statement
