module

public import SymPlGH.Problem.Binary.BinaryLowDegreeMatrixCoordinateBound
public import SymPlGH.Statement.CoordinateVariableProductSize
public import Mathlib.Tactic

/-!
# Physical sizes of shared two-colour transfer factors

Every entry coordinate of a two-by-two input matrix is contained in its
framed matrix word. The shared denominator and numerator factors from
the transfer-product invariant therefore have binary length linear in
that matrix word.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH
open scoped Classical

/-- A two-by-two matrix has at most four times the field degree coordinate values. -/
theorem binaryMatrixCoordinateValues_card_le {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (M : Matrix (Fin 2) (Fin 2) P.K) :
    (binaryMatrixCoordinateValues P M).card ≤ 4 * P.dimension := by
  unfold binaryMatrixCoordinateValues
  have h := Finset.card_image_le
    (s := (Finset.univ : Finset
      (Fin 2 × Fin 2 × Fin P.dimension)))
    (f := fun ij => P.coordinates (M ij.1 ij.2.1) ij.2.2)
  simpa [Fintype.card_prod, ← Nat.mul_assoc] using h

/-- Each rational coordinate is part of a complete matrix entry word,
which is in turn part of the complete two-row table word. -/
theorem binaryMatrix_coordinateSize_le_matrixSize {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (M : Matrix (Fin 2) (Fin 2) P.K)
    (i j : Fin 2) (k : Fin P.dimension) :
    ratBitEncoding.size (P.coordinates (M i j) k) ≤
      (binaryTransferMatrixBits P).size M := by
  have hentry : P.bitEncoding.size (M i j) ≤
      (binaryTransferMatrixBits P).size M := by
    exact (finitePiBitEncoding_entry_size_le
      (fun _ : Fin 2 => P.bitEncoding) (M i) j).trans
      (finitePiBitEncoding_entry_size_le
        (fun _ : Fin 2 =>
          homogeneousFinitePiEncoding P.bitEncoding 2) M i)
  exact (P.coordinate_size_le_fieldSize (M i j) k).trans hentry

/-- The common denominator of the four matrix entries fits linearly
in the matrix word. -/
theorem binaryMatrixDenominator_size_le {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (M : Matrix (Fin 2) (Fin 2) P.K) :
    Nat.size
      (commonDenominator (binaryMatrixCoordinateValues P M)) ≤
      1 + 4 * P.dimension *
        (binaryTransferMatrixBits P).size M := by
  have hentry (q : ℚ)
      (hq : q ∈ binaryMatrixCoordinateValues P M) :
      Nat.size q.den ≤ (binaryTransferMatrixBits P).size M := by
    obtain ⟨⟨i, j, k⟩, _, rfl⟩ := Finset.mem_image.mp hq
    exact (Nat.size_le_size (den_le_ratHeight _)).trans
      ((heightSize_le_rationalSize _).trans
        (binaryMatrix_coordinateSize_le_matrixSize P M i j k))
  have hsum :
      (∑ q ∈ binaryMatrixCoordinateValues P M,
          Nat.size q.den) ≤
        (binaryMatrixCoordinateValues P M).card *
          (binaryTransferMatrixBits P).size M := by
    calc
      _ ≤ ∑ _q ∈ binaryMatrixCoordinateValues P M,
            (binaryTransferMatrixBits P).size M := by
          apply Finset.sum_le_sum
          intro q hq
          exact hentry q hq
      _ = _ := by simp
  have hD := size_commonDenominator_le
    (binaryMatrixCoordinateValues P M)
  have hcard := binaryMatrixCoordinateValues_card_le P M
  nlinarith

/-- The common numerator magnitude is also linearly priced by the
physical table word. -/
theorem binaryMatrixNumerator_size_le {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (M : Matrix (Fin 2) (Fin 2) P.K) :
    Nat.size
      (commonNumeratorBound (binaryMatrixCoordinateValues P M)) ≤
      3 + (4 * P.dimension + 1) *
        (binaryTransferMatrixBits P).size M := by
  have hentry (q : ℚ)
      (hq : q ∈ binaryMatrixCoordinateValues P M) :
      Nat.size (ratHeight q) ≤
        (binaryTransferMatrixBits P).size M := by
    obtain ⟨⟨i, j, k⟩, _, rfl⟩ := Finset.mem_image.mp hq
    exact (heightSize_le_rationalSize _).trans
      (binaryMatrix_coordinateSize_le_matrixSize P M i j k)
  have hB := size_commonNumeratorBound_le
    (binaryMatrixCoordinateValues P M)
    ((binaryTransferMatrixBits P).size M) hentry
  have hcard := binaryMatrixCoordinateValues_card_le P M
  nlinarith

/-- A fixed coefficient for the encoded size of one matrix-product
factor. Its dependence on the presentation is independent of the list
length and the actual input matrices. -/
def binaryMatrixFactorCost {d : ℕ}
    (P : SymPlGH.Statement.Presentation d) : ℕ :=
  12 + 9 * P.dimension + 2 * Nat.size P.dimension +
    Nat.size (commonDenominator P.structureValues) +
    Nat.size (commonNumeratorBound P.structureValues)

/-- The sum of the binary lengths of a transfer's denominator and
numerator factors is linear in the physical four-entry matrix word. -/
theorem binaryMatrixFactors_size_le {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (M : Matrix (Fin 2) (Fin 2) P.K) :
    Nat.size (binaryMatrixDenFactor P M) +
      Nat.size (binaryMatrixNumFactor P M) ≤
      binaryMatrixFactorCost P *
        ((binaryTransferMatrixBits P).size M + 1) := by
  let S := (binaryTransferMatrixBits P).size M
  let D := commonDenominator P.structureValues
  let B := commonNumeratorBound P.structureValues
  let K := binaryMatrixFactorCost P
  have hden := binaryMatrixDenominator_size_le P M
  have hnum := binaryMatrixNumerator_size_le P M
  have hmulDen := natBitEncoding_size_mul_le
    (commonDenominator (binaryMatrixCoordinateValues P M)) D
  have hmulNum1 := natBitEncoding_size_mul_le 2 P.dimension
  have hmulNum2 := natBitEncoding_size_mul_le
    (2 * P.dimension) P.dimension
  have hmulNum3 := natBitEncoding_size_mul_le
    (2 * P.dimension * P.dimension)
    (commonNumeratorBound (binaryMatrixCoordinateValues P M))
  have hmulNum4 := natBitEncoding_size_mul_le
    (2 * P.dimension * P.dimension *
      commonNumeratorBound (binaryMatrixCoordinateValues P M)) B
  simp only [natBitEncoding_size_eq_natSize] at hmulDen hmulNum1 hmulNum2 hmulNum3 hmulNum4
  have hdim : 9 * P.dimension + 1 ≤ K := by
    dsimp [K, binaryMatrixFactorCost]
    omega
  have hfixed : 8 + 2 * Nat.size P.dimension +
      Nat.size D + Nat.size B ≤ K := by
    dsimp [K, D, B, binaryMatrixFactorCost]
    omega
  have hscale := Nat.mul_le_mul_right S hdim
  have hcoef :
      4 * P.dimension * S +
        (4 * P.dimension + 1) * S ≤
        (9 * P.dimension + 1) * S := by
    nlinarith
  have hbudget : K * S + K = K * (S + 1) := by ring
  simp only [show Nat.size 2 = 2 by decide] at hmulNum1
  dsimp [binaryMatrixDenFactor, binaryMatrixNumFactor]
  dsimp [S, D, B, K] at *
  omega

/-- Both accumulated coordinate factors have binary size linear in the
initial matrix word and the consumed framed matrix list. -/
theorem binaryMatrixFold_boundSizes {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (initial : Matrix (Fin 2) (Fin 2) P.K)
    (entries : List (Matrix (Fin 2) (Fin 2) P.K)) :
    Nat.size
      (commonDenominator (binaryMatrixCoordinateValues P initial) *
        (entries.map (binaryMatrixDenFactor P)).prod) +
      Nat.size
      (commonNumeratorBound (binaryMatrixCoordinateValues P initial) *
        (entries.map (binaryMatrixNumFactor P)).prod) ≤
      6 + (8 * P.dimension + 1) *
        (binaryTransferMatrixBits P).size initial +
        2 * binaryMatrixFactorCost P *
          listEncodingTokenCount (binaryTransferMatrixBits P) entries := by
  let E := binaryTransferMatrixBits P
  let K := binaryMatrixFactorCost P
  let T := listEncodingTokenCount E entries
  let S := E.size initial
  have hden := binaryMatrixDenominator_size_le P initial
  have hnum := binaryMatrixNumerator_size_le P initial
  have hfactorD (M : Matrix (Fin 2) (Fin 2) P.K) :
      Nat.size (binaryMatrixDenFactor P M) ≤
        K * (E.size M + 1) := by
    have h := binaryMatrixFactors_size_le P M
    dsimp [E, K]
    omega
  have hfactorB (M : Matrix (Fin 2) (Fin 2) P.K) :
      Nat.size (binaryMatrixNumFactor P M) ≤
        K * (E.size M + 1) := by
    have h := binaryMatrixFactors_size_le P M
    dsimp [E, K]
    omega
  have hprodD := size_map_prod_le E
    (binaryMatrixDenFactor P) K hfactorD entries
  have hprodB := size_map_prod_le E
    (binaryMatrixNumFactor P) K hfactorB entries
  have hmulD := natBitEncoding_size_mul_le
    (commonDenominator (binaryMatrixCoordinateValues P initial))
    (entries.map (binaryMatrixDenFactor P)).prod
  have hmulB := natBitEncoding_size_mul_le
    (commonNumeratorBound (binaryMatrixCoordinateValues P initial))
    (entries.map (binaryMatrixNumFactor P)).prod
  simp only [natBitEncoding_size_eq_natSize] at hmulD hmulB
  have hcoeff :
      4 * P.dimension * S + (4 * P.dimension + 1) * S =
        (8 * P.dimension + 1) * S := by ring
  have htoken : K * T + K * T = 2 * K * T := by ring
  dsimp [E, K, T, S] at *
  omega

/-- Four fixed matrix entries have a fixed-size framing overhead. -/
theorem binaryTransferMatrixBits_size_le_of_entryBound {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (M : Matrix (Fin 2) (Fin 2) P.K) (bound : ℕ)
    (hentry : ∀ i j, P.bitEncoding.size (M i j) ≤ bound) :
    (binaryTransferMatrixBits P).size M ≤
      2 * (2 * (2 * (2 * (bound + 1) + 1) + 1) + 1) := by
  have hrow (i : Fin 2) :
      (homogeneousFinitePiEncoding P.bitEncoding 2).size (M i) ≤
        2 * (2 * (bound + 1) + 1) :=
    finitePiBitEncoding_size_le
      (fun _ : Fin 2 => P.bitEncoding) (M i) bound (hentry i)
  have houter := finitePiBitEncoding_size_le
    (fun _ : Fin 2 =>
      homogeneousFinitePiEncoding P.bitEncoding 2) M
    (2 * (2 * (bound + 1) + 1)) hrow
  change (binaryTransferMatrixBits P).size M ≤ _ at houter
  exact houter

end SymPlGH.GHStatement
