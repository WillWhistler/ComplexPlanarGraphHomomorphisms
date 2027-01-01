module

public import SymPlGH.Core.BoundedMatrixWordFeatureSamples
public import SymPlGH.Statement.CoordinateBoundArithmetic
public import SymPlGH.Statement.CoordinateVariableProductSize

/-!
# Coordinate height of positive matrix words

Fix a number-field presentation, a finite matrix index type, and a
finite generator family. Every entry of a matrix word has one common
rational-coordinate denominator. The numerator grows at most by a
fixed factor for each letter, including the finite matrix sum.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH
open scoped Classical

/-- The finite family of entries of fixed matrix generators. -/
noncomputable def Presentation.matrixWordWeights {d : ℕ}
    (P : Presentation d) {X A : Type}
    [Fintype X] [Fintype A]
    (generators : A → Matrix X X P.K) : Finset P.K := by
  classical
  exact Finset.univ.image (fun entry : A × X × X =>
    generators entry.1 entry.2.1 entry.2.2)

/-- The generator entries lie among the matrix word weights. -/
theorem Presentation.matrixWordEntry_mem_weights {d : ℕ}
    (P : Presentation d) {X A : Type}
    [Fintype X] [Fintype A]
    (generators : A → Matrix X X P.K)
    (a : A) (i j : X) :
    generators a i j ∈ P.matrixWordWeights generators := by
  classical
  unfold Presentation.matrixWordWeights
  exact Finset.mem_image.mpr
    ⟨(a, i, j), Finset.mem_univ _, rfl⟩

/-- A fixed factor accounting for the matrix summation, the field
coordinate dimension, and multiplication by a generator entry. -/
noncomputable def Presentation.matrixWordNumeratorFactor {d : ℕ}
    (P : Presentation d) {X A : Type}
    [Fintype X] [Fintype A]
    (generators : A → Matrix X X P.K) : ℕ :=
  Fintype.card X * P.dimension *
    commonNumeratorBound
      (P.heightValues (P.matrixWordWeights generators))

/-- Each entry of a positive matrix word has a shared coordinate
denominator and a common numerator bound. Both are powers of constants
fixed by the presentation and finite generator palette. -/
theorem Presentation.coordinateBound_positiveMatrixWord {d : ℕ}
    (P : Presentation d) {X A : Type}
    [Fintype X] [DecidableEq X] [Fintype A]
    (generators : A → Matrix X X P.K) (word : List A) :
    ∀ i j : X,
      P.CoordinateBound
        ((commonDenominator
          (P.heightValues (P.matrixWordWeights generators))) ^
          (word.length + 1))
        (commonNumeratorBound
          (P.heightValues (P.matrixWordWeights generators)) *
          (P.matrixWordNumeratorFactor generators) ^ word.length)
        ((positiveMatrixWord generators word) i j) := by
  classical
  let weights := P.matrixWordWeights generators
  let E := commonDenominator (P.heightValues weights)
  let B := commonNumeratorBound (P.heightValues weights)
  let C := P.matrixWordNumeratorFactor generators
  induction word with
  | nil =>
      intro i j
      by_cases h : i = j
      · subst j
        simpa [positiveMatrixWord, weights, E, B, C] using
          P.coordinateBound_one weights
      · have hzero := P.coordinateBound_zero E B
          (commonDenominator_pos (P.heightValues weights))
        simpa [positiveMatrixWord, Matrix.one_apply, h,
          weights, E, B, C] using hzero
  | cons a rest ih =>
      intro i j
      let D := E ^ (rest.length + 1)
      let N := B * C ^ rest.length
      have hterm (k : X) :
          P.CoordinateBound (D * E)
            (P.dimension * N * B)
            (generators a i k *
              (positiveMatrixWord generators rest) k j) :=
        (ih k j).mul_left P weights
          (P.matrixWordEntry_mem_weights generators a i k)
      have hsum := Presentation.CoordinateBound.finset_sum P
        (Finset.univ : Finset X)
        (fun k => generators a i k *
          (positiveMatrixWord generators rest) k j)
        (D * E) (P.dimension * N * B)
        (Nat.mul_pos (pow_pos
          (commonDenominator_pos (P.heightValues weights)) _)
          (commonDenominator_pos (P.heightValues weights)))
        (by intro k _; exact hterm k)
      change P.CoordinateBound (E ^ (rest.length + 1 + 1))
        (B * C ^ (rest.length + 1))
        ((generators a * positiveMatrixWord generators rest) i j)
      rw [Matrix.mul_apply]
      convert hsum using 1 <;>
        simp [D, N, C,
          Presentation.matrixWordNumeratorFactor,
          E, B, weights, pow_succ, mul_assoc, mul_left_comm,
          mul_comm]

/-- A presentation- and palette-specific bound on the binary length of
each matrix-word entry. It is linear in the word length; all constants
come from the fixed finite generator table and fixed field basis. -/
theorem Presentation.positiveMatrixWord_entry_size_le {d : ℕ}
    (P : Presentation d) {X A : Type}
    [Fintype X] [DecidableEq X] [Fintype A]
    (generators : A → Matrix X X P.K)
    (word : List A) (i j : X) :
    P.bitEncoding.size ((positiveMatrixWord generators word) i j) ≤
      2 * (P.dimension *
        (3 * ((word.length + 1) *
          (Nat.size (commonDenominator
            (P.heightValues (P.matrixWordWeights generators))) +
           Nat.size (commonNumeratorBound
            (P.heightValues (P.matrixWordWeights generators))) +
           Nat.size (P.matrixWordNumeratorFactor generators) + 3)) +
          4) + 1) := by
  let E := commonDenominator
    (P.heightValues (P.matrixWordWeights generators))
  let B := commonNumeratorBound
    (P.heightValues (P.matrixWordWeights generators))
  let C := P.matrixWordNumeratorFactor generators
  let L := word.length
  let H := Nat.size E + Nat.size B + Nat.size C + 3
  have hbound : P.CoordinateBound (E ^ (L + 1))
      (B * C ^ L) ((positiveMatrixWord generators word) i j) :=
    P.coordinateBound_positiveMatrixWord generators word i j
  have hsize := P.fieldSize_le_of_coordinateBound hbound
  have hpowE := natSize_pow_le E (L + 1)
  have hpowC := natSize_pow_le C L
  have hmul := natBitEncoding_size_mul_le B (C ^ L)
  simp only [natBitEncoding_size_eq_natSize] at hmul
  have hsum :
      Nat.size (B * C ^ L) + Nat.size (E ^ (L + 1)) + 1 ≤
        (L + 1) * H := by
    dsimp [H]
    nlinarith
  have hinner := Nat.mul_le_mul_left 3 hsum
  have houter := Nat.mul_le_mul_left P.dimension
    (Nat.add_le_add_right hinner 4)
  have hfinal := Nat.mul_le_mul_left 2
    (Nat.add_le_add_right houter 1)
  dsimp [E, B, C, L, H] at hsize hfinal ⊢
  exact hsize.trans hfinal

/-- A single bit-cost coefficient for the fixed presentation and
finite generator family. It does not depend on the word. -/
noncomputable def Presentation.matrixWordEntryBitCost {d : ℕ}
    (P : Presentation d) {X A : Type}
    [Fintype X] [Fintype A]
    (generators : A → Matrix X X P.K) : ℕ :=
  2 * (P.dimension *
    (3 * (Nat.size (commonDenominator
      (P.heightValues (P.matrixWordWeights generators))) +
      Nat.size (commonNumeratorBound
        (P.heightValues (P.matrixWordWeights generators))) +
      Nat.size (P.matrixWordNumeratorFactor generators) + 3) + 4) + 1)

/-- Encoded entries of all positive words over one fixed finite matrix
palette have bit length linear in the word length. -/
theorem Presentation.positiveMatrixWord_entry_size_le_linear {d : ℕ}
    (P : Presentation d) {X A : Type}
    [Fintype X] [DecidableEq X] [Fintype A]
    (generators : A → Matrix X X P.K)
    (word : List A) (i j : X) :
    P.bitEncoding.size ((positiveMatrixWord generators word) i j) ≤
      P.matrixWordEntryBitCost generators * (word.length + 1) := by
  let H :=
    Nat.size (commonDenominator
      (P.heightValues (P.matrixWordWeights generators))) +
    Nat.size (commonNumeratorBound
      (P.heightValues (P.matrixWordWeights generators))) +
    Nat.size (P.matrixWordNumeratorFactor generators) + 3
  let L := word.length + 1
  have hentry := P.positiveMatrixWord_entry_size_le
    generators word i j
  have hinner : 3 * (L * H) + 4 ≤ (3 * H + 4) * L := by
    dsimp [L]
    nlinarith
  have houter := Nat.mul_le_mul_left P.dimension hinner
  have hone : 1 ≤ L := by dsimp [L]; omega
  have hsum := Nat.add_le_add houter hone
  have hmul := Nat.mul_le_mul_left 2 hsum
  change P.bitEncoding.size
    ((positiveMatrixWord generators word) i j) ≤
      2 * (P.dimension * (3 * H + 4) + 1) * L
  calc
    _ ≤ 2 * (P.dimension * (3 * (L * H) + 4) + 1) :=
      hentry
    _ ≤ 2 * (P.dimension * ((3 * H + 4) * L) + L) :=
      hmul
    _ = 2 * (P.dimension * (3 * H + 4) + 1) * L := by ring

end SymPlGH.Statement
