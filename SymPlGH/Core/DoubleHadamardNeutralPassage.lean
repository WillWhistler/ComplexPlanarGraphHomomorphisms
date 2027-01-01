module

public import SymPlGH.Core.DoubleHadamardChargedPassage
public import SymPlGH.Core.HadamardClassCodeReader
public import SymPlGH.Core.Matrix.MatrixCablePassage

/-!
# The neutral read of a transported class passage

The input code label indexes the first argument of the
charged block. With matrices indexed by output then input,
the transported passage uses the entrywise conjugate of the
row-class Hadamard chart. Its neutral read preserves it,
because the individual carrier slices are orthogonal
projections.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

section

variable {D X Y : Type*} [Fintype D] [Fintype X] [Fintype Y] [DecidableEq D]

/-- Change the carrier coordinates at the two ends of a code passage. -/
def transportCodePassage (U : Matrix Y X ℂ) (word : Matrix (X × D) (D × X) ℂ) :
    Matrix (Y × D) (D × Y) ℂ :=
  ((U ⊗ₖ (1 : Matrix D D ℂ)) * word) * ((1 : Matrix D D ℂ) ⊗ₖ Uᴴ)

omit [Fintype Y] in
/-- The transport changes each carrier block by the same conjugation. -/
theorem transportCodePassage_block (U : Matrix Y X ℂ)
    (word : Matrix (X × D) (D × X) ℂ) (j i : D) :
    passageBlock (transportCodePassage U word) j i = U * passageBlock word j i * Uᴴ := by
  let I := (1 : Matrix D D ℂ)
  let V := (U ⊗ₖ I) * word
  have left (y : Y) (x : X) : V (y, j) (i, x) = (U * passageBlock word j i) y x := by
    simp [V, I, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul,
      passageBlock]
  ext y x
  change (V * (I ⊗ₖ Uᴴ)) (y, j) (i, x) = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  simp only [Matrix.kronecker_apply, I, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, left]

end

variable {D X : Type*} [Fintype D]

/-- Keep the code indices and pin the two carrier indices. -/
def carrierCodePassageBlock (word : Matrix (X × D) (D × X) ℂ) (y x : X) :
    Matrix D D ℂ :=
  word.submatrix (fun j => (y, j)) (fun i => (i, x))

/-- At charge zero, a slice acts by its adjoint times itself. -/
def neutralCodePassage (word : Matrix (X × D) (D × X) ℂ) :
    Matrix (X × D) (D × X) ℂ :=
  Matrix.of fun a b =>
    let M := carrierCodePassageBlock word a.1 b.2
    (Mᴴ * M) a.2 b.1

variable {L : Type*} [Fintype L] [DecidableEq D] [DecidableEq L]

omit [Fintype L] in
/-- The neutral reading does not change a class passage. -/
theorem neutralCodePassage_hadamardClassCodePassage
    (K : L → Matrix D D ℂ) (hadamard : ∀ l, (K l).IsHadamard) :
    neutralCodePassage (hadamardClassCodePassage K) = hadamardClassCodePassage K := by
  let word := hadamardClassCodePassage K
  ext ⟨⟨y, l⟩, j⟩ ⟨i, x, k⟩
  let B := carrierCodePassageBlock word (y, l) (x, k)
  change (Bᴴ * B) j i = B j i
  by_cases same : l = k
  · subst k
    let w := hadamardClassReaderColumn (K l)ᵀ y x
    have read : B = w * wᴴ := by
      ext a b
      rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply]
      change word ((y, l), a) (b, x, l) = w a () * star (w b ())
      simp only [word, hadamardClassCodePassage, Matrix.of_apply, ite_true]
      change (Fintype.card D : ℂ)⁻¹ * (K l y a * star (K l x a)) *
          star (K l y b * star (K l x b)) =
        (hadamardClassScale D * (K l y a * star (K l x a))) *
          star (hadamardClassScale D * (K l y b * star (K l x b)))
      simp only [star_mul, star_star, hadamardClassScale_adjoint]
      rw [← hadamardClassScale_mul_self]
      ring
    have laws := hadamardClassReaderColumn_projectionLaws (K l)ᵀ y (hadamard l).transpose
    have adj : (w * wᴴ)ᴴ = w * wᴴ := (laws.1 x).1
    have idem : (w * wᴴ) * (w * wᴴ) = w * wᴴ := by simpa [w] using laws.2.1 x x
    rw [read, adj, idem]
  · have read : B = 0 := by
      ext a b
      simp [B, carrierCodePassageBlock, word, hadamardClassCodePassage, same]
    simp [read]

/-- Entrywise conjugation preserves the two Hadamard Gram laws. -/
theorem hadamard_conjEntries {K : Matrix D D ℂ} (hadamard : K.IsHadamard) :
    (K.map star).IsHadamard :=
  hadamard.conjTranspose.transpose

/-- The literal charged word transported across the normalized
source has the conjugate class chart, in the forward orientation. -/
theorem transportCodePassage_doubleHadamard_read
    (K : L → Matrix D D ℂ) (A : D → Matrix L L ℂ)
    (hadamardK : ∀ l, (K l).IsHadamard) (hadamardA : ∀ j, (A j).IsHadamard)
    (word : Matrix ((D × L) × D) (D × (D × L)) ℂ)
    (read : ∀ i j, passageBlock word j i = doubleHadamardChargedBlock K A i j) :
    transportCodePassage (doubleHadamardSource K A) word =
      hadamardClassCodePassage (fun l => (K l).map star) := by
  ext ⟨⟨y, l⟩, j⟩ ⟨i, x, k⟩
  change passageBlock (transportCodePassage (doubleHadamardSource K A) word) j i (y, l) (x, k) = _
  rw [transportCodePassage_block, read, doubleHadamardSource_transportChargedBlock K A hadamardK hadamardA]
  by_cases same : l = k
  · subst k
    rw [Matrix.blockDiagonal_apply_eq, Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply]
    simp only [hadamardClassCodePassage, Matrix.of_apply, ite_true, Matrix.map_apply, star_star,
      Matrix.smul_apply, smul_eq_mul, hadamardCodeRatio,
      star_mul, hadamardClassScale_adjoint]
    rw [← hadamardClassScale_mul_self]
    ring
  · rw [Matrix.blockDiagonal_apply_ne _ y x same]
    simp [hadamardClassCodePassage, same]

end SymPlGH.CopyPartition
