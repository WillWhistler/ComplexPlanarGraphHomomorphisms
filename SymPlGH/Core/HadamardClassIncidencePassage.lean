module

public import SymPlGH.Core.DoubleHadamardNeutralPassage
public import SymPlGH.Core.HadamardClassReaderVacuum
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality

/-!
# Literal exchange on the fine-class carrier

The code passage keeps every fine class. Summing its
carrier slices over one class resolves the code identity,
so the normalized class inclusion intertwines it with
literal exchange.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

section

variable {D X Y : Type*} [DecidableEq D] [DecidableEq X] [DecidableEq Y]

/-- The basis exchange of a code and a carrier. -/
def coordinateCodeExchange : Matrix (X × D) (D × X) ℂ :=
  (1 : Matrix (D × X) (D × X) ℂ).submatrix (Equiv.prodComm X D) id

/-- The block of the coordinate code exchange at `(e, i)` is the identity when `e = i` and zero
    otherwise. -/
theorem coordinateCodeExchange_block (e i : D) :
    passageBlock (coordinateCodeExchange (D := D) (X := X)) e i = if e = i then 1 else 0 := by
  ext x y
  by_cases same : e = i <;> simp [coordinateCodeExchange, passageBlock, Matrix.one_apply, same]

variable [Fintype D] [Fintype X] [Fintype Y]

/-- Literal exchange is natural for every linear carrier map. -/
theorem coordinateCodeExchange_carrierNatural (M : Matrix Y X ℂ) :
    (coordinateCodeExchange (D := D) (X := Y)) * ((1 : Matrix D D ℂ) ⊗ₖ M) =
      (M ⊗ₖ (1 : Matrix D D ℂ)) * (coordinateCodeExchange (D := D) (X := X)) := by
  rw [matrixCarrierNaturality_iff_block]
  intro e i
  simp only [coordinateCodeExchange_block]
  by_cases same : e = i <;> simp [same]

end

variable {D L : Type*} [Fintype D] [DecidableEq D] [DecidableEq L]

omit [DecidableEq D] in
/-- Within a fine class, a pinned carrier slice is the
rank-one projection on the normalized row-ratio column. -/
theorem hadamardClassCodePassage_carrierSlice
    (K : L → Matrix D D ℂ) (y x : D) (l : L) :
    carrierCodePassageBlock (hadamardClassCodePassage K) (y, l) (x, l) =
      hadamardClassReaderColumn (K l)ᵀ y x * (hadamardClassReaderColumn (K l)ᵀ y x)ᴴ := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply]
  simp only [carrierCodePassageBlock, Matrix.submatrix_apply, hadamardClassCodePassage,
    Matrix.of_apply, ite_true]
  change (Fintype.card D : ℂ)⁻¹ * (K l y a * star (K l x a)) *
      star (K l y b * star (K l x b)) =
    (hadamardClassScale D * (K l y a * star (K l x a))) *
      star (hadamardClassScale D * (K l y b * star (K l x b)))
  simp only [star_mul, star_star, hadamardClassScale_adjoint]
  rw [← hadamardClassScale_mul_self]
  ring

/-- Summing over a complete input fine class either vanishes
or resolves the identity of the code. -/
theorem hadamardClassCodePassage_sumCarrierSlice
    (K : L → Matrix D D ℂ) (hadamard : ∀ l, (K l).IsHadamard)
    (y : D) (l k : L) :
    (∑ x : D, carrierCodePassageBlock (hadamardClassCodePassage K) (y, l) (x, k)) =
      if l = k then 1 else 0 := by
  by_cases same : l = k
  · subst k
    simp only [ite_true, hadamardClassCodePassage_carrierSlice]
    exact (hadamardClassReaderColumn_projectionLaws (K l)ᵀ y (hadamard l).transpose).2.2
  · ext a b
    simp [same, Matrix.sum_apply, carrierCodePassageBlock, hadamardClassCodePassage]

variable [Fintype L]

/-- The normalized inclusion of the fine-class carrier
passes the opposite code by literal exchange. -/
theorem hadamardClassCodePassage_classIncidence
    (K : L → Matrix D D ℂ) (hadamard : ∀ l, (K l).IsHadamard) :
    let J : Matrix (D × L) L ℂ := hadamardClassIncidence
    let I := (1 : Matrix D D ℂ)
    hadamardClassCodePassage K * (I ⊗ₖ J) =
      (J ⊗ₖ I) * coordinateCodeExchange := by
  let J : Matrix (D × L) L ℂ := hadamardClassIncidence
  let c := hadamardClassCodePassage K
  let S : Matrix (L × D) (D × L) ℂ := coordinateCodeExchange
  change c * ((1 : Matrix D D ℂ) ⊗ₖ J) =
    (J ⊗ₖ (1 : Matrix D D ℂ)) * S
  refine (matrixCarrierNaturality_iff_block S c J).2 ?_
  intro e i
  have readS : passageBlock S e i = if e = i then 1 else 0 := coordinateCodeExchange_block e i
  rw [readS]
  ext ⟨y, l⟩ k
  have read (x : D) (b : L) :
      passageBlock c e i (y, l) (x, b) * J (x, b) k =
        if b = k then carrierCodePassageBlock c (y, l) (x, k) e i * hadamardClassScale D else 0 := by
    by_cases same : b = k <;> simp [J, hadamardClassIncidence, same, passageBlock,
      carrierCodePassageBlock]
  have classSum (x : D) : (∑ b : L, passageBlock c e i (y, l) (x, b) * J (x, b) k) =
      carrierCodePassageBlock c (y, l) (x, k) e i * hadamardClassScale D := by
    simp only [read, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [classSum, ← Finset.sum_mul, ← Matrix.sum_apply]
  have total : (∑ x : D, carrierCodePassageBlock c (y, l) (x, k)) = if l = k then 1 else 0 :=
    hadamardClassCodePassage_sumCarrierSlice K hadamard y l k
  rw [total]
  by_cases same : l = k <;> by_cases read : e = i <;>
    simp [same, read, J, hadamardClassIncidence, Matrix.one_apply]

/-- The actual compression to a fine carrier is exactly the
coordinate exchange. -/
theorem hadamardClassCodePassage_compressClassIncidence [Nonempty D]
    (K : L → Matrix D D ℂ) (hadamard : ∀ l, (K l).IsHadamard) :
    let J : Matrix (D × L) L ℂ := hadamardClassIncidence
    let I := (1 : Matrix D D ℂ)
    (Jᴴ ⊗ₖ I) * hadamardClassCodePassage K * (I ⊗ₖ J) =
      (coordinateCodeExchange (D := D) (X := L)) := by
  let J : Matrix (D × L) L ℂ := hadamardClassIncidence
  let I := (1 : Matrix D D ℂ)
  let S : Matrix (L × D) (D × L) ℂ := coordinateCodeExchange
  change (Jᴴ ⊗ₖ I) * hadamardClassCodePassage K * (I ⊗ₖ J) = S
  have natural : hadamardClassCodePassage K * (I ⊗ₖ J) = (J ⊗ₖ I) * S :=
    hadamardClassCodePassage_classIncidence K hadamard
  have iso : Jᴴ * J = 1 := hadamardClassIncidence_isometry
  calc
    _ = ((Jᴴ ⊗ₖ I) * (J ⊗ₖ I)) * S := by
      rw [Matrix.mul_assoc, natural, Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_kronecker_mul, iso, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.one_mul]

end SymPlGH.CopyPartition
