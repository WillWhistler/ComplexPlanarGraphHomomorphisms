module

public import SymPlGH.Core.ComplexGramEquality
public import PlanarHom.Structures
public import PlanarHom.ActualTwinRowFacts
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra

/-!
# Level projectors of a neutral unary on a flat rectangular support

The positive-weight classes of the normalized squared Gram, for
unit weights and for the given unary, control the actual row
classes. Equality of the two class sums makes a neutral unary
constant across the original Gram's nonzero entries. Its level
projectors then preserve the column space of the rectangular
interaction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Structures

open scoped Matrix ComplexOrder

private theorem allowedWeightedBlock_weights_eq_of_constant_diagonal
    {X : Type*} (H : Matrix X X ℝ) (w : X → ℝ)
    (diagonal : ℝ) (positive : 0 < diagonal) (diag : ∀ i, H i i = diagonal)
    (injective : Function.Injective H) (allowed : AllowedWeightedBlock H w) (x y : X) :
    w x = w y := by
  cases allowed with
  | zero e h =>
    exact (positive.ne' ((diag x).symm.trans (h x x))).elim
  | positive k d hk a mass ρ ha hmass hρ e hM hw =>
    have square (i : X) : a (e i).1 * a (e i).1 = diagonal := by
      simpa only [diag, Boolean.tensor_diag, mul_one] using (hM i i).symm
    have amplitudes (i j : X) : a (e i).1 = a (e j).1 :=
      (mul_self_inj_of_nonneg (ha (e i).1).le (ha (e j).1).le).mp
        ((square i).trans (square j).symm)
    let v := e.symm ((e x).1, (e y).2)
    have hchart : e v = ((e x).1, (e y).2) := e.apply_symm_apply _
    have sameRow : H y = H v := by
      funext j
      rw [hM y j, hM v j, amplitudes y v, hchart]
    have same := injective sameRow
    rw [same, hw x, hw v, hchart]
  | bipartite k l d hk hl a massX b massY ρ ha hb hmassX hmassY hρ e hM hw =>
    let i : Fin k := ⟨0, hk⟩
    let v := e.symm (.inl i, fun _ => false)
    have zero : H v v = 0 := by
      simp [hM, v, bipartiteAmplitude]
    exact (positive.ne' ((diag v).symm.trans zero)).elim

private theorem weightedClass_weights_eq_of_nonzero
    {X : Type*} (H : Matrix X X ℝ) (w : X → ℝ)
    (diagonal : ℝ) (positive : 0 < diagonal) (diag : ∀ i, H i i = diagonal)
    (injective : Function.Injective H) (allowed : WeightedClass H w) {x y : X} (nonzero : H x y ≠ 0) :
    w x = w y := by
  obtain ⟨_, block, _, offBlock, blocks⟩ := allowed
  have sameBlock : block x = block y := by
    by_contra different
    exact nonzero (offBlock x y different)
  let C := {i // block i = block x}
  let H₀ : Matrix C C ℝ := fun i j => H i.val j.val
  have restrictedInjective : Function.Injective H₀ := by
    intro i j rows
    apply Subtype.ext
    apply injective
    funext z
    by_cases inside : block z = block x
    · exact congrFun rows ⟨z, inside⟩
    · rw [offBlock i.val z (fun eq => inside (eq.symm.trans i.property)),
        offBlock j.val z (fun eq => inside (eq.symm.trans j.property))]
  exact allowedWeightedBlock_weights_eq_of_constant_diagonal H₀ (fun i => w i.val)
    diagonal positive (fun i => diag i.val) restrictedInjective (blocks (block x))
    ⟨x, rfl⟩ ⟨y, sameBlock.symm⟩

private theorem quotientWeight_eq_mass_mul_of_neutral
    {X : Type*} [Fintype X] (H : Matrix X X ℝ) (w : X → ℝ)
    (neutral : ∀ i j, (∀ k, H i k = H j k) → w i = w j) (x : X) :
    Twins.quotientWeight H w (Quotient.mk _ x) =
      Twins.quotientWeight H (fun _ => 1) (Quotient.mk _ x) * w x := by
  classical
  let C := {i : X // Quotient.mk (Twins.rowSetoid H) i = Quotient.mk _ x}
  change (∑ i : C, w i.val) = (∑ _ : C, (1 : ℝ)) * w x
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [one_mul]
  exact neutral i.val x (Quotient.exact i.property)

/-- The two weighted classifications on the actual-row quotient
recover the microscopic weights on each nonzero block, provided the
weights are constant within identical-row classes. -/
theorem neutralWeight_eq_of_nonzero_of_positiveVertexWeightClasses
    {X : Type*} [Fintype X] (H : Matrix X X ℝ) (symmetric : ∀ i j, H i j = H j i)
    (diagonal : ℝ) (positive : 0 < diagonal) (diag : ∀ i, H i i = diagonal)
    (w : X → ℝ) (neutral : ∀ i j, (∀ k, H i k = H j k) → w i = w j)
    (unitClass : PositiveVertexWeightClass H (fun _ => 1) symmetric)
    (weightClass : PositiveVertexWeightClass H w symmetric)
    {i j : X} (nonzero : H i j ≠ 0) : w i = w j := by
  let Q := Twins.quotientMatrix H symmetric
  let a := Quotient.mk (Twins.rowSetoid H) i
  let b := Quotient.mk (Twins.rowSetoid H) j
  have quotDiagonal (x : Quotient (Twins.rowSetoid H)) : Q x x = diagonal := by
    induction x using Quotient.inductionOn with
    | h x => exact diag x
  have injective := Twins.quotientMatrix_rows_injective H symmetric
  have baseMass := weightedClass_weights_eq_of_nonzero Q (Twins.quotientWeight H (fun _ => 1))
    diagonal positive quotDiagonal injective unitClass (x := a) (y := b) nonzero
  have weightMass := weightedClass_weights_eq_of_nonzero Q (Twins.quotientWeight H w)
    diagonal positive quotDiagonal injective weightClass (x := a) (y := b) nonzero
  rw [quotientWeight_eq_mass_mul_of_neutral H w neutral i,
    quotientWeight_eq_mass_mul_of_neutral H w neutral j, ← baseMass] at weightMass
  have massPositive : 0 < Twins.quotientWeight H (fun _ => 1) a :=
    Twins.quotientWeight_pos H (fun _ => 1) (fun _ => zero_lt_one) a
  exact mul_left_cancel₀ massPositive.ne' weightMass

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- For a complex rectangular matrix the Gram and the original
matrix have the same column space. -/
theorem complexRowGram_range_eq (A : Matrix X Y ℂ) :
    LinearMap.range (A * Aᴴ).mulVecLin = LinearMap.range A.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]
    exact Matrix.rank_self_mul_conjTranspose A

/-- A mask selecting the coordinates of one real weight level. -/
def levelProjector [DecidableEq X] (w : X → ℝ) (level : ℝ) : Matrix X X ℂ := by
  classical
  exact Matrix.diagonal (fun i => if w i = level then 1 else 0)

/-- If a unary is constant across every nonzero Gram entry, its
level projection preserves the original column space. -/
theorem levelProjector_mulVec_mem_range_of_gram_support [DecidableEq X]
    (A : Matrix X Y ℂ) (w : X → ℝ)
    (support : ∀ i j, (A * Aᴴ) i j ≠ 0 → w i = w j)
    (level : ℝ) {x : X → ℂ} (hx : x ∈ LinearMap.range A.mulVecLin) :
    levelProjector w level *ᵥ x ∈ LinearMap.range A.mulVecLin := by
  classical
  let E := A * Aᴴ
  let P := levelProjector w level
  have commutes : E * P = P * E := by
    ext i j
    simp only [P, levelProjector, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases nonzero : E i j = 0
    · simp [nonzero]
    · rw [support i j nonzero, mul_comm]
  have rangeGram : LinearMap.range E.mulVecLin = LinearMap.range A.mulVecLin :=
    complexRowGram_range_eq A
  rw [← rangeGram] at hx ⊢
  obtain ⟨y, rfl⟩ := hx
  refine ⟨P *ᵥ y, ?_⟩
  change E *ᵥ (P *ᵥ y) = P *ᵥ (E *ᵥ y)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, commutes]

/-- Entrywise squared absolute value of the row Gram, scaled to
unit row diagonal for a flat interaction with a nonempty right shore. -/
def normalizedSquaredRowGram (A : Matrix X Y ℂ) : Matrix X X ℝ :=
  fun i j => ‖(A * Aᴴ) i j‖ ^ 2 / (Fintype.card Y : ℝ) ^ 2

omit [Fintype X] in
/-- Every entry of the normalized squared row Gram matrix is nonnegative. -/
theorem normalizedSquaredRowGram_nonnegative (A : Matrix X Y ℂ) (i j : X) :
    0 ≤ normalizedSquaredRowGram A i j :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

omit [Fintype X] in
/-- The normalized squared row Gram matrix is symmetric. -/
theorem normalizedSquaredRowGram_symmetric (A : Matrix X Y ℂ) (i j : X) :
    normalizedSquaredRowGram A i j = normalizedSquaredRowGram A j i := by
  have h : star ((A * Aᴴ) j i) = (A * Aᴴ) i j := by
    simpa only [Matrix.conjTranspose_apply] using
      congrArg (fun M : Matrix X X ℂ => M i j)
        (Matrix.isHermitian_mul_conjTranspose_self A)
  simp only [normalizedSquaredRowGram, ← h, norm_star]

omit [Fintype X] in
private theorem flatGram_norm_diagonal (A : Matrix X Y ℂ)
    (flat : ∀ i j, ‖A i j‖ = 1) (i : X) :
    ‖(A * Aᴴ) i i‖ = Fintype.card Y := by
  have diagonal : (A * Aᴴ) i i = (Fintype.card Y : ℂ) := by
    calc
      _ = ∑ j : Y, A i j * star (A i j) := rfl
      _ = ∑ _ : Y, (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro j _
        have term : A i j * star (A i j) = ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
          simpa only [Complex.ofReal_pow, Complex.star_def] using Complex.mul_conj' (A i j)
        rw [term, flat, one_pow, Complex.ofReal_one]
      _ = _ := by simp
  rw [diagonal, Complex.norm_natCast]

omit [Fintype X] in
/-- For a matrix with entries of modulus one, the normalized squared row Gram matrix has unit
    diagonal. -/
theorem normalizedSquaredRowGram_diagonal [Nonempty Y] (A : Matrix X Y ℂ)
    (flat : ∀ i j, ‖A i j‖ = 1) (i : X) :
    normalizedSquaredRowGram A i i = 1 := by
  rw [normalizedSquaredRowGram, flatGram_norm_diagonal A flat,
    div_self (pow_ne_zero _ (by exact_mod_cast (Fintype.card_pos (α := Y)).ne'))]

omit [Fintype X] in
/-- The normalized squared row Gram vanishes exactly when the row Gram vanishes. -/
theorem normalizedSquaredRowGram_eq_zero_iff [Nonempty Y] (A : Matrix X Y ℂ) (i j : X) :
    normalizedSquaredRowGram A i j = 0 ↔ (A * Aᴴ) i j = 0 := by
  have cardinal : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := Y)).ne'
  simp only [normalizedSquaredRowGram, div_eq_zero_iff, pow_ne_zero _ cardinal,
    or_false, pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0), norm_eq_zero]

omit [Fintype X] in
/-- Identical squared-Gram rows of a flat interaction imply
proportional rows in the original rectangular matrix. -/
theorem flatRows_proportional_of_normalizedSquaredRowGram_rows_eq
    [Nonempty Y] (A : Matrix X Y ℂ) (flat : ∀ i j, ‖A i j‖ = 1) {i j : X}
    (rows : ∀ k, normalizedSquaredRowGram A i k = normalizedSquaredRowGram A j k) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ k, A i k = c * A j k := by
  have cardinal : (0 : ℝ) < Fintype.card Y := by exact_mod_cast (Fintype.card_pos (α := Y))
  have unitGram := (rows j).trans (normalizedSquaredRowGram_diagonal A flat j)
  change ‖(A * Aᴴ) i j‖ ^ 2 / (Fintype.card Y : ℝ) ^ 2 = 1 at unitGram
  have squared := (div_eq_iff (pow_ne_zero _ cardinal.ne')).mp unitGram
  have maximal : ‖(A * Aᴴ) i j‖ = Fintype.card Y := by
    exact (mul_self_inj_of_nonneg (norm_nonneg _) cardinal.le).mp
      (by simpa only [pow_two, one_mul] using squared)
  apply SymPlGH.complexCoordinateRows_proportional_of_maximalGram (A j) (A i)
    (Fintype.card Y : ℝ) cardinal
  · simp [flat]
  · simp [flat]
  · change ‖(∑ k, star (A j k) * A i k)‖ = _
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using maximal

/-- The normalized Gram classes of a flat rectangular interaction
supply its invariant level projectors. The left index type is the
actual positive support of the unary when the theorem is applied
to its support-restricted interaction. -/
theorem flatGram_levelProjector_mulVec_mem_range
    [DecidableEq X] [Nonempty Y] (A : Matrix X Y ℂ) (flat : ∀ i j, ‖A i j‖ = 1)
    (w : X → ℝ)
    (neutral : ∀ i j, (∃ c : ℂ, c ≠ 0 ∧ ∀ k, A i k = c * A j k) → w i = w j)
    (unitClass : PositiveVertexWeightClass (normalizedSquaredRowGram A) (fun _ => 1)
      (normalizedSquaredRowGram_symmetric A))
    (weightClass : PositiveVertexWeightClass (normalizedSquaredRowGram A) w
      (normalizedSquaredRowGram_symmetric A))
    (level : ℝ) {x : X → ℂ} (hx : x ∈ LinearMap.range A.mulVecLin) :
    levelProjector w level *ᵥ x ∈ LinearMap.range A.mulVecLin := by
  apply levelProjector_mulVec_mem_range_of_gram_support A w _ level hx
  intro i j nonzero
  exact neutralWeight_eq_of_nonzero_of_positiveVertexWeightClasses
    (normalizedSquaredRowGram A) (normalizedSquaredRowGram_symmetric A) 1 zero_lt_one
    (normalizedSquaredRowGram_diagonal A flat) w
    (fun i j rows => neutral i j (flatRows_proportional_of_normalizedSquaredRowGram_rows_eq
      A flat rows)) unitClass weightClass ((normalizedSquaredRowGram_eq_zero_iff A i j).not.mpr nonzero)

end SymPlGH.TwoSorted
