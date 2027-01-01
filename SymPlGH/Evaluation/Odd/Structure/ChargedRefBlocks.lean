module

public import SymPlGH.Problem.Masked.MaskedChargedPassageLaws
public import SymPlGH.Evaluation.Odd.Structure.OuterCellTrace

/-!
# The blocks of the charged passage at the reference class are class projections

The blocks of the charged passage out of the copied point are diagonal, and each block is
`Q_IJ = F^*(⊕_λ |w^λ_IJ⟩⟨w^λ_IJ|) F`.

* `SymPlGH.CopyPartition.doubleHadamardChargedBlock_apply`: the entries of the factored charged block
  `Fᴴ W F`, with `F` the block-diagonal column chart and `W` the overlap projections;
* `doubleHadamardChargedBlock_eq_of_ref`: when the second code label is a column of ones of every row factor (the
  reference column), the block is the diagonal projection onto the colours of the first label;
* `doubleHadamardChargedBlock_diag_congr`: the diagonal of every block depends only on the class of the colour;
* `MaskedHadamardClassNumbering.passageBlock_chargedPassage_ref_into`: the block of the charged passage from any
  class into the reference class is the projection onto the colours of that class;
* `MaskedHadamardClassNumbering.exists_perm_passageBlock_ref_out`: if the blocks out of the reference class are
  diagonal (`ComplexEntrance.pointBlock_offDiag`), they are the projections onto the colours of the
  classes, through a permutation `σ` of the classes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {D L : Type*} [Fintype D] [Fintype L] [DecidableEq D] [DecidableEq L]

/-- **The entries of the factored charged block**:
`Q(x, y) = Σ_l conj (s A_(x₁)(l, x₂)) o_l(x₁) conj o_l(y₁) (s A_(y₁)(l, y₂))`. -/
theorem doubleHadamardChargedBlock_apply (K : L → Matrix D D ℂ) (A : D → Matrix L L ℂ) (i j : D)
    (x y : D × L) :
    doubleHadamardChargedBlock K A i j x y =
      ∑ l, star (hadamardClassScale L * A x.1 l x.2) *
        (hadamardCodeOverlap (K l) i j x.1 () * star (hadamardCodeOverlap (K l) i j y.1 ())) *
          (hadamardClassScale L * A y.1 l y.2) := by
  simp only [doubleHadamardChargedBlock, doubleHadamardColumnChart, Matrix.mul_apply, Fintype.sum_prod_type,
    conjTranspose_apply, of_apply, blockDiagonal_apply, apply_ite star, star_zero, ite_mul, zero_mul, mul_ite,
    mul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]

/-- The overlap of a label with a reference column of ones is the indicator of the label. -/
theorem hadamardCodeOverlap_of_ref {K : Matrix D D ℂ} (hK : K.IsHadamard) {i j : D} (hj : ∀ x, K x j = 1)
    (d : D) : hadamardCodeOverlap K i j d () = if d = i then 1 else 0 := by
  have card : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  have e := congrFun (congrFun hK.conjTranspose_mul d) i
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at e
  simp only [hadamardCodeOverlap, hadamardCodeRatio, Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply,
    of_apply, hj, star_one, mul_one, smul_eq_mul, e]
  split_ifs <;> simp [card]

/-- Unimodular entries of a Hadamard matrix. -/
theorem star_mul_self_of_isHadamard {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHadamard) (a b : n) : star (A a b) * A a b = 1 :=
  Unitary.star_mul_self_of_mem (hA.apply_mem a b)

/-- **The block into a reference column is a class projection**: if every row factor has the column of ones at
`j`, the charged block `Q_(i, j)` is the diagonal projection onto the colours of the class `i`. -/
theorem doubleHadamardChargedBlock_eq_of_ref (K : L → Matrix D D ℂ) (A : D → Matrix L L ℂ)
    (hK : ∀ l, (K l).IsHadamard) (hA : ∀ d, (A d).IsHadamard) {i j : D} (hj : ∀ l x, K l x j = 1) :
    doubleHadamardChargedBlock K A i j = Matrix.diagonal fun x => if x.1 = i then 1 else 0 := by
  ext x y
  rw [doubleHadamardChargedBlock_apply]
  simp only [hadamardCodeOverlap_of_ref (hK _) (hj _)]
  have hs : star (hadamardClassScale L) * hadamardClassScale L = (Fintype.card L : ℂ)⁻¹ := by
    rw [hadamardClassScale_adjoint, hadamardClassScale_mul_self]
  by_cases hx : x.1 = i
  · by_cases hy : y.1 = i
    · have hxy : x.1 = y.1 := hx.trans hy.symm
      have e := congrFun (congrFun (hA x.1).conjTranspose_mul x.2) y.2
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at e
      have card : (Fintype.card L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨x.2⟩).ne'
      have term : ∀ l, star (hadamardClassScale L * A x.1 l x.2) *
          ((if x.1 = i then (1 : ℂ) else 0) * star (if y.1 = i then (1 : ℂ) else 0)) *
            (hadamardClassScale L * A y.1 l y.2) =
          (Fintype.card L : ℂ)⁻¹ * (star (A x.1 l x.2) * A x.1 l y.2) := by
        intro l
        rw [ite_eq_left hx, ite_eq_left hy, ← hxy, star_mul, ← hs]
        simp only [star_one, mul_one]
        ring
      simp only [term, ← Finset.mul_sum, e, Matrix.diagonal_apply]
      by_cases h2 : x.2 = y.2
      · have hxy' : x = y := Prod.ext hxy h2
        simp [hxy', hy, card]
      · have hxy' : x ≠ y := fun h => h2 (congrArg Prod.snd h)
        simp [h2, hxy']
    · have hxy' : x ≠ y := fun h => hy (h ▸ hx)
      simp [hy, hxy']
  · simp [hx, Matrix.diagonal_apply]

/-- **The diagonal of a charged block depends only on the class of the colour**:
`Q(x, x) = |L|⁻¹ Σ_l |o_l(x₁)|²`. -/
theorem doubleHadamardChargedBlock_diag (K : L → Matrix D D ℂ) (A : D → Matrix L L ℂ)
    (hA : ∀ d, (A d).IsHadamard) (i j : D) (x : D × L) :
    doubleHadamardChargedBlock K A i j x x =
      (Fintype.card L : ℂ)⁻¹ * ∑ l, hadamardCodeOverlap (K l) i j x.1 () *
        star (hadamardCodeOverlap (K l) i j x.1 ()) := by
  rw [doubleHadamardChargedBlock_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hs : star (hadamardClassScale L) * hadamardClassScale L = (Fintype.card L : ℂ)⁻¹ := by
    rw [hadamardClassScale_adjoint, hadamardClassScale_mul_self]
  have hu := star_mul_self_of_isHadamard (hA x.1) l x.2
  rw [star_mul]
  calc star (A x.1 l x.2) * star (hadamardClassScale L) *
        (hadamardCodeOverlap (K l) i j x.1 () * star (hadamardCodeOverlap (K l) i j x.1 ())) *
          (hadamardClassScale L * A x.1 l x.2)
      = (star (hadamardClassScale L) * hadamardClassScale L) * (star (A x.1 l x.2) * A x.1 l x.2) *
          (hadamardCodeOverlap (K l) i j x.1 () * star (hadamardCodeOverlap (K l) i j x.1 ())) := by ring
    _ = _ := by rw [hs, hu, mul_one]

theorem doubleHadamardChargedBlock_diag_congr (K : L → Matrix D D ℂ) (A : D → Matrix L L ℂ)
    (hA : ∀ d, (A d).IsHadamard) (i j : D) {x y : D × L} (h : x.1 = y.1) :
    doubleHadamardChargedBlock K A i j x x = doubleHadamardChargedBlock K A i j y y := by
  rw [doubleHadamardChargedBlock_diag K A hA, doubleHadamardChargedBlock_diag K A hA, h]

end SymPlGH.CopyPartition

namespace SymPlGH.TwoSorted.MaskedHadamardClassNumbering

open Matrix SymPlGH.CopyPartition
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  (C : MaskedHadamardClassNumbering H S)

/-- **The block of the charged passage into the reference class is the projection onto the colours of the source
class**. -/
theorem passageBlock_chargedPassage_ref_into (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (k : Fin (Fintype.card I / S.card)) :
    passageBlock C.chargedPassage C.referenceClass k =
      Matrix.diagonal fun x => if (C.column x).1 = k then 1 else 0 := by
  rw [C.chargedPassage_block F hadamard, doubleHadamardChargedBlock_eq_of_ref F.rowFactor F.columnFactor
    F.rowHadamard F.columnHadamard F.anchor]
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, C.column.injective.eq_iff]

/-- The diagonal of a block of the charged passage depends only on the class of the colour. -/
theorem passageBlock_chargedPassage_diag_congr (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (j i : Fin (Fintype.card I / S.card)) {x y : I} (h : (C.column x).1 = (C.column y).1) :
    passageBlock C.chargedPassage j i x x = passageBlock C.chargedPassage j i y y := by
  rw [C.chargedPassage_block F hadamard]
  exact doubleHadamardChargedBlock_diag_congr F.rowFactor F.columnFactor F.columnHadamard i j h

/-- The blocks of the charged passage out of one class are orthogonal projections. -/
theorem passageBlock_chargedPassage_mul (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (i j k : Fin (Fintype.card I / S.card)) :
    passageBlock C.chargedPassage j i * passageBlock C.chargedPassage k i =
      if j = k then passageBlock C.chargedPassage j i else 0 := by
  have _ : Nonempty S := ⟨C.anchor⟩
  have laws := doubleHadamardChargedBlock_laws F.rowFactor F.columnFactor F.rowHadamard F.columnHadamard
  rw [C.chargedPassage_block F hadamard, C.chargedPassage_block F hadamard, Matrix.submatrix_mul_equiv,
    laws.rowProduct]
  split_ifs <;> simp

/-- The blocks of the charged passage out of one class sum to `1`. -/
theorem sum_passageBlock_chargedPassage (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (i : Fin (Fintype.card I / S.card)) : ∑ j, passageBlock C.chargedPassage j i = 1 := by
  have _ : Nonempty S := ⟨C.anchor⟩
  have laws := doubleHadamardChargedBlock_laws F.rowFactor F.columnFactor F.rowHadamard F.columnHadamard
  have e := congrArg (fun M => M.submatrix C.column C.column) (laws.rowSum i)
  simp only [Matrix.submatrix_one_equiv] at e
  rw [← e]
  ext x y
  simp only [Matrix.sum_apply, Matrix.submatrix_apply, C.chargedPassage_block F hadamard]

end SymPlGH.TwoSorted.MaskedHadamardClassNumbering

namespace SymPlGH.TwoSorted.MaskedHadamardClassNumbering

open Matrix SymPlGH.CopyPartition
open scoped Classical

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)} (C : MaskedHadamardClassNumbering H S)

/-- **The blocks out of the reference class are class projections**: if they are diagonal, there is a
permutation `σ` of the classes with `B_(k ← ref) = diag(1_(class x = σ k))`. -/
theorem exists_perm_passageBlock_ref_out (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (hoff : ∀ k (y x : Fin q), y ≠ x → passageBlock C.chargedPassage k C.referenceClass y x = 0) :
    ∃ σ : Equiv.Perm (Fin (Fintype.card (Fin q) / S.card)), ∀ k,
      passageBlock C.chargedPassage k C.referenceClass =
        Matrix.diagonal fun x => if (C.column x).1 = σ k then 1 else 0 := by
  set B := fun k => passageBlock C.chargedPassage k C.referenceClass with hBdef
  set g : Fin (Fintype.card (Fin q) / S.card) → Fin q → ℂ := fun k x => B k x x
  have hdiag : ∀ k, B k = Matrix.diagonal (g k) := by
    intro k
    ext y x
    by_cases h : y = x
    · subst h; simp [g]
    · rw [Matrix.diagonal_apply_ne _ h]; exact hoff k y x h
  have hmul : ∀ k k' x, g k x * g k' x = if k = k' then g k x else 0 := by
    intro k k' x
    have e := congrFun (congrFun (C.passageBlock_chargedPassage_mul F hadamard C.referenceClass k k') x) x
    change (B k * B k') x x = _ at e
    rw [hdiag k, hdiag k', Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at e
    rw [e]
    split_ifs <;> rfl
  have hsum : ∀ x, ∑ k, g k x = 1 := by
    intro x
    have e := congrFun (congrFun (C.sum_passageBlock_chargedPassage F hadamard C.referenceClass) x) x
    rw [Matrix.sum_apply, Matrix.one_apply_eq] at e
    exact e
  have h01 : ∀ k x, g k x = 0 ∨ g k x = 1 := by
    intro k x
    have e := hmul k k x
    rw [ite_eq_left rfl] at e
    have : g k x * (g k x - 1) = 0 := by rw [mul_sub, e, mul_one, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hex : ∀ x, ∃ k, g k x = 1 := by
    intro x
    by_contra hno
    push Not at hno
    have : ∑ k, g k x = 0 := Finset.sum_eq_zero fun k _ => (h01 k x).resolve_right (hno k)
    rw [hsum x] at this
    exact one_ne_zero this
  have huniq : ∀ x k k', g k x = 1 → g k' x = 1 → k = k' := by
    intro x k k' h h'
    by_contra hk
    have e := hmul k k' x
    rw [ite_eq_right hk, h, h', one_mul] at e
    exact one_ne_zero e
  choose τ hτ using hex
  have hg : ∀ k x, g k x = if τ x = k then 1 else 0 := by
    intro k x
    split_ifs with h
    · exact h ▸ hτ x
    · exact (h01 k x).resolve_right fun h1 => h (huniq x _ _ (hτ x) h1)
  set rep : Fin (Fintype.card (Fin q) / S.card) → Fin q := fun d => C.column.symm (d, C.anchor)
  have hrep : ∀ d, (C.column (rep d)).1 = d := fun d => by simp [rep]
  set τc := fun d => τ (rep d)
  have hcls : ∀ x, τ x = τc (C.column x).1 := by
    intro x
    have e : ∀ k, g k x = g k (rep (C.column x).1) := fun k =>
      C.passageBlock_chargedPassage_diag_congr F hadamard k C.referenceClass (hrep _).symm
    have h1 := hτ x
    rw [e] at h1
    exact huniq _ _ _ h1 (hτ _)
  have hsurj : Function.Surjective τc := by
    intro k
    have hne : B k ≠ 0 := by
      intro h0
      have ht := MaskedDoubleHadamardForm.trace_chargedBlock F hadamard k C.referenceClass
      change (B k).trace = _ at ht
      rw [h0, Matrix.trace_zero] at ht
      exact (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨_, C.anchor.prop⟩).ne') ht.symm
    by_contra hk
    push Not at hk
    apply hne
    rw [hdiag k]
    ext y x
    simp only [Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs with h
    · subst h
      rw [hg, hcls, ite_eq_right (hk _)]
    · rfl
  have hbij : Function.Bijective τc := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  refine ⟨(Equiv.ofBijective τc hbij).symm, fun k => (hdiag k).trans ?_⟩
  congr 1
  funext x
  rw [hg, hcls]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · rw [← h]; exact ((Equiv.ofBijective τc hbij).symm_apply_apply _).symm
  · rw [h]; exact (Equiv.ofBijective τc hbij).apply_symm_apply k

end SymPlGH.TwoSorted.MaskedHadamardClassNumbering
