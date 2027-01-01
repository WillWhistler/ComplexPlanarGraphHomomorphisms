module

public import SymPlGH.Paper.OrderEightFamily.Hardness

/-!
# Matrices with a core `E_j`: not of group type, and hard on all graphs

Section 50.9, the step on the cores `E_j`, and the last part of Lemma 50.31.

A matrix `M` on a set of colours `C` *has the core* `K` (with the colour `o` as `0`) if its matrix
normalised at `o`, `M(x, y) M(o, o) / (M(x, o) M(o, y))`, is `K` after a labelling of the colours by
`Fin n` that labels `o` by `0` (`HasCore`). For the four cores `E_j`, `j ∈ ℤ/4`, the row of the label
`x` is `y ↦ i ^ ((j x₀ + x₁ + 2 x₂) y₀ + (x₀ + 2 x₁) y₁ + 2 x₀ y₂)` (`coreE_apply`), and the square of
the row of `100` is not a row (`coreE_sq_row_one_not_row`). Hence a matrix with a core `E_j` has
normalised rows that are not closed under the entrywise product, and it is not of group type
(`not_isOfGroupType_of_hasCore_coreE`), nor equivalent to a matrix of group type. If its entries are
fourth roots of unity and it is symmetric, its rows are orthogonal (those of `E_j` are), and its
problem on all graphs is hard (`isAllGraphsHard_of_hasCore_coreE`).

Each of the 32 matrices `C^{ε,j,k,l}` is, after the relabelling `(x₀, x₁, x₂) ↦ (x₁, x₀, x₂ + x₀)`
of its colours, a matrix with the core `E_1` for `ε = 1` and `E_3` for `ε = -1`
(`family_hasCore`); so none of them is of group type, and each is hard on all graphs.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH.Paper.OrderEight SymPlGH.Paper.AllGraphs SymPlGH.Statement
open SymPlGH.Problem.GraphMatrix
open scoped ComplexConjugate

/-- `M` **has the core** `K`, with the colour `o` as `0`: after a labelling `σ` of the colours by
`Fin n` with `σ 0 = o`, the matrix normalised at `o` is `K`. -/
def HasCore {C : Type} (M : Matrix C C ℂ) (o : C) {n : ℕ} [NeZero n]
    (K : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ σ : Fin n ≃ C, σ 0 = o ∧ ∀ x y, rowNormalised M o (σ x) (σ y) = K x y

/-! ### The cores `E_j` -/

/-- The cores `E_j` are among the twelve cores, with eight twin classes. -/
theorem coreE_mem_twelveCores (j : ZMod 4) : ([j, 1, 2, 2, 0, 0], 8) ∈ twelveCores := by
  fin_cases j <;> decide

/-- **The row of the label `x` of `E_j`** is
`y ↦ i ^ ((j x₀ + x₁ + 2 x₂) y₀ + (x₀ + 2 x₁) y₁ + 2 x₀ y₂)`, with `x = x₀ + 2 x₁ + 4 x₂`. -/
theorem coreE_apply (j : ZMod 4) (x y : Fin 8) :
    coreE j x y = cpow ((j * bit x.val 0 + bit x.val 1 + 2 * bit x.val 2) * bit y.val 0 +
      (bit x.val 0 + 2 * bit x.val 1) * bit y.val 1 + 2 * bit x.val 0 * bit y.val 2) := by
  show cpow _ = cpow _
  congr 1
  revert j x y
  decide +kernel

/-- The square of the row of the label `100` of `E_j` is `y ↦ (-1) ^ (j y₀ + y₁)`. -/
theorem coreE_row_one_sq (j : ZMod 4) (y : Fin 8) :
    coreE j 1 y ^ 2 = cpow (2 * (j * bit y.val 0 + bit y.val 1)) := by
  rw [sq]
  show cpow _ * cpow _ = cpow _
  rw [← cpow_add]
  congr 1
  revert j y
  decide +kernel

/-- **The square of the row of `100` is not a row of `E_j`**: the rows of the cores `E_j` are not
closed under the entrywise product. -/
theorem coreE_sq_row_one_not_row (j : ZMod 4) : ¬ ∃ w : Fin 8, ∀ y, coreE j 1 y ^ 2 = coreE j w y := by
  rintro ⟨w, hw⟩
  have hw' : ∀ y : Fin 8, 2 * (j * bit y.val 0 + bit y.val 1) =
      coreBilinear [j, 1, 2, 2, 0, 0] (w.val % 8) (y.val % 8) := fun y => by
    apply cpow_injective
    rw [← coreE_row_one_sq, hw y]; rfl
  clear hw
  revert j w hw'
  decide +kernel

/-- The rows of `E_j` are orthogonal. -/
theorem coreE_orthogonal (j : ZMod 4) {a b : Fin 8} (hab : a ≠ b) :
    ∑ c, coreE j a c * conj (coreE j b c) = 0 := by
  have h : ∀ (j : ZMod 4) (a b : Fin 8), a ≠ b →
      ∑ c : Fin 8, gpow (coreBilinear [j, 1, 2, 2, 0, 0] (a.val % 8) (c.val % 8) +
        -coreBilinear [j, 1, 2, 2, 0, 0] (b.val % 8) (c.val % 8)) = 0 := by
    decide +kernel
  show ∑ c, cpow _ * conj (cpow _) = 0
  simp only [conj_cpow]
  simp only [← cpow_add]
  simp only [cpow_eq_gpow, ← map_sum]
  rw [h j a b hab]; simp

/-! ### A matrix with a core `E_j` -/

section Core

variable {C : Type} {M : Matrix C C ℂ} {o : C} {j : ZMod 4}

/-- A matrix with a core `E_j` has normalised rows that are not closed under the entrywise
product. -/
theorem not_rowsClosed_of_hasCore_coreE (h : HasCore M o (coreE j)) : ¬ RowsClosed M o := by
  obtain ⟨σ, -, hσ⟩ := h
  intro hcl
  obtain ⟨w, hw⟩ := hcl (σ 1) (σ 1)
  refine coreE_sq_row_one_not_row j ⟨σ.symm w, fun y => ?_⟩
  have := hw (σ y)
  rw [hσ, ← σ.apply_symm_apply w, hσ] at this
  rw [sq, this]

/-- **A matrix with a core `E_j` is not of group type.** -/
theorem not_isOfGroupType_of_hasCore_coreE [Fintype C] (h : HasCore M o (coreE j)) : ¬ IsOfGroupType M :=
  fun hg => not_rowsClosed_of_hasCore_coreE h (hg.rowsClosed o)

/-- **A matrix with a core `E_j` is equivalent to no matrix of group type.** -/
theorem not_equivalentHere_isOfGroupType_of_hasCore_coreE [Fintype C] (h : HasCore M o (coreE j))
    {D : Type} [Fintype D] {N : Matrix D D ℂ} (hN : IsOfGroupType N) : ¬ EquivalentHere M N :=
  fun he => not_isOfGroupType_of_hasCore_coreE h (he.isOfGroupType hN)

theorem isFourthRoot_mul_conj {z : ℂ} (hz : IsFourthRoot z) : z * conj z = 1 := by
  rcases hz with rfl | rfl | rfl | rfl <;> simp

theorem isFourthRoot_pow_four {z : ℂ} (hz : IsFourthRoot z) : z ^ 4 = 1 := by
  rcases hz with rfl | rfl | rfl | rfl
  · simp
  · norm_num
  · exact Complex.I_pow_four
  · rw [Even.neg_pow (by decide), Complex.I_pow_four]

/-- **The rows of a matrix with a core `E_j` are orthogonal**, if its entries are fourth roots of
unity and it is symmetric: the rows of `E_j` are, and the phases have absolute value one. -/
theorem orthogonal_of_hasCore_coreE [Fintype C]
    (hent : ∀ x y, IsFourthRoot (M x y)) (h : HasCore M o (coreE j)) {a b : C} (hab : a ≠ b) :
    ∑ c, M a c * conj (M b c) = 0 := by
  obtain ⟨σ, -, hσ⟩ := h
  have hne : ∀ x y, M x y ≠ 0 := fun x y => isFourthRoot_ne_zero (hent x y)
  have hdec : ∀ x y, M x y = rowNormalised M o x y * (M x o * M o y) / M o o := by
    intro x y
    simp only [rowNormalised]
    field_simp [hne]
  have hsum : ∀ c, M a c * conj (M b c) =
      (M a o * conj (M b o)) * (rowNormalised M o a c * conj (rowNormalised M o b c)) := by
    intro c
    calc M a c * conj (M b c) = (rowNormalised M o a c * conj (rowNormalised M o b c)) *
          (M a o * conj (M b o)) * (M o c * conj (M o c)) / (M o o * conj (M o o)) := by
          rw [hdec a c, hdec b c]; simp only [map_mul, map_div₀]; ring
      _ = _ := by
          rw [isFourthRoot_mul_conj (hent o c), isFourthRoot_mul_conj (hent o o)]; ring
  rw [Finset.sum_congr rfl fun c _ => hsum c, ← Finset.mul_sum,
    ← σ.sum_comp (fun c => rowNormalised M o a c * conj (rowNormalised M o b c)),
    ← σ.apply_symm_apply a, ← σ.apply_symm_apply b]
  simp only [hσ]
  rw [coreE_orthogonal j (fun h' => hab (σ.symm.injective h')), mul_zero]

/-- **A matrix with a core `E_j` is hard on all graphs**: if it is symmetric with entries in
`{±1, ±i}`, then over every exact presentation of its entries, and for every numbering `e` of its
colours, its problem on all graphs is hard under adaptive exact reductions. -/
theorem isAllGraphsHard_of_hasCore_coreE [Fintype C] (hsymm : ∀ x y, M x y = M y x)
    (hent : ∀ x y, IsFourthRoot (M x y)) (h : HasCore M o (coreE j)) (e : C ≃ Fin 8) :
    IsAllGraphsHard (fun i k => M (e.symm i) (e.symm k)) := by
  by_contra hnot
  have hcl := rowsClosed_of_not_isAllGraphsHard (fun i k => M (e.symm i) (e.symm k))
    (fun a b => hsymm _ _) (e o) (isFourthRoot_ne_zero (hent _ _))
    (fun a b => by rw [div_pow, isFourthRoot_pow_four (hent _ _), isFourthRoot_pow_four (hent _ _),
      div_one])
    (fun a b hab => by
      rw [e.symm.sum_comp (fun c => M (e.symm a) c * starRingEnd ℂ (M (e.symm b) c))]
      exact orthogonal_of_hasCore_coreE hent h (e.symm.injective.ne hab))
    hnot
  apply not_rowsClosed_of_hasCore_coreE h
  intro u v
  obtain ⟨w, hw⟩ := hcl (e u) (e v)
  refine ⟨e.symm w, fun c => ?_⟩
  have := hw (e c)
  simp only [rowNormalised, Equiv.symm_apply_apply] at this ⊢
  exact this

/-- **The same over `ℚ(i)`**: the entries of a symmetric matrix with entries in `{±1, ±i}` and a
core `E_j` have an exact presentation over `ℚ(i)`, in which its problem on all graphs is hard. -/
theorem exists_gaussian_graphMatrixHard_of_hasCore_coreE [Fintype C] (hsymm : ∀ x y, M x y = M y x)
    (hent : ∀ x y, IsFourthRoot (M x y)) (h : HasCore M o (coreE j)) (e : C ≃ Fin 8) :
    ∃ G : Matrix (Fin 8) (Fin 8) GaussianRat,
      (∀ i k, toComplex (G i k) = M (e.symm i) (e.symm k)) ∧
        GraphMatrixStructuredTuringHard (gaussianGraphPresentation 8) G := by
  have hpre : ∀ z : ℂ, IsFourthRoot z → ∃ q : GaussianRat, toComplex q = z := by
    rintro z (rfl | rfl | rfl | rfl)
    · exact ⟨1, map_one _⟩
    · exact ⟨-1, by simp⟩
    · exact ⟨gaussI, toComplex_gaussI⟩
    · exact ⟨-gaussI, by rw [map_neg, toComplex_gaussI]⟩
  choose q hq using fun i k => hpre _ (hent (e.symm i) (e.symm k))
  exact ⟨q, hq, isAllGraphsHard_of_hasCore_coreE hsymm hent h e
    (gaussianGraphPresentation 8) q toComplex.toRingHom hq⟩

end Core

/-! ### The 32 matrices -/

/-- The relabelling of the colours: the colour with the bits `(x₁, x₀, x₂ + x₁)` gets the label
`(x₀, x₁, x₂)`, that is, the colour `y` gets the label `(y₁, y₀, y₂ + y₀)`. -/
def familyRelabel : Fin 8 ≃ Fin 8 where
  toFun x := bits.symm ((bits x).2.1, (bits x).1, (bits x).2.2 + (bits x).2.1)
  invFun x := bits.symm ((bits x).2.1, (bits x).1, (bits x).2.2 + (bits x).1)
  left_inv := by decide
  right_inv := by decide

/-- **The cores of the 32 matrices** (Lemma 50.31): after the relabelling
`(x₀, x₁, x₂) ↦ (x₁, x₀, x₂ + x₀)` of its colours, `C^{ε,j,k,l}` has the core `E_1` for `ε = 1`
(`e = 0`) and `E_3` for `ε = -1` (`e = 1`). -/
theorem family_hasCore (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) :
    HasCore (family e j k l) 0 (coreE (if e = 0 then 1 else 3)) := by
  refine ⟨familyRelabel, by decide, fun x y => ?_⟩
  rw [family, rowNormalised_ofExponents]
  show cpow _ = cpow _
  congr 1
  revert e j k l x y
  decide +kernel

theorem family_symm (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) (x y : Fin 8) :
    family e j k l x y = family e j k l y x := by
  show cpow _ = cpow _
  congr 1
  revert e j k l x y
  decide +kernel

/-- **None of the 32 matrices is of group type.** -/
theorem family_not_isOfGroupType (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) :
    ¬ IsOfGroupType (family e j k l) :=
  not_isOfGroupType_of_hasCore_coreE (family_hasCore e j k l)

/-- **None of the 32 matrices is equivalent to a matrix of group type.** -/
theorem family_not_equivalentHere_isOfGroupType (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2)
    {D : Type} [Fintype D] {N : Matrix D D ℂ} (hN : IsOfGroupType N) :
    ¬ EquivalentHere (family e j k l) N :=
  not_equivalentHere_isOfGroupType_of_hasCore_coreE (family_hasCore e j k l) hN

/-- **The 32 matrices are hard on all graphs**, by their cores: for every numbering of the colours
and every exact presentation of the entries. -/
theorem family_isAllGraphsHard_of_core (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2)
    (σ : Fin 8 ≃ Fin 8) :
    IsAllGraphsHard (fun x y => family e j k l (σ.symm x) (σ.symm y)) :=
  isAllGraphsHard_of_hasCore_coreE (family_symm e j k l) (fun _ _ => isFourthRoot_cpow _)
    (family_hasCore e j k l) σ

end SymPlGH.Paper.OrderEightFamily
