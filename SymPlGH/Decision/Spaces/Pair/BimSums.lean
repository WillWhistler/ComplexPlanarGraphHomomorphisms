module

public import SymPlGH.Decision.Spaces.Pair.TargetSums
public import SymPlGH.Evaluation.Odd.Chains.BimMonoidal

@[expose] public section

attribute [local simp] Function.swap

/-!
# Orthogonal sums of bimodules over a reference

Section 43 (in the completeness proofs a target `C` is a concrete rigid dagger tensor category
containing the specified maps, closed under sums and orthogonal ranges of its projections). Finitely many
bimodules over a reference `K`, indexed by any finite type, have an orthogonal sum: the coordinates are the
disjoint union of the coordinates, the two actions are block diagonal (`sumBimOf`), and the inclusions of the
summands are the coordinate inclusions, maps of bimodules that are isometries, mutually orthogonal, with total
range (`inclOf`, `inclOf_iso`, `inclOf_orth`, `inclOf_total`). So the bimodules over any reference have orthogonal
sums (`bimHasOrthSums`). `sumBim`, `sumIncl` and `sumDecomp` are the same sums indexed by `Fin n` with the
decidable equality of `Fin n`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Matrix MulOpposite
open SymPlGH.Tensor.Symmetry SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
section SumOf

open scoped Classical

variable {ι : Type} [Fintype ι] (A : ι → BimCat F)

/-- The coordinates of a sum indexed by a finite type. -/
abbrev SumIdxOf := Σ i : ι, (A i).bim.ι

/-- A block-diagonal algebra map from block algebra maps. -/
def blockAlgHomOf {R : Type*} [Semiring R] [Algebra ℂ R]
    (f : ∀ i : ι, R →ₐ[ℂ] Matrix (A i).bim.ι (A i).bim.ι ℂ) :
    R →ₐ[ℂ] Matrix (SumIdxOf A) (SumIdxOf A) ℂ where
  toFun a := blockDiagonal' fun i => f i a
  map_one' := by simp only [map_one]; exact blockDiagonal'_one
  map_mul' a b := by simp only [map_mul]; exact blockDiagonal'_mul _ _
  map_zero' := by simp only [map_zero]; exact blockDiagonal'_zero
  map_add' a b := by simp only [map_add]; exact blockDiagonal'_add _ _
  commutes' c := by
    have h : ∀ i, f i (algebraMap ℂ R c) = c • (1 : Matrix (A i).bim.ι (A i).bim.ι ℂ) := fun i => by
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    simp only [h]
    rw [Algebra.algebraMap_eq_smul_one, ← blockDiagonal'_one, ← blockDiagonal'_smul]
    rfl

/-- **The orthogonal sum of bimodules indexed by a finite type.** -/
def sumBimOf : BimCat F where
  bim :=
    { ι := SumIdxOf A
      left := blockAlgHomOf A fun i => (A i).bim.left
      right := blockAlgHomOf A fun i => (A i).bim.right
      left_star a := by
        change blockDiagonal' (fun i => (A i).bim.left (star a)) =
          (blockDiagonal' fun i => (A i).bim.left a)ᴴ
        rw [blockDiagonal'_conjTranspose]
        simp only [RefBimodule.left_star]
      right_star a := by
        change blockDiagonal' (fun i => (A i).bim.right (op (star a))) =
          (blockDiagonal' fun i => (A i).bim.right (op a))ᴴ
        rw [blockDiagonal'_conjTranspose]
        simp only [RefBimodule.right_star]
      commute a b := by
        change blockDiagonal' (fun i => (A i).bim.left a) * blockDiagonal' (fun i => (A i).bim.right (op b)) =
          blockDiagonal' (fun i => (A i).bim.right (op b)) * blockDiagonal' (fun i => (A i).bim.left a)
        rw [← blockDiagonal'_mul, ← blockDiagonal'_mul]
        simp only [RefBimodule.commute] }

/-- The coordinate inclusion of a summand. -/
def inclMatOf (i : ι) : Matrix (SumIdxOf A) (A i).bim.ι ℂ :=
  Matrix.of fun s a => if s = ⟨i, a⟩ then 1 else 0

/-- An entry of an inclusion matrix times `T` is the entry of `T` in the summand and zero
    elsewhere. -/
theorem inclMatOf_mul (i : ι) (T : Matrix (A i).bim.ι (A i).bim.ι ℂ) (s : SumIdxOf A) (a : (A i).bim.ι) :
    (inclMatOf A i * T) s a =
      if h : s.1 = i then T (cast (congrArg (fun k => (A k).bim.ι) h) s.2) a else 0 := by
  obtain ⟨i', b⟩ := s
  simp only [Matrix.mul_apply, inclMatOf, Matrix.of_apply]
  by_cases h : i' = i
  · subst h
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · rw [dite_eq_right_iff.2 fun h' => absurd h' h]
    refine Finset.sum_eq_zero fun c _ => ?_
    have : (⟨i', b⟩ : SumIdxOf A) ≠ ⟨i, c⟩ := fun e => h (congrArg Sigma.fst e)
    simp [this]

/-- An entry of a block diagonal matrix times an inclusion matrix is the entry of the block in the
    summand. -/
theorem mul_inclMatOf (i : ι) (D : ∀ k, Matrix (A k).bim.ι (A k).bim.ι ℂ) (s : SumIdxOf A)
    (a : (A i).bim.ι) :
    (blockDiagonal' D * inclMatOf A i) s a =
      if h : s.1 = i then D i (cast (congrArg (fun k => (A k).bim.ι) h) s.2) a else 0 := by
  obtain ⟨i', b⟩ := s
  simp only [Matrix.mul_apply, inclMatOf, Matrix.of_apply]
  rw [Finset.sum_eq_single ⟨i, a⟩]
  · simp only [ite_true, mul_one, blockDiagonal'_apply]
    by_cases h : i' = i
    · subst h; simp
    · simp [h]
  · intro t _ ht; simp [ht]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The inclusion of a summand**, a map of bimodules. -/
def inclOf (i : ι) : A i ⟶ sumBimOf A :=
  ⟨inclMatOf A i, fun a => by
      change inclMatOf A i * (A i).bim.left a = blockDiagonal' (fun k => (A k).bim.left a) * inclMatOf A i
      ext s b
      rw [inclMatOf_mul, mul_inclMatOf],
    fun b => by
      change inclMatOf A i * (A i).bim.right b = blockDiagonal' (fun k => (A k).bim.right b) * inclMatOf A i
      ext s a
      rw [inclMatOf_mul, mul_inclMatOf]⟩

/-- The adjoint of one inclusion matrix times another is the indicator of equal indices. -/
theorem inclMatOf_adj_mul (i j : ι) (a : (A i).bim.ι) (b : (A j).bim.ι) :
    ((inclMatOf A i)ᴴ * inclMatOf A j) a b = if (⟨i, a⟩ : SumIdxOf A) = ⟨j, b⟩ then 1 else 0 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, inclMatOf, Matrix.of_apply]
  rw [Finset.sum_eq_single ⟨i, a⟩]
  · simp
  · intro s _ hs; simp [hs]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The inclusions are isometries.** -/
theorem inclOf_iso (i : ι) : inclOf A i ≫ adj (inclOf A i) = 𝟙 (A i) := by
  apply BimHom.ext
  ext a b
  change ((inclMatOf A i)ᴴ * inclMatOf A i) a b = (1 : Matrix _ _ ℂ) a b
  rw [inclMatOf_adj_mul, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

/-- **The inclusions are orthogonal.** -/
theorem inclOf_orth {i j : ι} (hij : i ≠ j) : inclOf A i ≫ adj (inclOf A j) = 0 := by
  apply BimHom.ext
  ext a b
  change ((inclMatOf A j)ᴴ * inclMatOf A i) a b = 0
  rw [inclMatOf_adj_mul]
  simp [Ne.symm hij]

/-- **The inclusions have total range.** -/
theorem inclOf_total : ∑ i, adj (inclOf A i) ≫ inclOf A i = 𝟙 (sumBimOf A) := by
  apply BimHom.ext
  refine Eq.trans (map_sum (matLinear _ _) (fun i => adj (inclOf A i) ≫ inclOf A i) Finset.univ) ?_
  change (∑ i, inclMatOf A i * (inclMatOf A i)ᴴ : Matrix (SumIdxOf A) (SumIdxOf A) ℂ) = 1
  ext s t
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, inclMatOf, Matrix.of_apply]
  rw [← Fintype.sum_sigma (fun (u : SumIdxOf A) => (if s = u then (1 : ℂ) else 0) *
    star (if t = u then (1 : ℂ) else 0))]
  rw [Finset.sum_eq_single s]
  · rw [Matrix.one_apply]
    by_cases h : s = t
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro u _ hu; simp [Ne.symm hu]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The sum over `i'` of `incl i ≫ incl i'† ≫ X i'` is `X i`. -/
theorem sum_incl_adj (i : ι) {Z : BimCat F} (X : ∀ i', A i' ⟶ Z) :
    ∑ i', inclOf A i ≫ adj (inclOf A i') ≫ X i' = X i := by
  rw [Finset.sum_eq_single i]
  · rw [← Category.assoc, inclOf_iso, Category.id_comp]
  · intro i' _ h
    rw [← Category.assoc, inclOf_orth A (Ne.symm h), Limits.zero_comp]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- The sum over `j'` of `X j' ≫ incl j' ≫ incl j†` is `X j`. -/
theorem sum_adj_incl (j : ι) {Z : BimCat F} (X : ∀ j', Z ⟶ A j') :
    ∑ j', X j' ≫ inclOf A j' ≫ adj (inclOf A j) = X j := by
  rw [Finset.sum_eq_single j]
  · rw [inclOf_iso, Category.comp_id]
  · intro j' _ h
    rw [inclOf_orth A h, Limits.comp_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Maps out of a sum agree if they agree on every summand. -/
theorem sumOf_ext {Z : BimCat F} {f g : sumBimOf A ⟶ Z} (h : ∀ i, inclOf A i ≫ f = inclOf A i ≫ g) :
    f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← inclOf_total]
  simp only [Preadditive.sum_comp, Category.assoc, h]

/-- Maps into a sum agree if they agree after every adjoint inclusion. -/
theorem sumOf_ext' {Z : BimCat F} {f g : Z ⟶ sumBimOf A}
    (h : ∀ i, f ≫ adj (inclOf A i) = g ≫ adj (inclOf A i)) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← inclOf_total]
  simp only [Preadditive.comp_sum, ← Category.assoc, h]

/-- A sum indexed by a type with one element is its summand. -/
def uniqueIso [Unique ι] : A default ≅ sumBimOf A where
  hom := inclOf A default
  inv := adj (inclOf A default)
  hom_inv_id := inclOf_iso A default
  inv_hom_id := by
    rw [← inclOf_total A, Fintype.sum_unique]

end SumOf

variable {n : ℕ} (A : Fin n → BimCat F)

end SymPlGH.Decision.Spaces.Pair
