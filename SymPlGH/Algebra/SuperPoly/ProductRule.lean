module

public import SymPlGH.Algebra.SuperPoly.EmbeddingIso

/-!
# The product rule for tensors on arbitrary class sequences

See Section 15.

For a tensor on an arbitrary class sequence, `sortEmbed` sorts it stably by classes and embeds it. A
concatenation of two tensors of fixed class parities is carried to the product of their sorted
embeddings, times the sign `crossExp` of the class counts and class parities (`sortEmbed_tensor`). The
proof reduces to `embed_lexSort_tensor`: the stable sort of a concatenation is the stable sort of the
concatenation of the two sorted factors after the two sorts (`isLexSort_comp`, by uniqueness of the
lexicographic sort `isLexSort_unique`), and the place permutation of a tensor product by a permutation
of each factor is the tensor product of the place permutations (`tensorVec_permVec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.SuperPoly

open Equiv

variable {C : Type} [Fintype C] [LinearOrder C] {W : Type} [Fintype W] [DecidableEq W]
  {cls : W → C} {p : W → ZMod 2} {ε : C → ZMod 2}

/-! ### Permutations of a concatenation -/

/-- The permutation of a concatenation acting by `σ` on the first and by `τ` on the second part. -/
def sumPerm {n m : ℕ} (σ : Perm (Fin n)) (τ : Perm (Fin m)) : Perm (Fin (n + m)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr σ τ)

/-- The block sum of two permutations acts on a left position by the first permutation. -/
theorem sumPerm_castAdd {n m : ℕ} (σ : Perm (Fin n)) (τ : Perm (Fin m)) (i : Fin n) :
    sumPerm σ τ (Fin.castAdd m i) = Fin.castAdd m (σ i) := by
  simp [sumPerm, permCongr_apply]

/-- The block sum of two permutations acts on a right position by the second permutation. -/
theorem sumPerm_natAdd {n m : ℕ} (σ : Perm (Fin n)) (τ : Perm (Fin m)) (j : Fin m) :
    sumPerm σ τ (Fin.natAdd n j) = Fin.natAdd n (τ j) := by
  simp [sumPerm, permCongr_apply]

/-- Every left position precedes every right position. -/
theorem castAdd_lt_natAdd {n m : ℕ} (i : Fin n) (j : Fin m) : Fin.castAdd m i < Fin.natAdd n j := by
  simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega

/-- Left positions are ordered as in the left block. -/
theorem castAdd_lt_castAdd {n m : ℕ} (i i' : Fin n) :
    Fin.castAdd m i < Fin.castAdd m i' ↔ i < i' := by
  simp only [Fin.lt_def, Fin.val_castAdd]

/-- Right positions are ordered as in the right block. -/
theorem natAdd_lt_natAdd {n m : ℕ} (j j' : Fin m) :
    Fin.natAdd n j < Fin.natAdd n j' ↔ j < j' := by
  simp only [Fin.lt_def, Fin.val_natAdd]; omega

/-- The Koszul exponent of a permutation acting on the two parts separately. -/
theorem invSum_sumPerm {n m : ℕ} (σ : Perm (Fin n)) (τ : Perm (Fin m)) (d : Fin (n + m) → ZMod 2) :
    invSum (sumPerm σ τ) d = invSum σ (fun i => d (Fin.castAdd m i)) +
      invSum τ (fun j => d (Fin.natAdd n j)) := by
  unfold invSum
  rw [Fin.sum_univ_add]
  simp only [Fin.sum_univ_add, sumPerm_castAdd, sumPerm_natAdd, castAdd_lt_castAdd, natAdd_lt_natAdd]
  have z1 : ∀ (i : Fin n) (j : Fin m), (if Fin.castAdd m i < Fin.natAdd n j ∧
      Fin.natAdd n (τ j) < Fin.castAdd m (σ i) then d (Fin.castAdd m i) * d (Fin.natAdd n j) else 0) = 0 :=
    fun i j => ite_eq_right_iff.mpr fun h => absurd h.2 (not_lt.mpr (castAdd_lt_natAdd _ _).le)
  have z2 : ∀ (j : Fin m) (i : Fin n), (if Fin.natAdd n j < Fin.castAdd m i ∧
      Fin.castAdd m (σ i) < Fin.natAdd n (τ j) then d (Fin.natAdd n j) * d (Fin.castAdd m i) else 0) = 0 :=
    fun j i => ite_eq_right_iff.mpr fun h => absurd h.1 (not_lt.mpr (castAdd_lt_natAdd _ _).le)
  simp only [z1, z2, Finset.sum_const_zero, add_zero, zero_add]

/-- **Place permutations of a tensor product.** -/
theorem tensorVec_permVec {n m : ℕ} (σ : Perm (Fin n)) (τ : Perm (Fin m)) (x : (Fin n → W) → ℂ)
    (y : (Fin m → W) → ℂ) :
    tensorVec (permVec p σ x) (permVec p τ y) = permVec p (sumPerm σ τ) (tensorVec x y) := by
  funext w
  simp only [tensorVec, permVec, LinearMap.coe_mk, AddHom.coe_mk, invSum_sumPerm, bitSign_add,
    sumPerm_castAdd, sumPerm_natAdd]
  ring

/-! ### Uniqueness and composition of the stable sort -/

/-- A permutation of the positions is the lexicographic sort of a class sequence in at most one
way. -/
theorem isLexSort_unique {n : ℕ} {col : Fin n → C} {σ σ' : Perm (Fin n)} (h : IsLexSort col σ)
    (h' : IsLexSort col σ') : σ = σ' := by
  have hmono : Monotone (σ' * σ⁻¹) := by
    intro a b hab
    obtain ⟨a, rfl⟩ := σ.surjective a
    obtain ⟨b, rfl⟩ := σ.surjective b
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    rcases hab.lt_or_eq with hlt | heq
    · exact ((h' a b).mpr ((h a b).mp hlt)).le
    · rw [σ.injective heq]
  have := (Equiv.Perm.monotone_iff _).mp hmono
  rw [mul_inv_eq_one] at this
  exact this.symm

/-- A lexicographic sorting permutation preserves the order of positions with equal colour. -/
theorem IsLexSort.lt_iff_of_eq {n : ℕ} {col : Fin n → C} {σ : Perm (Fin n)} (h : IsLexSort col σ)
    {a b : Fin n} (hab : col a = col b) : σ a < σ b ↔ a < b := by
  rw [h]
  constructor
  · rintro (h1 | ⟨_, h2⟩)
    · exact absurd h1 (by rw [hab]; exact lt_irrefl _)
    · exact h2
  · exact fun h2 => Or.inr ⟨hab, h2⟩

/-- **The stable sort of a concatenation** is the stable sort of the concatenation of the sorted
factors after sorting each factor. -/
theorem isLexSort_comp {n m : ℕ} {col₁ : Fin n → C} {col₂ : Fin m → C} {σ₁ : Perm (Fin n)}
    {σ₂ : Perm (Fin m)} (h₁ : IsLexSort col₁ σ₁) (h₂ : IsLexSort col₂ σ₂) {ρ : Perm (Fin (n + m))}
    (hρ : IsLexSort (Fin.append (fun i => col₁ (σ₁⁻¹ i)) (fun j => col₂ (σ₂⁻¹ j))) ρ) :
    IsLexSort (Fin.append col₁ col₂) (ρ * sumPerm σ₁ σ₂) := by
  intro a b
  simp only [Perm.mul_apply]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a <;>
    refine Fin.addCases (fun i' => ?_) (fun j' => ?_) b <;>
    simp only [sumPerm_castAdd, sumPerm_natAdd] <;>
    rw [hρ] <;>
    simp only [Fin.append_left, Fin.append_right, Perm.inv_def, Equiv.symm_apply_apply,
      castAdd_lt_castAdd, natAdd_lt_natAdd, castAdd_lt_natAdd, and_true]
  · constructor
    · rintro (h | ⟨he, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨he, (h₁.lt_iff_of_eq he).mp h⟩
    · rintro (h | ⟨he, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨he, (h₁.lt_iff_of_eq he).mpr h⟩
  · have h1 : ¬ Fin.natAdd n j < Fin.castAdd m i' := not_lt.mpr (castAdd_lt_natAdd _ _).le
    have h2 : ¬ Fin.natAdd n (σ₂ j) < Fin.castAdd m (σ₁ i') := not_lt.mpr (castAdd_lt_natAdd _ _).le
    simp only [h1, h2, and_false, or_false]
  · constructor
    · rintro (h | ⟨he, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨he, (h₂.lt_iff_of_eq he).mp h⟩
    · rintro (h | ⟨he, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨he, (h₂.lt_iff_of_eq he).mpr h⟩

/-! ### Sorting and embedding -/

/-- The stable sort by classes of a class sequence. -/
def lexSort {n : ℕ} (col : Fin n → C) : Perm (Fin n) := (Tuple.sort col)⁻¹

/-- The lexicographic sorting permutation sorts the colouring. -/
theorem isLexSort_lexSort {n : ℕ} (col : Fin n → C) : IsLexSort col (lexSort col) :=
  isLexSort_sort col

/-- The colouring composed with the inverse sorting permutation is monotone. -/
theorem monotone_sorted {n : ℕ} (col : Fin n → C) :
    Monotone fun i => col ((lexSort col)⁻¹ i) := by
  have := Tuple.monotone_sort col
  simp only [lexSort, inv_inv]
  exact this

/-- The lexicographic sort of a monotone colouring is the identity. -/
theorem lexSort_of_monotone {n : ℕ} {col : Fin n → C} (h : Monotone col) : lexSort col = 1 := by
  refine isLexSort_unique (isLexSort_lexSort col) fun a b => ?_
  simp only [Perm.one_apply]
  constructor
  · intro hab
    rcases (h hab.le).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hab⟩
  · rintro (hlt | ⟨_, hab⟩)
    · by_contra hba
      exact absurd (h (not_lt.mp hba)) (not_le.mpr hlt)
    · exact hab

variable (cls p ε) in
/-- **The sorted embedding** of a tensor on a class sequence: stable sort by classes, then embed. -/
def sortEmbed {n : ℕ} (col : Fin n → C) (x : (Fin n → W) → ℂ) : FreeSuper (tupleVars cls p ε) :=
  embed cls p ε n (permVec p (lexSort col) x)

/-- For a monotone colouring the sorted embedding is the plain embedding. -/
theorem sortEmbed_of_monotone {n : ℕ} {col : Fin n → C} (h : Monotone col)
    (x : (Fin n → W) → ℂ) : sortEmbed cls p ε col x = embed cls p ε n x := by
  simp [sortEmbed, lexSort_of_monotone h, permVec_one]

/-- Permuting a tuple does not change its colour parity count. -/
theorem parZ_perm {n : ℕ} (σ : Perm (Fin n)) (w : Fin n → W) (c : C) :
    parZ cls p (fun a => w (σ a)) c = parZ cls p w c := by
  unfold parZ
  exact Equiv.sum_comp σ (fun i => if cls (w i) = c then p (w i) else 0)

/-- Permuting the colouring does not change its colour counts. -/
theorem countZ_perm {n : ℕ} (σ : Perm (Fin n)) (col : Fin n → C) :
    countZ (fun i => col (σ⁻¹ i)) = countZ col := by
  funext c
  unfold countZ
  exact Equiv.sum_comp σ⁻¹ (fun i => if col i = c then 1 else 0)

/-- A place permutation carries a tensor on a class sequence with fixed class parities to the
permuted class sequence with the same class parities. -/
theorem permVec_support {n : ℕ} {col : Fin n → C} {π : C → ZMod 2} {x : (Fin n → W) → ℂ}
    (hx : ∀ v, x v ≠ 0 → (fun i => cls (v i)) = col ∧ parZ cls p v = π) (σ : Perm (Fin n)) :
    ∀ w, permVec p σ x w ≠ 0 → (fun i => cls (w i)) = (fun i => col (σ⁻¹ i)) ∧ parZ cls p w = π := by
  intro w hw
  have hx' : x (fun a => w (σ a)) ≠ 0 := by
    intro h; apply hw; simp [permVec, h]
  obtain ⟨h1, h2⟩ := hx _ hx'
  refine ⟨funext fun i => ?_, ?_⟩
  · have := congrFun h1 (σ⁻¹ i)
    simp only [Perm.inv_def, Equiv.apply_symm_apply] at this
    rw [this, Perm.inv_def]
  · rw [← h2]
    funext c
    exact (parZ_perm σ w c).symm

/-- **The product rule on arbitrary class sequences.** -/
theorem sortEmbed_tensor {n m : ℕ} (col₁ : Fin n → C) (col₂ : Fin m → C) (x : (Fin n → W) → ℂ)
    (y : (Fin m → W) → ℂ) (π₁ π₂ : C → ZMod 2)
    (hx : ∀ v, x v ≠ 0 → (fun i => cls (v i)) = col₁ ∧ parZ cls p v = π₁)
    (hy : ∀ w, y w ≠ 0 → (fun j => cls (w j)) = col₂ ∧ parZ cls p w = π₂) :
    sortEmbed cls p ε (Fin.append col₁ col₂) (tensorVec x y) =
      bitSign (crossExp ε (countZ col₁) π₁ (countZ col₂) π₂) •
        (sortEmbed cls p ε col₁ x * sortEmbed cls p ε col₂ y) := by
  set σ₁ := lexSort col₁
  set σ₂ := lexSort col₂
  set ρ := lexSort (Fin.append (fun i => col₁ (σ₁⁻¹ i)) (fun j => col₂ (σ₂⁻¹ j)))
  have hσ : lexSort (Fin.append col₁ col₂) = ρ * sumPerm σ₁ σ₂ :=
    isLexSort_unique (isLexSort_lexSort _)
      (isLexSort_comp (isLexSort_lexSort col₁) (isLexSort_lexSort col₂) (isLexSort_lexSort _))
  rw [sortEmbed, hσ, ← permVec_mul, ← tensorVec_permVec]
  rw [embed_lexSort_tensor (fun i => col₁ (σ₁⁻¹ i)) (fun j => col₂ (σ₂⁻¹ j)) (monotone_sorted col₁)
    (monotone_sorted col₂) ρ (isLexSort_lexSort _) _ _ π₁ π₂ (permVec_support hx σ₁)
    (permVec_support hy σ₂), countZ_perm, countZ_perm]
  rfl

end SymPlGH.Algebra.SuperPoly
