module

public import SymPlGH.Paper.Section15StepsSymmetryCalculusWords

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.44(iii): the tensor product of two numberings

The numberings of Lemma 15.44 are the numberings of the classes together with those of the grade labels: the tensor
product of two algebras of numberings. A factor of the numberings of a family of objects is an algebra `𝒩ᵢ` with its
laws, a right action of `𝒩ᵢ` on `𝒩ᵢ ⊗ X_a` for every letter commuting with the projection of the letter, and a
(`NumFactor`); with a central projection acting alike on both sides of every letter (`NumCut`) it gives the data of
the objects with the numbering adjoined (`NumFactor.toData`). For two factors whose right actions commute once each
is placed beside the other algebra (`lift₁`, `lift₂`), the tensor product `𝒩₁ ⊗ 𝒩₂`, with the product of the right
actions, is a factor again (`NumFactor.tensor`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps.NumberedCalculus

open Matrix
open scoped Matrix Kronecker

section Lifts

variable {G₁ G₂ A : Type} [Fintype G₁] [DecidableEq G₁] [Fintype G₂] [DecidableEq G₂] [Fintype A] [DecidableEq A]

/-- The coordinates `(𝒩₁ ⊗ 𝒩₂) ⊗ A = (𝒩₁ ⊗ A) ⊗ 𝒩₂`. -/
def liftEquiv₁ : (G₁ × G₂) × A ≃ (G₁ × A) × G₂ where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv p := rfl
  right_inv p := rfl

/-- A map of `𝒩₁ ⊗ A` beside the identity of `𝒩₂`, on `(𝒩₁ ⊗ 𝒩₂) ⊗ A`. -/
def lift₁ (M : Matrix (G₁ × A) (G₁ × A) ℂ) : Matrix ((G₁ × G₂) × A) ((G₁ × G₂) × A) ℂ :=
  (M ⊗ₖ (1 : Matrix G₂ G₂ ℂ)).submatrix liftEquiv₁ liftEquiv₁

/-- A map of `𝒩₂ ⊗ A` beside the identity of `𝒩₁`, on `(𝒩₁ ⊗ 𝒩₂) ⊗ A`. -/
def lift₂ (M : Matrix (G₂ × A) (G₂ × A) ℂ) : Matrix ((G₁ × G₂) × A) ((G₁ × G₂) × A) ℂ :=
  ((1 : Matrix G₁ G₁ ℂ) ⊗ₖ M).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)

theorem lift₁_mul (M N : Matrix (G₁ × A) (G₁ × A) ℂ) :
    (lift₁ M : Matrix ((G₁ × G₂) × A) _ ℂ) * lift₁ N = lift₁ (M * N) := by
  rw [lift₁, lift₁, lift₁, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

theorem lift₂_mul (M N : Matrix (G₂ × A) (G₂ × A) ℂ) :
    (lift₂ M : Matrix ((G₁ × G₂) × A) _ ℂ) * lift₂ N = lift₂ (M * N) := by
  rw [lift₂, lift₂, lift₂, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

theorem lift₁_conjTranspose (M : Matrix (G₁ × A) (G₁ × A) ℂ) :
    (lift₁ M : Matrix ((G₁ × G₂) × A) _ ℂ)ᴴ = lift₁ Mᴴ := by
  rw [lift₁, lift₁, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem lift₂_conjTranspose (M : Matrix (G₂ × A) (G₂ × A) ℂ) :
    (lift₂ M : Matrix ((G₁ × G₂) × A) _ ℂ)ᴴ = lift₂ Mᴴ := by
  rw [lift₂, lift₂, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem lift₁_one : (lift₁ (1 : Matrix (G₁ × A) (G₁ × A) ℂ) : Matrix ((G₁ × G₂) × A) _ ℂ) = 1 := by
  rw [lift₁, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem lift₂_one : (lift₂ (1 : Matrix (G₂ × A) (G₂ × A) ℂ) : Matrix ((G₁ × G₂) × A) _ ℂ) = 1 := by
  rw [lift₂, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem lift₁_sum {ι : Type} (s : Finset ι) (M : ι → Matrix (G₁ × A) (G₁ × A) ℂ) :
    (lift₁ (∑ i ∈ s, M i) : Matrix ((G₁ × G₂) × A) _ ℂ) = ∑ i ∈ s, lift₁ (M i) := by
  ext p q; simp only [lift₁, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

theorem lift₂_sum {ι : Type} (s : Finset ι) (M : ι → Matrix (G₂ × A) (G₂ × A) ℂ) :
    (lift₂ (∑ i ∈ s, M i) : Matrix ((G₁ × G₂) × A) _ ℂ) = ∑ i ∈ s, lift₂ (M i) := by
  ext p q; simp only [lift₂, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

theorem lift₁_smul (c : ℂ) (M : Matrix (G₁ × A) (G₁ × A) ℂ) :
    (lift₁ (c • M) : Matrix ((G₁ × G₂) × A) _ ℂ) = c • lift₁ M := by
  ext p q; simp only [lift₁, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem lift₂_smul (c : ℂ) (M : Matrix (G₂ × A) (G₂ × A) ℂ) :
    (lift₂ (c • M) : Matrix ((G₁ × G₂) × A) _ ℂ) = c • lift₂ M := by
  ext p q; simp only [lift₂, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem lift₁_kron_eq (N : Matrix G₁ G₁ ℂ) :
    (lift₁ (N ⊗ₖ (1 : Matrix A A ℂ)) : Matrix ((G₁ × G₂) × A) _ ℂ) =
      (N ⊗ₖ (1 : Matrix (G₂ × A) (G₂ × A) ℂ)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
  ext ⟨⟨g, h⟩, x⟩ ⟨⟨g', h'⟩, x'⟩
  simp only [lift₁, liftEquiv₁, Matrix.submatrix_apply, Equiv.coe_fn_mk, kroneckerMap_apply, Matrix.one_apply,
    Equiv.prodAssoc_apply, Prod.mk.injEq]
  by_cases a : h = h' <;> by_cases b : x = x' <;> simp [a, b]

theorem lift₂_kron_eq (N : Matrix G₂ G₂ ℂ) :
    (lift₂ (N ⊗ₖ (1 : Matrix A A ℂ)) : Matrix ((G₁ × G₂) × A) _ ℂ) =
      ((1 : Matrix (G₁ × A) (G₁ × A) ℂ) ⊗ₖ N).submatrix liftEquiv₁ liftEquiv₁ := by
  ext ⟨⟨g, h⟩, x⟩ ⟨⟨g', h'⟩, x'⟩
  simp only [lift₂, liftEquiv₁, Matrix.submatrix_apply, Equiv.coe_fn_mk, kroneckerMap_apply, Matrix.one_apply,
    Equiv.prodAssoc_apply, Prod.mk.injEq]
  by_cases a : g = g' <;> by_cases b : x = x' <;> simp [a, b, mul_comm]

/-- A map of `𝒩₁` alone commutes with every map placed beside `𝒩₁`. -/
theorem lift₁_kron_comm_lift₂ (N : Matrix G₁ G₁ ℂ) (M : Matrix (G₂ × A) (G₂ × A) ℂ) :
    (lift₁ (N ⊗ₖ (1 : Matrix A A ℂ)) : Matrix ((G₁ × G₂) × A) _ ℂ) * lift₂ M = lift₂ M * lift₁ (N ⊗ₖ 1) := by
  rw [lift₁_kron_eq, lift₂, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]

/-- A map of `𝒩₂` alone commutes with every map placed beside `𝒩₂`. -/
theorem lift₂_kron_comm_lift₁ (N : Matrix G₂ G₂ ℂ) (M : Matrix (G₁ × A) (G₁ × A) ℂ) :
    (lift₂ (N ⊗ₖ (1 : Matrix A A ℂ)) : Matrix ((G₁ × G₂) × A) _ ℂ) * lift₁ M = lift₁ M * lift₂ (N ⊗ₖ 1) := by
  rw [lift₂_kron_eq, lift₁, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]

/-- The product of two maps of the two algebras, beside `A`. -/
theorem lift₁_mul_lift₂_kron (N₁ : Matrix G₁ G₁ ℂ) (N₂ : Matrix G₂ G₂ ℂ) :
    (lift₁ (N₁ ⊗ₖ (1 : Matrix A A ℂ)) : Matrix ((G₁ × G₂) × A) _ ℂ) * lift₂ (N₂ ⊗ₖ (1 : Matrix A A ℂ)) =
      (N₁ ⊗ₖ N₂) ⊗ₖ (1 : Matrix A A ℂ) := by
  rw [lift₁_kron_eq, lift₂, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul]
  ext ⟨⟨g, h⟩, x⟩ ⟨⟨g', h'⟩, x'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, kroneckerMap_apply]
  ring

/-- The identity of `𝒩₁ ⊗ 𝒩₂` beside a map of `A` is the map beside the identity of `𝒩₁`. -/
theorem one_kron_eq_lift₁ (P : Matrix A A ℂ) :
    ((1 : Matrix (G₁ × G₂) (G₁ × G₂) ℂ) ⊗ₖ P) = lift₁ ((1 : Matrix G₁ G₁ ℂ) ⊗ₖ P) := by
  ext ⟨⟨g, h⟩, x⟩ ⟨⟨g', h'⟩, x'⟩
  simp only [lift₁, liftEquiv₁, Matrix.submatrix_apply, Equiv.coe_fn_mk, kroneckerMap_apply, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases a : g = g' <;> by_cases b : h = h' <;> simp [a, b]

theorem one_kron_eq_lift₂ (P : Matrix A A ℂ) :
    ((1 : Matrix (G₁ × G₂) (G₁ × G₂) ℂ) ⊗ₖ P) = lift₂ ((1 : Matrix G₂ G₂ ℂ) ⊗ₖ P) := by
  ext ⟨⟨g, h⟩, x⟩ ⟨⟨g', h'⟩, x'⟩
  simp only [lift₂, Matrix.submatrix_apply, Equiv.prodAssoc_apply, kroneckerMap_apply, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases a : g = g' <;> by_cases b : h = h' <;> simp [a, b]

end Lifts

section Algebra

variable {G₁ G₂ : Type} [Fintype G₁] [DecidableEq G₁] [Fintype G₂] [DecidableEq G₂]

/-- **The product of the tensor product of two algebras of numberings.** -/
def tensorM (m₁ : Matrix G₁ (G₁ × G₁) ℂ) (m₂ : Matrix G₂ (G₂ × G₂) ℂ) :
    Matrix (G₁ × G₂) ((G₁ × G₂) × (G₁ × G₂)) ℂ :=
  Matrix.of fun x ab => m₁ x.1 (ab.1.1, ab.2.1) * m₂ x.2 (ab.1.2, ab.2.2)

theorem Lb_tensorM (m₁ : Matrix G₁ (G₁ × G₁) ℂ) (m₂ : Matrix G₂ (G₂ × G₂) ℂ) (x : G₁ × G₂) :
    Lb (tensorM m₁ m₂) x = Lb m₁ x.1 ⊗ₖ Lb m₂ x.2 := by
  ext a b; simp [Lb, tensorM]

theorem Rb_tensorM (m₁ : Matrix G₁ (G₁ × G₁) ℂ) (m₂ : Matrix G₂ (G₂ × G₂) ℂ) (n : G₁ × G₂) :
    Rb (tensorM m₁ m₂) n = Rb m₁ n.1 ⊗ₖ Rb m₂ n.2 := by
  ext a b; simp [Rb, tensorM]

variable {m₁ : Matrix G₁ (G₁ × G₁) ℂ} {one₁ : G₁ → ℂ} {m₂ : Matrix G₂ (G₂ × G₂) ℂ} {one₂ : G₂ → ℂ}

/-- **The laws of the tensor product of two algebras of numberings.** -/
def NAlg.tensor (N₁ : NAlg m₁ one₁) (N₂ : NAlg m₂ one₂) :
    NAlg (tensorM m₁ m₂) (fun x => one₁ x.1 * one₂ x.2) where
  assoc x' x n k := by
    simp only [tensorM, Matrix.of_apply, Fintype.sum_prod_type]
    calc ∑ z₁, ∑ z₂, m₁ x'.1 (z₁, k.1) * m₂ x'.2 (z₂, k.2) * (m₁ z₁ (x.1, n.1) * m₂ z₂ (x.2, n.2))
        = (∑ z₁, m₁ x'.1 (z₁, k.1) * m₁ z₁ (x.1, n.1)) * ∑ z₂, m₂ x'.2 (z₂, k.2) * m₂ z₂ (x.2, n.2) := by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = (∑ j₁, m₁ x'.1 (x.1, j₁) * m₁ j₁ (n.1, k.1)) * ∑ j₂, m₂ x'.2 (x.2, j₂) * m₂ j₂ (n.2, k.2) := by
          rw [N₁.assoc, N₂.assoc]
      _ = _ := by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  runit y' a := by
    simp only [tensorM, Matrix.of_apply, Fintype.sum_prod_type]
    calc ∑ y₁, ∑ y₂, m₁ y'.1 (a.1, y₁) * m₂ y'.2 (a.2, y₂) * (one₁ y₁ * one₂ y₂)
        = (∑ y₁, m₁ y'.1 (a.1, y₁) * one₁ y₁) * ∑ y₂, m₂ y'.2 (a.2, y₂) * one₂ y₂ := by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [N₁.runit, N₂.runit]
          obtain ⟨y₁, y₂⟩ := y'
          obtain ⟨a₁, a₂⟩ := a
          by_cases h₁ : y₁ = a₁ <;> by_cases h₂ : y₂ = a₂ <;> simp [h₁, h₂]
  lunit j i := by
    simp only [tensorM, Matrix.of_apply, Fintype.sum_prod_type]
    calc ∑ y₁, ∑ y₂, m₁ j.1 (y₁, i.1) * m₂ j.2 (y₂, i.2) * (one₁ y₁ * one₂ y₂)
        = (∑ y₁, m₁ j.1 (y₁, i.1) * one₁ y₁) * ∑ y₂, m₂ j.2 (y₂, i.2) * one₂ y₂ := by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [N₁.lunit, N₂.lunit]
          obtain ⟨j₁, j₂⟩ := j
          obtain ⟨i₁, i₂⟩ := i
          by_cases h₁ : j₁ = i₁ <;> by_cases h₂ : j₂ = i₂ <;> simp [h₁, h₂]
  sR n j := N₁.sR n.1 j.1 * N₂.sR n.2 j.2
  sL x j := N₁.sL x.1 j.1 * N₂.sL x.2 j.2
  adjR n := by
    rw [Rb_tensorM, Matrix.conjTranspose_kronecker, N₁.adjR, N₂.adjR, nSum_kron, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [nKron_sum]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [Rb_tensorM, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  adjL x := by
    rw [Lb_tensorM, Matrix.conjTranspose_kronecker, N₁.adjL, N₂.adjL, nSum_kron, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [nKron_sum]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [Lb_tensorM, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]

end Algebra

section Factor

variable {ι : Type} (Xo : ι → Type) [∀ a, Fintype (Xo a)] [∀ a, DecidableEq (Xo a)] (proj : ∀ a, Matrix (Xo a) (Xo a) ℂ)

/-- **A factor of the numberings of a family of objects**: an algebra of numberings with its laws and a right action on
`𝒩 ⊗ X_a` for every letter commuting with the projection of the letter. -/
structure NumFactor where
  G : Type
  [fG : Fintype G]
  [dG : DecidableEq G]
  m : Matrix G (G × G) ℂ
  one : G → ℂ
  alg : NAlg m one
  rAct : ∀ a, G → Matrix (G × Xo a) (G × Xo a) ℂ
  rAct_isRAct : ∀ a, IsRAct alg (rAct a)
  proj_rAct : ∀ a n, rAct a n * ((1 : Matrix G G ℂ) ⊗ₖ proj a) = ((1 : Matrix G G ℂ) ⊗ₖ proj a) * rAct a n

attribute [instance] NumFactor.fG NumFactor.dG

variable {Xo proj}

/-- **A central projection of the numberings acting alike on both sides of every letter.** -/
structure NumCut (F : NumFactor Xo proj) where
  e : F.G → ℂ
  e_herm : (∑ x, e x • Lb F.m x)ᴴ = ∑ x, e x • Lb F.m x
  e_idem : (∑ x, e x • Lb F.m x) * (∑ x, e x • Lb F.m x) = ∑ x, e x • Lb F.m x
  e_central : ∀ x, (∑ y, e y • Lb F.m y) * Lb F.m x = Lb F.m x * (∑ y, e y • Lb F.m y)
  e_alike : ∀ a, ∑ x, e x • F.rAct a x = (∑ x, e x • Lb F.m x) ⊗ₖ (1 : Matrix (Xo a) (Xo a) ℂ)

/-- **The objects with a numbering adjoined**, from a factor of the numberings. -/
@[reducible] def NumFactor.toData (F : NumFactor Xo proj) (hh : ∀ a, (proj a)ᴴ = proj a) (hi : ∀ a, proj a * proj a = proj a)
    (E : NumCut F) : Data where
  ι := ι
  X := Xo
  G := F.G
  m := F.m
  one := F.one
  alg := F.alg
  rAct := F.rAct
  rAct_isRAct := F.rAct_isRAct
  proj := proj
  proj_herm := hh
  proj_idem := hi
  proj_rAct := F.proj_rAct
  e := E.e
  e_herm := E.e_herm
  e_idem := E.e_idem
  e_central := E.e_central
  e_alike := E.e_alike

/-- **The right actions of two factors commute** once each is placed beside the other algebra. -/
def NumFactor.Commute (F₁ F₂ : NumFactor Xo proj) : Prop :=
  ∀ a n₁ n₂, (lift₁ (F₁.rAct a n₁) : Matrix ((F₁.G × F₂.G) × Xo a) _ ℂ) * lift₂ (F₂.rAct a n₂) =
    lift₂ (F₂.rAct a n₂) * lift₁ (F₁.rAct a n₁)

/-- **The tensor product of two factors of the numberings** whose right actions commute. -/
def NumFactor.tensor (F₁ F₂ : NumFactor Xo proj) (hc : F₁.Commute F₂) : NumFactor Xo proj where
  G := F₁.G × F₂.G
  m := tensorM F₁.m F₂.m
  one x := F₁.one x.1 * F₂.one x.2
  alg := F₁.alg.tensor F₂.alg
  rAct a n := lift₁ (F₁.rAct a n.1) * lift₂ (F₂.rAct a n.2)
  rAct_isRAct a := by
    have h₁ := F₁.rAct_isRAct a
    have h₂ := F₂.rAct_isRAct a
    exact {
      mul := fun k n => by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (lift₂ _) (lift₁ _), ← hc a n.1 k.2, Matrix.mul_assoc,
          ← Matrix.mul_assoc (lift₁ _), lift₁_mul, lift₂_mul, h₁.mul, h₂.mul, lift₁_sum, lift₂_sum,
          Finset.sum_mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
        rw [lift₁_smul, lift₂_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rfl
      left := fun x n => by
        have hL : (Lb (tensorM F₁.m F₂.m) x ⊗ₖ (1 : Matrix (Xo a) (Xo a) ℂ)) =
            lift₁ (Lb F₁.m x.1 ⊗ₖ (1 : Matrix (Xo a) (Xo a) ℂ)) * lift₂ (Lb F₂.m x.2 ⊗ₖ 1) := by
          rw [lift₁_mul_lift₂_kron, Lb_tensorM]
        rw [hL]
        calc lift₁ (F₁.rAct a n.1) * lift₂ (F₂.rAct a n.2) *
              (lift₁ (Lb F₁.m x.1 ⊗ₖ (1 : Matrix (Xo a) (Xo a) ℂ)) * lift₂ (Lb F₂.m x.2 ⊗ₖ 1))
            = lift₁ (F₁.rAct a n.1) * (lift₂ (F₂.rAct a n.2) * lift₁ (Lb F₁.m x.1 ⊗ₖ 1)) *
                lift₂ (Lb F₂.m x.2 ⊗ₖ 1) := by simp only [Matrix.mul_assoc]
          _ = lift₁ (F₁.rAct a n.1 * (Lb F₁.m x.1 ⊗ₖ 1)) * lift₂ (F₂.rAct a n.2 * (Lb F₂.m x.2 ⊗ₖ 1)) := by
              rw [← lift₁_kron_comm_lift₂, ← lift₁_mul, ← lift₂_mul]; simp only [Matrix.mul_assoc]
          _ = lift₁ ((Lb F₁.m x.1 ⊗ₖ 1) * F₁.rAct a n.1) * lift₂ ((Lb F₂.m x.2 ⊗ₖ 1) * F₂.rAct a n.2) := by
              rw [h₁.left, h₂.left]
          _ = lift₁ (Lb F₁.m x.1 ⊗ₖ (1 : Matrix (Xo a) (Xo a) ℂ)) * lift₂ (Lb F₂.m x.2 ⊗ₖ 1) *
                (lift₁ (F₁.rAct a n.1) * lift₂ (F₂.rAct a n.2)) := by
              rw [← lift₁_mul, ← lift₂_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (lift₁ (F₁.rAct a n.1)),
                ← lift₂_kron_comm_lift₁]
              simp only [Matrix.mul_assoc]
      unit := by
        have e : ∑ n : F₁.G × F₂.G, (F₁.one n.1 * F₂.one n.2) • (lift₁ (F₁.rAct a n.1) * lift₂ (F₂.rAct a n.2) :
            Matrix ((F₁.G × F₂.G) × Xo a) _ ℂ) =
            lift₁ (∑ n₁, F₁.one n₁ • F₁.rAct a n₁) * lift₂ (∑ n₂, F₂.one n₂ • F₂.rAct a n₂) := by
          rw [lift₁_sum, lift₂_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
          rw [lift₁_smul, lift₂_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        show ∑ n : F₁.G × F₂.G, (F₁.one n.1 * F₂.one n.2) • (lift₁ (F₁.rAct a n.1) * lift₂ (F₂.rAct a n.2)) = 1
        rw [e, h₁.unit, h₂.unit, lift₁_one, lift₂_one, Matrix.one_mul]
      adj := fun n => by
        have hcomm : (lift₁ (F₁.rAct a n.1)ᴴ : Matrix ((F₁.G × F₂.G) × Xo a) _ ℂ) * lift₂ (F₂.rAct a n.2)ᴴ =
            lift₂ (F₂.rAct a n.2)ᴴ * lift₁ (F₁.rAct a n.1)ᴴ := by
          have := congrArg Matrix.conjTranspose (hc a n.1 n.2)
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, lift₁_conjTranspose, lift₂_conjTranspose] at this
          exact this.symm
        show (lift₁ (F₁.rAct a n.1) * lift₂ (F₂.rAct a n.2))ᴴ =
          ∑ j : F₁.G × F₂.G, (F₁.alg.sR n.1 j.1 * F₂.alg.sR n.2 j.2) • (lift₁ (F₁.rAct a j.1) * lift₂ (F₂.rAct a j.2))
        rw [Matrix.conjTranspose_mul, lift₁_conjTranspose, lift₂_conjTranspose, ← hcomm, h₁.adj, h₂.adj,
          lift₁_sum, lift₂_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
        rw [lift₁_smul, lift₂_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] }
  proj_rAct a n := by
    rw [one_kron_eq_lift₁ (G₂ := F₂.G), Matrix.mul_assoc]
    conv_lhs => rw [← one_kron_eq_lift₁ (G₂ := F₂.G), one_kron_eq_lift₂ (G₁ := F₁.G), lift₂_mul,
      F₂.proj_rAct, ← lift₂_mul, ← one_kron_eq_lift₂ (G₁ := F₁.G), one_kron_eq_lift₁ (G₂ := F₂.G),
      ← Matrix.mul_assoc, lift₁_mul, F₁.proj_rAct, ← lift₁_mul]
    simp only [Matrix.mul_assoc]

end Factor

end SymPlGH.Paper.Section15Steps.NumberedCalculus
