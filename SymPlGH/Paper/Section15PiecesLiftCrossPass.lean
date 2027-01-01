module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic

/-!
# Passages through products, and the maps they pass

A passage of a strand `Z` through a strand `A` is a matrix from `Z ⊗ A` to `A ⊗ Z`. Two passages through `A` and
through `B` give the passage through `A ⊗ B`, the first one followed by the second (`prodPass`); a map `f` from `A` to
`A′` is **passed** by passages `p` through `A` and `p′` through `A′` when `p′ (f ⊗ 1) = (1 ⊗ f) p` (`Passed`).

* `prodPass_apply`, `prodPass_assoc`, `prodPass_reindex_right`: the passage through a product, its regrouping;
* `Passed.mul_passed`, `Passed.reindex`, `Passed.one_kron_passed`, `Passed.kron_one_passed`: the passed maps are closed under composition,
  changes of coordinates and juxtaposition with identities.

Paper: Lemma 15.57 (the Yang–Baxter relations), Lemmas 15.71 and 15.75.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps.StrandPass

open Matrix
open scoped Kronecker

variable {Zt A B C A' B' A₁ A₁' : Type} [Fintype Zt] [DecidableEq Zt] [Fintype A] [DecidableEq A] [Fintype B]
  [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
  [Fintype A₁] [DecidableEq A₁] [Fintype A₁'] [DecidableEq A₁']

/-- **The passage through a product**: the passage through the first factor, then through the second. -/
def prodPass (p : Matrix (Zt × A) (A × Zt) ℂ) (q : Matrix (Zt × B) (B × Zt) ℂ) :
    Matrix (Zt × (A × B)) ((A × B) × Zt) ℂ :=
  (p ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc Zt A B).symm id *
    ((1 : Matrix A A ℂ) ⊗ₖ q).submatrix (Equiv.prodAssoc A Zt B) (Equiv.prodAssoc A B Zt)

/-- A passage read in other coordinates of the strand passed. -/
def reindexPass (e : A₁ ≃ A) (p : Matrix (Zt × A) (A × Zt) ℂ) : Matrix (Zt × A₁) (A₁ × Zt) ℂ :=
  p.submatrix (Prod.map id e) (Prod.map e id)

theorem prodPass_apply (p : Matrix (Zt × A) (A × Zt) ℂ) (q : Matrix (Zt × B) (B × Zt) ℂ) (z : Zt) (a : A) (b : B)
    (a' : A) (b' : B) (z' : Zt) :
    prodPass p q (z, a, b) ((a', b'), z') = ∑ z₁, p (z, a) (a', z₁) * q (z₁, b) (b', z') := by
  simp [prodPass, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem reindexPass_apply (e : A₁ ≃ A) (p : Matrix (Zt × A) (A × Zt) ℂ) (z : Zt) (a a' : A₁) (z' : Zt) :
    reindexPass e p (z, a) (a', z') = p (z, e a) (e a', z') := rfl

theorem reindexPass_trans (e : A₁ ≃ A₁') (e' : A₁' ≃ A) (p : Matrix (Zt × A) (A × Zt) ℂ) :
    reindexPass e (reindexPass e' p) = reindexPass (e.trans e') p := rfl

theorem reindexPass_refl (p : Matrix (Zt × A) (A × Zt) ℂ) : reindexPass (Equiv.refl A) p = p := by
  ext ⟨z, a⟩ ⟨a', z'⟩
  rfl

/-- **The passage through a product of three is regrouped.** -/
theorem prodPass_assoc (p : Matrix (Zt × A) (A × Zt) ℂ) (q : Matrix (Zt × B) (B × Zt) ℂ)
    (r : Matrix (Zt × C) (C × Zt) ℂ) :
    prodPass (prodPass p q) r = reindexPass (Equiv.prodAssoc A B C) (prodPass p (prodPass q r)) := by
  ext ⟨z, ⟨a, b⟩, c⟩ ⟨⟨⟨a', b'⟩, c'⟩, z'⟩
  rw [reindexPass_apply]
  simp only [Equiv.prodAssoc_apply, prodPass_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The regrouping read backwards. -/
theorem prodPass_assoc_symm (p : Matrix (Zt × A) (A × Zt) ℂ) (q : Matrix (Zt × B) (B × Zt) ℂ)
    (r : Matrix (Zt × C) (C × Zt) ℂ) :
    reindexPass (Equiv.prodAssoc A B C).symm (prodPass (prodPass p q) r) = prodPass p (prodPass q r) := by
  rw [prodPass_assoc, reindexPass_trans, Equiv.symm_trans_self, reindexPass_refl]

/-- The passage through a product, the second strand read in other coordinates. -/
theorem prodPass_reindex_right (p : Matrix (Zt × A) (A × Zt) ℂ) (e : A₁ ≃ B) (q : Matrix (Zt × B) (B × Zt) ℂ) :
    prodPass p (reindexPass e q) = reindexPass (Equiv.prodCongr (Equiv.refl A) e) (prodPass p q) := by
  ext ⟨z, a, b⟩ ⟨⟨a', b'⟩, z'⟩
  rw [reindexPass_apply]
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id, prodPass_apply, reindexPass_apply]

/-- **A map passed by two passages**: `p′ (f ⊗ 1) = (1 ⊗ f) p`, read on entries. -/
def Passed (p : Matrix (Zt × A) (A × Zt) ℂ) (p' : Matrix (Zt × A') (A' × Zt) ℂ) (f : Matrix A' A ℂ) : Prop :=
  ∀ z a' a z', ∑ a₁, p' (z, a') (a₁, z') * f a₁ a = ∑ a₁, f a' a₁ * p (z, a₁) (a, z')

/-- **A passed map, as matrices**: `p′ (f ⊗ 1) = (1 ⊗ f) p`. -/
theorem passed_iff (p : Matrix (Zt × A) (A × Zt) ℂ) (p' : Matrix (Zt × A') (A' × Zt) ℂ) (f : Matrix A' A ℂ) :
    Passed p p' f ↔ p' * (f ⊗ₖ (1 : Matrix Zt Zt ℂ)) = ((1 : Matrix Zt Zt ℂ) ⊗ₖ f) * p := by
  constructor
  · intro h
    ext ⟨z, a'⟩ ⟨a, z'⟩
    have := h z a' a z'
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
      mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq'] using this
  · intro h z a' a z'
    have := congrFun (congrFun h (z, a')) (a, z')
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
      mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq'] using this

namespace Passed

variable {A'' : Type} [Fintype A''] [DecidableEq A'']

theorem passed_one (p : Matrix (Zt × A) (A × Zt) ℂ) : Passed p p 1 := by
  rw [passed_iff, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

/-- **Composites of passed maps are passed.** -/
theorem mul_passed {p : Matrix (Zt × A) (A × Zt) ℂ} {p' : Matrix (Zt × A') (A' × Zt) ℂ}
    {p'' : Matrix (Zt × A'') (A'' × Zt) ℂ} {f : Matrix A' A ℂ} {g : Matrix A'' A' ℂ} (hf : Passed p p' f)
    (hg : Passed p' p'' g) : Passed p p'' (g * f) := by
  rw [passed_iff] at hf hg ⊢
  have e1 : (g * f) ⊗ₖ (1 : Matrix Zt Zt ℂ) = (g ⊗ₖ (1 : Matrix Zt Zt ℂ)) * (f ⊗ₖ (1 : Matrix Zt Zt ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have e2 : (1 : Matrix Zt Zt ℂ) ⊗ₖ (g * f) = ((1 : Matrix Zt Zt ℂ) ⊗ₖ g) * ((1 : Matrix Zt Zt ℂ) ⊗ₖ f) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [e1, e2, ← Matrix.mul_assoc, hg, Matrix.mul_assoc, hf, Matrix.mul_assoc]

/-- **Passed maps read in other coordinates are passed.** -/
theorem reindex {p : Matrix (Zt × A) (A × Zt) ℂ} {p' : Matrix (Zt × A') (A' × Zt) ℂ} {f : Matrix A' A ℂ}
    (hf : Passed p p' f) (e : A₁ ≃ A) (e' : A₁' ≃ A') :
    Passed (reindexPass e p) (reindexPass e' p') (f.submatrix e' e) := by
  intro z a' a z'
  simp only [reindexPass_apply, Matrix.submatrix_apply]
  rw [Fintype.sum_equiv e' (fun a₁ => p' (z, e' a') (e' a₁, z') * f (e' a₁) (e a))
      (fun a₁ => p' (z, e' a') (a₁, z') * f a₁ (e a)) (fun _ => rfl),
    Fintype.sum_equiv e (fun a₁ => f (e' a') (e a₁) * p (z, e a₁) (e a, z'))
      (fun a₁ => f (e' a') a₁ * p (z, a₁) (e a, z')) (fun _ => rfl)]
  exact hf z (e' a') (e a) z'

/-- **A passed map beside an identity on the left is passed** by the passages through the products. -/
theorem one_kron_passed (p : Matrix (Zt × A) (A × Zt) ℂ) {q : Matrix (Zt × B) (B × Zt) ℂ} {q' : Matrix (Zt × B') (B' × Zt) ℂ}
    {g : Matrix B' B ℂ} (hg : Passed q q' g) :
    Passed (prodPass p q) (prodPass p q') ((1 : Matrix A A ℂ) ⊗ₖ g) := by
  intro z x' x z'
  obtain ⟨a', b'⟩ := x'
  obtain ⟨a, b⟩ := x
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, prodPass_apply, ite_mul, mul_ite,
    one_mul, zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have l : ∀ y, (∑ z₁, p (z, a') (a, z₁) * q' (z₁, b') (y, z')) * g y b =
      ∑ z₁, p (z, a') (a, z₁) * (q' (z₁, b') (y, z') * g y b) := fun y => by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have r : ∀ y, g b' y * ∑ z₁, p (z, a') (a, z₁) * q (z₁, y) (b, z') =
      ∑ z₁, p (z, a') (a, z₁) * (g b' y * q (z₁, y) (b, z')) := fun y => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [l, r]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun y z₁ => p (z, a') (a, z₁) * (g b' y * q (z₁, y) (b, z')))]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, hg z₁ b' b z']

/-- **A passed map beside an identity on the right is passed** by the passages through the products. -/
theorem kron_one_passed {p : Matrix (Zt × A) (A × Zt) ℂ} {p' : Matrix (Zt × A') (A' × Zt) ℂ} {f : Matrix A' A ℂ}
    (hf : Passed p p' f) (q : Matrix (Zt × B) (B × Zt) ℂ) :
    Passed (prodPass p q) (prodPass p' q) (f ⊗ₖ (1 : Matrix B B ℂ)) := by
  intro z x' x z'
  obtain ⟨a', b'⟩ := x'
  obtain ⟨a, b⟩ := x
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, prodPass_apply, ite_mul, mul_ite,
    mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have l : ∀ x, (∑ z₁, p' (z, a') (x, z₁) * q (z₁, b') (b, z')) * f x a =
      ∑ z₁, p' (z, a') (x, z₁) * f x a * q (z₁, b') (b, z') := fun x => by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have r : ∀ x, f a' x * ∑ z₁, p (z, x) (a, z₁) * q (z₁, b') (b, z') =
      ∑ z₁, f a' x * p (z, x) (a, z₁) * q (z₁, b') (b, z') := fun x => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [l, r]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x z₁ => f a' x * p (z, x) (a, z₁) * q (z₁, b') (b, z'))]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, hf z a' a z₁]

end Passed

/-! ### Passages of products through a strand -/

section ZPass

variable {Y D B₁ : Type} [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D] [Fintype B₁] [DecidableEq B₁]

/-- **The passage of a product through a strand**: the first factor passes it, then the second. -/
def zPass (p : Matrix (A × Y) (Y × A) ℂ) (q : Matrix (B × Y) (Y × B) ℂ) : Matrix ((A × B) × Y) (Y × (A × B)) ℂ :=
  ((1 : Matrix A A ℂ) ⊗ₖ q).submatrix (Equiv.prodAssoc A B Y) id *
    (p ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc A Y B).symm (Equiv.prodAssoc Y A B).symm

/-- A passage through a strand, the passing strand read in other coordinates. -/
def reindexZ (e : A₁ ≃ A) (p : Matrix (A × Y) (Y × A) ℂ) : Matrix (A₁ × Y) (Y × A₁) ℂ :=
  p.submatrix (Prod.map e id) (Prod.map id e)

theorem zPass_apply (p : Matrix (A × Y) (Y × A) ℂ) (q : Matrix (B × Y) (Y × B) ℂ) (a : A) (b : B) (y y' : Y)
    (a' : A) (b' : B) :
    zPass p q ((a, b), y) (y', (a', b')) = ∑ y₁, q (b, y) (y₁, b') * p (a, y₁) (y', a') := by
  simp [zPass, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem reindexZ_apply (e : A₁ ≃ A) (p : Matrix (A × Y) (Y × A) ℂ) (a : A₁) (y y' : Y) (a' : A₁) :
    reindexZ e p (a, y) (y', a') = p (e a, y) (y', e a') := rfl

theorem reindexZ_trans (e : A₁ ≃ A₁') (e' : A₁' ≃ A) (p : Matrix (A × Y) (Y × A) ℂ) :
    reindexZ e (reindexZ e' p) = reindexZ (e.trans e') p := rfl

/-- **The passage of a product of three through a strand is regrouped.** -/
theorem zPass_assoc (p : Matrix (A × Y) (Y × A) ℂ) (q : Matrix (B × Y) (Y × B) ℂ) (r : Matrix (C × Y) (Y × C) ℂ) :
    zPass (zPass p q) r = reindexZ (Equiv.prodAssoc A B C) (zPass p (zPass q r)) := by
  ext ⟨⟨⟨a, b⟩, c⟩, y⟩ ⟨y', ⟨⟨a', b'⟩, c'⟩⟩
  rw [reindexZ_apply]
  simp only [Equiv.prodAssoc_apply, zPass_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem zPass_reindex_right (p : Matrix (A × Y) (Y × A) ℂ) (e : B₁ ≃ B) (q : Matrix (B × Y) (Y × B) ℂ) :
    zPass p (reindexZ e q) = reindexZ (Equiv.prodCongr (Equiv.refl A) e) (zPass p q) := by
  ext ⟨⟨a, b⟩, y⟩ ⟨y', ⟨a', b'⟩⟩
  rw [reindexZ_apply]
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id, zPass_apply, reindexZ_apply]

theorem zPass_reindex_left (e : A₁ ≃ A) (p : Matrix (A × Y) (Y × A) ℂ) (q : Matrix (B × Y) (Y × B) ℂ) :
    zPass (reindexZ e p) q = reindexZ (Equiv.prodCongr e (Equiv.refl B)) (zPass p q) := by
  ext ⟨⟨a, b⟩, y⟩ ⟨y', ⟨a', b'⟩⟩
  rw [reindexZ_apply]
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id, zPass_apply, reindexZ_apply]

/-- A passage through a product, the passing strand read in other coordinates. -/
theorem prodPass_reindexZ (e : A₁ ≃ A) (p : Matrix (A × C) (C × A) ℂ) (q : Matrix (A × D) (D × A) ℂ) :
    prodPass (reindexZ e p) (reindexZ e q) = reindexZ e (prodPass p q) := by
  ext ⟨a, c, d⟩ ⟨⟨c', d'⟩, a'⟩
  rw [reindexZ_apply]
  simp only [Prod.map_apply, id, prodPass_apply, reindexZ_apply]
  exact (Fintype.sum_equiv e _ _ fun _ => rfl)

/-- **The interchange of passages**: a product passing a product, strand by strand in either order. -/
theorem prodPass_zPass (p₁ : Matrix (A × C) (C × A) ℂ) (q₁ : Matrix (B × C) (C × B) ℂ)
    (p₂ : Matrix (A × D) (D × A) ℂ) (q₂ : Matrix (B × D) (D × B) ℂ) :
    prodPass (zPass p₁ q₁) (zPass p₂ q₂) = zPass (prodPass p₁ p₂) (prodPass q₁ q₂) := by
  ext ⟨⟨a, b⟩, c, d⟩ ⟨⟨c', d'⟩, ⟨a', b'⟩⟩
  simp only [prodPass_apply, zPass_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => enter [2, a₁, 2, b₁]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a₁]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, c₁, 2, a₁]; rw [Finset.sum_comm]
  conv_lhs => enter [2, c₁]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem one_submatrix_mul {X X' W : Type} [Fintype X] [DecidableEq X] (e : X' → X) (N : Matrix X W ℂ) :
    (1 : Matrix X X ℂ).submatrix e id * N = N.submatrix e id := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem mul_one_submatrix {X X' W : Type} [Fintype X] [DecidableEq X] (e : X' → X) (N : Matrix W X ℂ) :
    N * (1 : Matrix X X ℂ).submatrix id e = N.submatrix id e := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- **A product passed back after passing is undone**, when its factors are. -/
theorem zPass_mul_prodPass {p : Matrix (A × Zt) (Zt × A) ℂ} {p' : Matrix (Zt × A) (A × Zt) ℂ}
    {q : Matrix (B × Zt) (Zt × B) ℂ} {q' : Matrix (Zt × B) (B × Zt) ℂ} (hp : p * p' = 1) (hq : q * q' = 1) :
    zPass p q * prodPass p' q' = 1 := by
  unfold zPass prodPass
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((p ⊗ₖ (1 : Matrix B B ℂ)).submatrix _ _), Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, hp, Matrix.one_mul, Matrix.one_kronecker_one, one_submatrix_mul,
    Matrix.submatrix_submatrix]
  have e : (⇑(Equiv.prodAssoc A Zt B) ∘ ⇑(Equiv.prodAssoc A Zt B).symm) = id := by
    funext x; simp
  rw [e, Function.comp_id, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, ← Matrix.mul_kronecker_mul, hq,
    Matrix.one_mul, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- **A product passing after being passed back is undone**, when its factors are. -/
theorem prodPass_mul_zPass {p : Matrix (A × Zt) (Zt × A) ℂ} {p' : Matrix (Zt × A) (A × Zt) ℂ}
    {q : Matrix (B × Zt) (Zt × B) ℂ} {q' : Matrix (Zt × B) (B × Zt) ℂ} (hp : p' * p = 1) (hq : q' * q = 1) :
    prodPass p' q' * zPass p q = 1 := by
  unfold zPass prodPass
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (((1 : Matrix A A ℂ) ⊗ₖ q').submatrix _ _), Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, hq, Matrix.one_mul, Matrix.one_kronecker_one, one_submatrix_mul,
    Matrix.submatrix_submatrix, Equiv.symm_comp_self, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    ← Matrix.mul_kronecker_mul, hp, Matrix.one_mul, Matrix.one_kronecker_one, Function.comp_id,
    Matrix.submatrix_one_equiv]

end ZPass

end SymPlGH.Paper.Section15Steps.StrandPass
