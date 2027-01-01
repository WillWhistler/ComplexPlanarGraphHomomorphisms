module

public import SymPlGH.Decision.Compile.FMat
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Typed matrices represented by flat matrices

Theorem 42.2 (for the interval step one takes at each type a list of vectors of length its
dimension, and all other checks are equations, sign tests or linear membership tests on matrices):
the spaces of the interval calculation of Section 42 are spaces of matrices on finite types (colours of
physical legs, assignments of old letters, colours of names, and their products), while the sentence
of a certificate speaks about flat matrices. A numbering (`Num`) of a finite type is an equivalence
with `Fin n`; products are numbered row-major (`Num.prod`), as the flat Kronecker product reads its
entries. A typed matrix is represented by a flat matrix (`Rep`) when the flat matrix vanishes outside
its box and agrees with the typed one through the numberings. Products, Kronecker products,
identities, sums, scalar multiples and reassociation of the index products are represented by the
corresponding flat operations (`Rep.mul`, `Rep.kron`, `rep_one`, `Rep.add`, `Rep.smul`, `Rep.assocCols`,
`Rep.assoc_rows`), and a representation determines the typed matrix (`Rep.unique`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile Matrix Finset
open scoped Kronecker

/-- **A numbering** of a type: an equivalence with `Fin n`. -/
structure Num (X : Type) where
  /-- The size. -/
  n : ℕ
  /-- The numbering. -/
  e : X ≃ Fin n

namespace Num

variable {X Y Z W : Type}

/-- The flat index of an element. -/
def idx (a : Num X) (x : X) : ℕ := a.e x

/-- The index of every element under a numbering is below its size. -/
theorem idx_lt (a : Num X) (x : X) : a.idx x < a.n := (a.e x).isLt

/-- The numbering of `Fin n` by itself. -/
def fin (n : ℕ) : Num (Fin n) := ⟨n, Equiv.refl _⟩

/-- The numbering of a one-point type. -/
def unit : Num Unit := ⟨1, Equiv.ofUnique _ _⟩

/-- **The row-major numbering of a product.** -/
def prod (a : Num X) (b : Num Y) : Num (X × Y) := ⟨a.n * b.n, (a.e.prodCongr b.e).trans finProdFinEquiv⟩

/-- The standard numbering of `Fin n` numbers `x` by `x`. -/
@[simp] theorem idx_fin (n : ℕ) (x : Fin n) : (fin n).idx x = x := rfl

/-- The numbering of `Unit` numbers its element `0`. -/
@[simp] theorem idx_unit (x : Unit) : unit.idx x = 0 := by
  simp only [idx, unit]
  exact Fin.val_eq_zero _

/-- The product numbering is lexicographic: `(x, y)` gets `a.idx x · b.n + b.idx y`. -/
@[simp] theorem idx_prod (a : Num X) (b : Num Y) (x : X) (y : Y) :
    (a.prod b).idx (x, y) = a.idx x * b.n + b.idx y := by
  show ((finProdFinEquiv (a.e x, b.e y) : Fin _) : ℕ) = _
  rw [finProdFinEquiv_apply_val]
  simp only [idx]
  ring

/-- A numbering transported along an equivalence. -/
def ofEquiv (a : Num X) (f : Y ≃ X) : Num Y := ⟨a.n, f.trans a.e⟩

/-- The numbering pulled back along an equivalence numbers each point by its image. -/
@[simp] theorem idx_ofEquiv (a : Num X) (f : Y ≃ X) (y : Y) : (a.ofEquiv f).idx y = a.idx (f y) := rfl

/-- The numbering of a type with a unique element. -/
def uniq (X : Type) [Unique X] : Num X := unit.ofEquiv (Equiv.ofUnique _ _)

/-- The numbering of a one-point type sends the point to zero. -/
@[simp] theorem idx_uniq (X : Type) [Unique X] (x : X) : (uniq X).idx x = 0 := by
  simp [uniq]

/-- A sum over a numbered type is the sum over the numbers below its size. -/
theorem sum_eq (a : Num X) [Fintype X] (f : ℕ → ℂ) : ∑ x : X, f (a.idx x) = ∑ k ∈ range a.n, f k := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv a.e _ _ fun _ => rfl

/-- Every numbering is injective. -/
theorem idx_injective (a : Num X) : Function.Injective a.idx := fun _ _ h =>
  a.e.injective (Fin.ext h)

end Num

variable {X Y Z X' Y' : Type}

/-- **A typed matrix represented by a flat matrix**: the flat matrix vanishes outside the box of the
two sizes and agrees with the typed matrix through the numberings. -/
def Rep (a : Num X) (b : Num Y) (M : Matrix X Y ℂ) (F : FM) : Prop :=
  Boxed a.n b.n F ∧ ∀ x y, M x y = F (a.idx x) (b.idx y)

namespace Rep

variable {a : Num X} {b : Num Y} {c : Num Z} {a' : Num X'} {b' : Num Y'}

/-- A flat matrix representing a matrix is boxed at the sizes of the numberings. -/
theorem boxed {M : Matrix X Y ℂ} {F : FM} (h : Rep a b M F) : Boxed a.n b.n F := h.1

/-- A flat matrix representing `M` holds `M x y` at the numbers of `x` and `y`. -/
theorem apply {M : Matrix X Y ℂ} {F : FM} (h : Rep a b M F) (x : X) (y : Y) :
    M x y = F (a.idx x) (b.idx y) := h.2 x y

/-- A representation determines the typed matrix. -/
theorem unique {M N : Matrix X Y ℂ} {F : FM} (hM : Rep a b M F) (hN : Rep a b N F) : M = N := by
  ext x y; rw [hM.apply, hN.apply]

/-- A flat matrix boxed to the sizes and agreeing with a representing one also represents. -/
theorem of_eq {M : Matrix X Y ℂ} {F G : FM} (h : Rep a b M F) (e : F = G) : Rep a b M G := e ▸ h

/-- Representation respects equality of matrices. -/
theorem congr {M N : Matrix X Y ℂ} {F : FM} (h : Rep a b M F) (e : M = N) : Rep a b N F := e ▸ h

/-- The typed matrix read from a flat matrix boxed to the sizes. -/
def read (a : Num X) (b : Num Y) (F : FM) : Matrix X Y ℂ := fun x y => F (a.idx x) (b.idx y)

/-- Every boxed flat matrix represents the matrix it reads. -/
theorem rep_read {F : FM} (h : Boxed a.n b.n F) : Rep a b (read a b F) F := ⟨h, fun _ _ => rfl⟩

/-- **Products** are represented by flat products. -/
theorem mul [Fintype Y] {M : Matrix X Y ℂ} {N : Matrix Y Z ℂ} {F G : FM} (hM : Rep a b M F)
    (hN : Rep b c N G) : Rep a c (M * N) (fmul a.n b.n c.n F G) := by
  refine ⟨boxed_fmul _ _ _ _ _, fun x z => ?_⟩
  simp only [fmul, a.idx_lt, c.idx_lt, and_self, ite_true, Matrix.mul_apply, hM.apply, hN.apply]
  exact b.sum_eq (fun k => F (a.idx x) k * G k (c.idx z))

/-- **Kronecker products** are represented by flat Kronecker products. -/
theorem kron {M : Matrix X Y ℂ} {N : Matrix X' Y' ℂ} {F G : FM} (hM : Rep a b M F)
    (hN : Rep a' b' N G) : Rep (a.prod a') (b.prod b') (M ⊗ₖ N) (fkron a.n b.n a'.n b'.n F G) := by
  refine ⟨boxed_fkron _ _ _ _ _ _, fun ⟨x, x'⟩ ⟨y, y'⟩ => ?_⟩
  have hx := a.idx_lt x
  have hx' := a'.idx_lt x'
  have hy := b.idx_lt y
  have hy' := b'.idx_lt y'
  have h1 : a.idx x * a'.n + a'.idx x' < a.n * a'.n := by nlinarith
  have h2 : b.idx y * b'.n + b'.idx y' < b.n * b'.n := by nlinarith
  simp only [kroneckerMap_apply, Num.idx_prod, fkron, h1, h2, and_self, ite_true, hM.apply, hN.apply]
  congr 2
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hx', Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hy', Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx']
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy']

/-- Sums are represented by boxed sums. -/
theorem add {M N : Matrix X Y ℂ} {F G : FM} (hM : Rep a b M F) (hN : Rep a b N G) :
    Rep a b (M + N) (F + G) :=
  ⟨hM.boxed.add hN.boxed, fun x y => by simp [hM.apply, hN.apply]⟩

/-- Representation commutes with scalar multiplication. -/
theorem smul (t : ℂ) {M : Matrix X Y ℂ} {F : FM} (hM : Rep a b M F) : Rep a b (t • M) (t • F) :=
  ⟨hM.boxed.smul t, fun x y => by simp [hM.apply]⟩

/-- The zero flat matrix represents the zero matrix. -/
theorem zero : Rep a b (0 : Matrix X Y ℂ) 0 := ⟨boxed_zero _ _, fun _ _ => rfl⟩

/-- The negated flat matrix represents the negated matrix. -/
theorem neg {M : Matrix X Y ℂ} {F : FM} (hM : Rep a b M F) : Rep a b (-M) ((-1 : ℂ) • F) := by
  have := hM.smul (-1)
  simpa using this

/-- Reassociating the row product does not change the flat matrix. -/
theorem assoc_rows {X₁ X₂ X₃ : Type} {a₁ : Num X₁} {a₂ : Num X₂} {a₃ : Num X₃}
    {M : Matrix ((X₁ × X₂) × X₃) Y ℂ} {F : FM} (h : Rep ((a₁.prod a₂).prod a₃) b M F) :
    Rep (a₁.prod (a₂.prod a₃)) b (M.submatrix (Equiv.prodAssoc X₁ X₂ X₃).symm id) F := by
  refine ⟨h.boxed.mono (by simp [Num.prod, Nat.mul_assoc]) rfl, fun ⟨x₁, x₂, x₃⟩ y => ?_⟩
  rw [submatrix_apply, h.apply]
  congr 1
  simp only [Equiv.prodAssoc_symm_apply, Num.idx_prod]
  simp only [Num.prod]
  ring

/-- A numbering with the same flat indices and size gives the same representation. -/
theorem renum {a₂ : Num X} {b₂ : Num Y} {M : Matrix X Y ℂ} {F : FM} (h : Rep a b M F)
    (ha : a₂.n = a.n) (hb : b₂.n = b.n) (ha' : ∀ x, a₂.idx x = a.idx x) (hb' : ∀ y, b₂.idx y = b.idx y) :
    Rep a₂ b₂ M F :=
  ⟨h.boxed.mono ha.symm hb.symm, fun x y => by rw [ha', hb', h.apply]⟩

/-- **Reindexing** along equivalences that keep the flat indices. -/
theorem reindex {a₂ : Num X'} {b₂ : Num Y'} {M : Matrix X Y ℂ} {F : FM} (h : Rep a b M F)
    (σ : X' ≃ X) (τ : Y' ≃ Y) (ha : a₂.n = a.n) (hb : b₂.n = b.n)
    (ha' : ∀ x, a₂.idx x = a.idx (σ x)) (hb' : ∀ y, b₂.idx y = b.idx (τ y)) :
    Rep a₂ b₂ (M.submatrix σ τ) F :=
  ⟨h.boxed.mono ha.symm hb.symm, fun x y => by rw [submatrix_apply, ha', hb', h.apply]⟩

/-- Products through two numberings of the middle that agree along an equivalence. -/
theorem mul' {Y₂ : Type} [Fintype Y] [Fintype Y₂] {b₂ : Num Y₂} {M : Matrix X Y ℂ} {N : Matrix Y₂ Z ℂ}
    {F G : FM} (hM : Rep a b M F) (hN : Rep b₂ c N G) (σ : Y ≃ Y₂) (hn : b₂.n = b.n)
    (hi : ∀ y, b₂.idx (σ y) = b.idx y) : Rep a c (M * N.submatrix σ id) (fmul a.n b.n c.n F G) :=
  hM.mul (hN.reindex σ (Equiv.refl _) hn.symm rfl (fun y => (hi y).symm) fun _ => rfl)

end Rep

/-- The identity is represented by the flat identity. -/
theorem rep_one [DecidableEq X] (a : Num X) : Rep a a (1 : Matrix X X ℂ) (fid a.n) := by
  refine ⟨boxed_fid _, fun x y => ?_⟩
  simp only [Matrix.one_apply, fid, a.idx_lt, and_true]
  by_cases h : x = y
  · simp [h]
  · simp [h, a.idx_injective.ne h]

end SymPlGH.Decision.Even.Cert
