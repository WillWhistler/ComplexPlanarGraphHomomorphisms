module

public import SymPlGH.Decision.Compile.ListMat
public import SymPlGH.Literature.CompactOpeningDagger

/-!
# Flat readings of categories of words over a reference

Section 43: the checks run on finite Hilbert bimodules over a finite-dimensional
algebra `K`, with the balanced product, and equalities of actual matrices are checked in these
conventions. A *flat reading* (`FlatCat`) of a monoidal dagger category assigns to every object a
letter list (`ol`), the unit being the one-letter list of the unit code `u`, and to every map a
flat matrix (`read`) between the sizes of these lists, so that

* composition and adjoints become products and conjugate transposes;
* identities become the flat matrices `fP` of their letter lists (the products of the balancing
  projections at the joins; identities when `K = ℂ`);
* tensor products become Kronecker products cut down by `fP` on either side;
* the associator becomes `fP` (the permutation of the coordinates is invisible in row-major
  order) and the unitors become the actions of the reference on the first and last letter
  (`fActL`, `fActR`) cut down by `fP`;
* a flat matrix is a reading exactly when `fP` fixes it on both sides and it intertwines the
  actions of the reference on the first and on the last letter (`exists_read`).

The category of matrices on words (`K = ℂ`, one coordinate at the unit) and the balanced word
category over a reference are flat readings.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile

universe u v

/-- The flat matrix `K ⊗ l → l` of a left action from the flat actions `L i` of the basis
elements: the entry at row `m` and column `(i, p)` (row-major) is `L i m p`. -/
def fActL (k n : ℕ) (L : ℕ → FM) : FM := fun m j =>
  if m < n ∧ j < k * n then L (j / n) m (j % n) else 0

/-- The flat matrix `l ⊗ K → l` of a right action from the flat actions `R i`: the entry at row
`m` and column `(p, i)` (row-major) is `R i m p`. -/
def fActR (k n : ℕ) (R : ℕ → FM) : FM := fun m j =>
  if m < n ∧ j < n * k then R (j % k) m (j / k) else 0

/-- The flat left action matrix `fActL k n L` is boxed at `n × kn`. -/
theorem boxed_fActL (k n : ℕ) (L : ℕ → FM) : Boxed n (k * n) (fActL k n L) := fun i j h => by
  simp [fActL, h]

/-- The flat right action matrix `fActR k n R` is boxed at `n × nk`. -/
theorem boxed_fActR (k n : ℕ) (R : ℕ → FM) : Boxed n (n * k) (fActR k n R) := fun i j h => by
  simp [fActR, h]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]

/-- **A flat reading** of a monoidal dagger category (Section 43). -/
structure FlatCat (d : MonoidalDagger C) where
  /-- The sizes of the letter codes. -/
  dim : ℕ → ℕ
  /-- The code of the unit. -/
  u : ℕ
  /-- The letter list of an object. -/
  ol : C → List ℕ
  ol_tensor : ∀ X Y : C, ol (X ⊗ Y) = ol X ++ ol Y
  ol_unit : ol (𝟙_ C) = [u]
  /-- The flat projection of a letter list. -/
  fP : List ℕ → FM
  /-- The flat action of the `i`-th basis element of the reference on the first letter of a
  list (`lact`) and on its last letter (`ract`). -/
  lact : List ℕ → ℕ → FM
  ract : List ℕ → ℕ → FM
  /-- The reading. -/
  read : ∀ {X Y : C}, (X ⟶ Y) →ₗ[ℂ] FM
  read_injective : ∀ {X Y : C}, Function.Injective (read (X := X) (Y := Y))
  boxed : ∀ {X Y : C} (f : X ⟶ Y), BoxL dim (ol X) (ol Y) (read f)
  read_id : ∀ X : C, read (𝟙 X) = fP (ol X)
  read_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    read (f ≫ g) = mL dim (ol X) (ol Y) (ol Z) (read g) (read f)
  read_tensor : ∀ {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y'),
    read (f ⊗ₘ g) = mL dim (ol X ++ ol X') (ol Y ++ ol Y') (ol Y ++ ol Y') (fP (ol Y ++ ol Y'))
      (kL dim (ol X) (ol Y) (ol X') (ol Y') (read f) (read g))
  read_tensor' : ∀ {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y'),
    read (f ⊗ₘ g) = mL dim (ol X ++ ol X') (ol X ++ ol X') (ol Y ++ ol Y')
      (kL dim (ol X) (ol Y) (ol X') (ol Y') (read f) (read g)) (fP (ol X ++ ol X'))
  read_adjoint : ∀ {X Y : C} (f : X ⟶ Y), read (d.adjoint f) = aL dim (ol X) (ol Y) (read f)
  read_assoc : ∀ X Y Z : C, read (α_ X Y Z).hom = fP (ol X ++ (ol Y ++ ol Z))
  read_leftUnitor : ∀ X : C, read (λ_ X).hom =
    mL dim (u :: ol X) (u :: ol X) (ol X)
      (fActL (dim u) (szL dim (ol X)) fun i => mL dim (ol X) (ol X) (ol X) (lact (ol X) i) (fP (ol X)))
      (fP (u :: ol X))
  read_rightUnitor : ∀ X : C, read (ρ_ X).hom =
    mL dim (ol X ++ [u]) (ol X ++ [u]) (ol X)
      (fActR (dim u) (szL dim (ol X)) fun i => mL dim (ol X) (ol X) (ol X) (ract (ol X) i) (fP (ol X)))
      (fP (ol X ++ [u]))
  /-- Readings intertwine the actions of the reference on the first and on the last letter. -/
  read_lact : ∀ {X Y : C} (f : X ⟶ Y), ∀ i < dim u,
    mL dim (ol X) (ol X) (ol Y) (read f) (lact (ol X) i) = mL dim (ol X) (ol Y) (ol Y) (lact (ol Y) i) (read f)
  read_ract : ∀ {X Y : C} (f : X ⟶ Y), ∀ i < dim u,
    mL dim (ol X) (ol X) (ol Y) (read f) (ract (ol X) i) = mL dim (ol X) (ol Y) (ol Y) (ract (ol Y) i) (read f)
  /-- The flat matrices fixed by the projections and intertwining the end actions are
  readings. -/
  exists_read : ∀ {X Y : C} (M : FM), BoxL dim (ol X) (ol Y) M →
    mL dim (ol X) (ol Y) (ol Y) (fP (ol Y)) M = M → mL dim (ol X) (ol X) (ol Y) M (fP (ol X)) = M →
    (∀ i < dim u, mL dim (ol X) (ol X) (ol Y) M (lact (ol X) i) =
      mL dim (ol X) (ol Y) (ol Y) (lact (ol Y) i) M) →
    (∀ i < dim u, mL dim (ol X) (ol X) (ol Y) M (ract (ol X) i) =
      mL dim (ol X) (ol Y) (ol Y) (ract (ol Y) i) M) → ∃ f : X ⟶ Y, read f = M

namespace FlatCat

variable {d : MonoidalDagger C} (r : FlatCat d)

/-- The size of an object. -/
abbrev osz (X : C) : ℕ := szL r.dim (r.ol X)

/-- Multiplying the reading of a map on the left by the projection of its target gives the reading. -/
theorem read_mul_id {X Y : C} (f : X ⟶ Y) :
    mL r.dim (r.ol X) (r.ol Y) (r.ol Y) (r.fP (r.ol Y)) (r.read f) = r.read f := by
  rw [← r.read_id, ← r.read_comp, Category.comp_id]

/-- Multiplying the reading of a map on the right by the projection of its source gives the
    reading. -/
theorem read_id_mul {X Y : C} (f : X ⟶ Y) :
    mL r.dim (r.ol X) (r.ol X) (r.ol Y) (r.read f) (r.fP (r.ol X)) = r.read f := by
  rw [← r.read_id, ← r.read_comp, Category.id_comp]

/-- The projection of an object is boxed at the size of its letter list. -/
theorem boxed_fP (X : C) : BoxL r.dim (r.ol X) (r.ol X) (r.fP (r.ol X)) := by
  rw [← r.read_id]; exact r.boxed _

/-- The reading of `X ◁ g` is the projection of the target times the identity of `X` Kronecker the
    reading of `g`. -/
theorem read_whiskerLeft (X : C) {Y Z : C} (g : Y ⟶ Z) :
    r.read (X ◁ g) = mL r.dim (r.ol X ++ r.ol Y) (r.ol X ++ r.ol Z) (r.ol X ++ r.ol Z)
      (r.fP (r.ol X ++ r.ol Z)) (kL r.dim (r.ol X) (r.ol X) (r.ol Y) (r.ol Z) (r.fP (r.ol X)) (r.read g)) := by
  rw [← MonoidalCategory.id_tensorHom, r.read_tensor, r.read_id]

/-- The reading of `f ▷ Z` is the projection of the target times the reading of `f` Kronecker the
    identity of `Z`. -/
theorem read_whiskerRight {X Y : C} (f : X ⟶ Y) (Z : C) :
    r.read (f ▷ Z) = mL r.dim (r.ol X ++ r.ol Z) (r.ol Y ++ r.ol Z) (r.ol Y ++ r.ol Z)
      (r.fP (r.ol Y ++ r.ol Z)) (kL r.dim (r.ol X) (r.ol Y) (r.ol Z) (r.ol Z) (r.read f) (r.fP (r.ol Z))) := by
  rw [← MonoidalCategory.tensorHom_id, r.read_tensor, r.read_id]

/-- The reading of maps is additive. -/
theorem read_add {X Y : C} (f g : X ⟶ Y) : r.read (f + g) = r.read f + r.read g := map_add _ _ _

/-- The reading of maps commutes with scalar multiplication. -/
theorem read_smul {X Y : C} (c : ℂ) (f : X ⟶ Y) : r.read (c • f) = c • r.read f := map_smul _ _ _

/-- The reading of zero is zero. -/
theorem read_zero {X Y : C} : r.read (0 : X ⟶ Y) = 0 := map_zero _

/-- The reading of maps commutes with finite sums. -/
theorem read_sum {X Y : C} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    r.read (∑ t ∈ s, f t) = ∑ t ∈ s, r.read (f t) := map_sum _ _ _

end FlatCat

end SymPlGH.Decision.Compile.Bal
