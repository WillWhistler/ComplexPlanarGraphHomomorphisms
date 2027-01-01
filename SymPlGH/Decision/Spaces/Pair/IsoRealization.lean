module

public import SymPlGH.Decision.Spaces.Pair.Realization

/-!
# Realizations with coisometric tensorators

See Section 43: finite Hilbert bimodules over a finite-dimensional algebra `K`, with the
balanced product as the range of the balancing projection. A realization of words by matrices
whose tensorators `μ X Y` are coisometries onto the coordinates of the balanced product
(`IsoRealization`): `μ * μᴴ = 1`, and `μᴴ * μ` is the balancing projection. The unit is realized
on `K` itself, of any dimension, and the unitors are the two actions. Every `WordRealization` is
one (`WordRealization.toIso`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words
open scoped Matrix Kronecker

universe u v

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]

/-- **A realization of words by matrices, monoidal up to coisometric tensorators.**
`WordRealization` is the case `dim .empty = 1`, `μ` unitary, unit matrices `leftUnitMat`. -/
structure IsoRealization (dK : MonoidalDagger K) {L : Type} (V : L → K) where
  dim : Word L → ℕ
  map : ∀ {X Y : Word L}, (real V X ⟶ real V Y) →ₗ[ℂ] Matrix (Fin (dim Y)) (Fin (dim X)) ℂ
  injective : ∀ {X Y : Word L}, Function.Injective (map (X := X) (Y := Y))
  map_id : ∀ X : Word L, map (𝟙 (real V X)) = 1
  map_comp : ∀ {X Y Z : Word L} (f : real V X ⟶ real V Y) (g : real V Y ⟶ real V Z),
    map (f ≫ g) = map g * map f
  map_adjoint : ∀ {X Y : Word L} (f : real V X ⟶ real V Y), map (dK.adjoint f) = (map f)ᴴ
  μ : ∀ X Y : Word L, Matrix (Fin (dim (.tensor X Y))) (Fin (dim X) × Fin (dim Y)) ℂ
  μ_coiso : ∀ X Y : Word L, μ X Y * (μ X Y)ᴴ = 1
  map_tensor : ∀ {X Y X' Y' : Word L} (f : real V X ⟶ real V Y) (g : real V X' ⟶ real V Y'),
    map (X := .tensor X X') (Y := .tensor Y Y') (f ⊗ₘ g) =
      μ Y Y' * (map f ⊗ₖ map g) * (μ X X')ᴴ
  map_associator : ∀ X Y Z : Word L,
    map (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
        (α_ (real V X) (real V Y) (real V Z)).hom =
      μ X (.tensor Y Z) * ((1 : Matrix (Fin (dim X)) (Fin (dim X)) ℂ) ⊗ₖ μ Y Z) * assocMat (dim X) (dim Y) (dim Z) *
        ((μ X Y)ᴴ ⊗ₖ (1 : Matrix (Fin (dim Z)) (Fin (dim Z)) ℂ)) * (μ (.tensor X Y) Z)ᴴ
  /-- The left action `K X → X` in coordinates. -/
  act_l : ∀ X : Word L, Matrix (Fin (dim X)) (Fin (dim .empty) × Fin (dim X)) ℂ
  act_r : ∀ X : Word L, Matrix (Fin (dim X)) (Fin (dim X) × Fin (dim .empty)) ℂ
  map_leftUnitor : ∀ X : Word L,
    map (X := .tensor .empty X) (Y := X) (λ_ (real V X)).hom = act_l X * (μ .empty X)ᴴ
  map_rightUnitor : ∀ X : Word L,
    map (X := .tensor X .empty) (Y := X) (ρ_ (real V X)).hom = act_r X * (μ X .empty)ᴴ

/-- Every `WordRealization` is an `IsoRealization`. -/
def WordRealization.toIso {dK : MonoidalDagger K} {L : Type} {V : L → K}
    (R : WordRealization dK V) : IsoRealization dK V where
  dim := R.dim
  map := R.map
  injective := @fun _ _ => R.injective
  map_id := R.map_id
  map_comp := R.map_comp
  map_adjoint := R.map_adjoint
  μ := R.μ
  μ_coiso X Y := (R.μ_unitary X Y).1
  map_tensor := R.map_tensor
  map_associator := R.map_associator
  act_l X := leftUnitMat (R.dim .empty) (R.dim X)
  act_r X := rightUnitMat (R.dim X) (R.dim .empty)
  map_leftUnitor := R.map_leftUnitor
  map_rightUnitor := R.map_rightUnitor

/-- **A realization with coisometric tensorators on typed coordinates**: as `IsoRealization`, with
a finite type of coordinates for each word and the reassociation as a permutation matrix. -/
structure TypedIsoRealization (dK : MonoidalDagger K) {L : Type} (V : L → K) where
  ι : Word L → Type
  [fin : ∀ X, Fintype (ι X)]
  [dec : ∀ X, DecidableEq (ι X)]
  map : ∀ {X Y : Word L}, (real V X ⟶ real V Y) →ₗ[ℂ] Matrix (ι Y) (ι X) ℂ
  injective : ∀ {X Y : Word L}, Function.Injective (map (X := X) (Y := Y))
  map_id : ∀ X : Word L, map (𝟙 (real V X)) = 1
  map_comp : ∀ {X Y Z : Word L} (f : real V X ⟶ real V Y) (g : real V Y ⟶ real V Z),
    map (f ≫ g) = map g * map f
  map_adjoint : ∀ {X Y : Word L} (f : real V X ⟶ real V Y), map (dK.adjoint f) = (map f)ᴴ
  μ : ∀ X Y : Word L, Matrix (ι (.tensor X Y)) (ι X × ι Y) ℂ
  μ_coiso : ∀ X Y : Word L, μ X Y * (μ X Y)ᴴ = 1
  map_tensor : ∀ {X Y X' Y' : Word L} (f : real V X ⟶ real V Y) (g : real V X' ⟶ real V Y'),
    map (X := .tensor X X') (Y := .tensor Y Y') (f ⊗ₘ g) =
      μ Y Y' * (map f ⊗ₖ map g) * (μ X X')ᴴ
  map_associator : ∀ X Y Z : Word L,
    map (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
        (α_ (real V X) (real V Y) (real V Z)).hom =
      μ X (.tensor Y Z) * ((1 : Matrix (ι X) (ι X) ℂ) ⊗ₖ μ Y Z) *
        (1 : Matrix (ι X × (ι Y × ι Z)) (ι X × (ι Y × ι Z)) ℂ).submatrix id
          (Equiv.prodAssoc (ι X) (ι Y) (ι Z)) *
        ((μ X Y)ᴴ ⊗ₖ (1 : Matrix (ι Z) (ι Z) ℂ)) * (μ (.tensor X Y) Z)ᴴ
  act_l : ∀ X : Word L, Matrix (ι X) (ι .empty × ι X) ℂ
  act_r : ∀ X : Word L, Matrix (ι X) (ι X × ι .empty) ℂ
  map_leftUnitor : ∀ X : Word L,
    map (X := .tensor .empty X) (Y := X) (λ_ (real V X)).hom = act_l X * (μ .empty X)ᴴ
  map_rightUnitor : ∀ X : Word L,
    map (X := .tensor X .empty) (Y := X) (ρ_ (real V X)).hom = act_r X * (μ X .empty)ᴴ

attribute [instance] TypedIsoRealization.fin TypedIsoRealization.dec

namespace TypedIsoRealization

variable {dK : MonoidalDagger K} {L : Type} {V : L → K} (R : TypedIsoRealization dK V)

/-- The numbering of the coordinates of a word. -/
def num (X : Word L) : Fin (Fintype.card (R.ι X)) ≃ R.ι X := (Fintype.equivFin (R.ι X)).symm

/-- The Kronecker product of reindexed matrices is the reindexed Kronecker product. -/
theorem iso_kron_submatrix {a a' b b' c c' d d' : Type*} (A : Matrix a b ℂ) (B : Matrix c d ℂ)
    (r : a' → a) (s : b' → b) (r' : c' → c) (s' : d' → d) :
    A.submatrix r s ⊗ₖ B.submatrix r' s' = (A ⊗ₖ B).submatrix (Prod.map r r') (Prod.map s s') :=
  rfl

/-- Reindexing the associativity matrix by equivalences gives the associativity matrix. -/
theorem iso_assoc_submatrix {a b c a' b' c' : Type*} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq a'] [DecidableEq b']
    [DecidableEq c'] (ea : a' ≃ a) (eb : b' ≃ b) (ec : c' ≃ c) :
    ((1 : Matrix (a × (b × c)) (a × (b × c)) ℂ).submatrix id (Equiv.prodAssoc a b c)).submatrix
        (Prod.map ea (Prod.map eb ec)) (Prod.map (Prod.map ea eb) ec) =
      (1 : Matrix (a' × (b' × c')) (a' × (b' × c')) ℂ).submatrix id (Equiv.prodAssoc a' b' c') := by
  ext ⟨x, y, z⟩ ⟨⟨x', y'⟩, z'⟩
  simp [Matrix.one_apply, Prod.ext_iff]

/-- Reindexing of matrices along two equivalences, as a linear map. -/
def subLin {a b a' b' : Type*} (r : a' ≃ a) (c : b' ≃ b) : Matrix a b ℂ →ₗ[ℂ] Matrix a' b' ℂ where
  toFun A := A.submatrix r c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Reindexing commutes with products through an equivalence in the middle. -/
theorem iso_sub_mul {a b c a' b' c' : Type*} [Fintype b] [Fintype b'] (A : Matrix a b ℂ)
    (B : Matrix b c ℂ) (r : a' → a) (f : b' ≃ b) (t : c' → c) :
    A.submatrix r f * B.submatrix f t = (A * B).submatrix r t :=
  Matrix.submatrix_mul_equiv A B r f t

/-- The tensorators in numbered coordinates. -/
def μN (X Y : Word L) :
    Matrix (Fin (Fintype.card (R.ι (.tensor X Y)))) (Fin (Fintype.card (R.ι X)) ×
      Fin (Fintype.card (R.ι Y))) ℂ :=
  (R.μ X Y).submatrix (R.num _) ((R.num X).prodCongr (R.num Y))

/-- The matrices in numbered coordinates. -/
def mapN {X Y : Word L} (f : real V X ⟶ real V Y) :
    Matrix (Fin (Fintype.card (R.ι Y))) (Fin (Fintype.card (R.ι X))) ℂ :=
  (R.map f).submatrix (R.num Y) (R.num X)

/-- The numbered matrix of a tensor of maps is the Kronecker product between the numbered
    tensorators. -/
theorem mapN_tensor {X Y X' Y' : Word L} (f : real V X ⟶ real V Y) (g : real V X' ⟶ real V Y') :
    R.mapN (X := .tensor X X') (Y := .tensor Y Y') (f ⊗ₘ g) =
      R.μN Y Y' * (R.mapN f ⊗ₖ R.mapN g) * (R.μN X X')ᴴ := by
  unfold mapN μN
  rw [iso_kron_submatrix, Matrix.conjTranspose_submatrix, R.map_tensor]
  symm
  erw [iso_sub_mul _ _ _ ((R.num Y).prodCongr (R.num Y')),
    iso_sub_mul _ _ _ ((R.num X).prodCongr (R.num X'))]

/-- The numbered matrix of an associator is built from the numbered tensorators and the
    associativity matrix. -/
theorem mapN_associator (X Y Z : Word L) :
    R.mapN (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
        (α_ (real V X) (real V Y) (real V Z)).hom =
      R.μN X (.tensor Y Z) *
        ((1 : Matrix (Fin (Fintype.card (R.ι X))) (Fin (Fintype.card (R.ι X))) ℂ) ⊗ₖ R.μN Y Z) *
        assocMat (Fintype.card (R.ι X)) (Fintype.card (R.ι Y)) (Fintype.card (R.ι Z)) *
        ((R.μN X Y)ᴴ ⊗ₖ (1 : Matrix (Fin (Fintype.card (R.ι Z))) (Fin (Fintype.card (R.ι Z))) ℂ)) *
        (R.μN (.tensor X Y) Z)ᴴ := by
  have h1 : ((1 : Matrix (Fin (Fintype.card (R.ι X))) (Fin (Fintype.card (R.ι X))) ℂ) ⊗ₖ R.μN Y Z) =
      ((1 : Matrix (R.ι X) (R.ι X) ℂ) ⊗ₖ R.μ Y Z).submatrix
        ((R.num X).prodCongr (R.num (.tensor Y Z)))
        ((R.num X).prodCongr ((R.num Y).prodCongr (R.num Z))) := by
    rw [← Matrix.submatrix_one_equiv (R.num X)]; rfl
  have h2 : ((R.μN X Y)ᴴ ⊗ₖ (1 : Matrix (Fin (Fintype.card (R.ι Z))) (Fin (Fintype.card (R.ι Z))) ℂ)) =
      ((R.μ X Y)ᴴ ⊗ₖ (1 : Matrix (R.ι Z) (R.ι Z) ℂ)).submatrix
        (((R.num X).prodCongr (R.num Y)).prodCongr (R.num Z))
        ((R.num (.tensor X Y)).prodCongr (R.num Z)) := by
    rw [← Matrix.submatrix_one_equiv (R.num Z)]; unfold μN; rw [Matrix.conjTranspose_submatrix]; rfl
  have h3 : assocMat (Fintype.card (R.ι X)) (Fintype.card (R.ι Y)) (Fintype.card (R.ι Z)) =
      ((1 : Matrix (R.ι X × (R.ι Y × R.ι Z)) (R.ι X × (R.ι Y × R.ι Z)) ℂ).submatrix id
          (Equiv.prodAssoc (R.ι X) (R.ι Y) (R.ι Z))).submatrix
        ((R.num X).prodCongr ((R.num Y).prodCongr (R.num Z)))
        (((R.num X).prodCongr (R.num Y)).prodCongr (R.num Z)) :=
    (iso_assoc_submatrix (R.num X) (R.num Y) (R.num Z)).symm
  have h4 : (R.μN (.tensor X Y) Z)ᴴ = (R.μ (.tensor X Y) Z)ᴴ.submatrix
      ((R.num (.tensor X Y)).prodCongr (R.num Z)) (R.num _) := by
    unfold μN; rw [Matrix.conjTranspose_submatrix]
  rw [h1, h2, h3, h4]
  unfold mapN μN
  rw [R.map_associator, iso_sub_mul, iso_sub_mul, iso_sub_mul, iso_sub_mul]

/-- The numbered matrix of a left unitor is the left action reindexed after the adjoint tensorator. -/
theorem mapN_leftUnitor (X : Word L) :
    R.mapN (X := .tensor .empty X) (Y := X) (λ_ (real V X)).hom =
      (R.act_l X).submatrix (R.num X) ((R.num .empty).prodCongr (R.num X)) * (R.μN .empty X)ᴴ := by
  unfold mapN μN
  rw [Matrix.conjTranspose_submatrix, iso_sub_mul, R.map_leftUnitor]

/-- The numbered matrix of a right unitor is the right action reindexed after the adjoint
    tensorator. -/
theorem mapN_rightUnitor (X : Word L) :
    R.mapN (X := .tensor X .empty) (Y := X) (ρ_ (real V X)).hom =
      (R.act_r X).submatrix (R.num X) ((R.num X).prodCongr (R.num .empty)) * (R.μN X .empty)ᴴ := by
  unfold mapN μN
  rw [Matrix.conjTranspose_submatrix, iso_sub_mul, R.map_rightUnitor]

/-- **Numbered coordinates**: a typed realization as an `IsoRealization`. -/
def toIso : IsoRealization dK V where
  dim X := Fintype.card (R.ι X)
  map {X Y} := subLin (R.num Y) (R.num X) ∘ₗ R.map
  injective {X Y} f g h := by
    apply R.injective
    have h' := congrArg (fun A => A.submatrix (R.num Y).symm (R.num X).symm)
      (show (R.map f).submatrix (R.num Y) (R.num X) = (R.map g).submatrix (R.num Y) (R.num X) from h)
    simpa [Matrix.submatrix_submatrix] using h'
  map_id X := by
    change (R.map _).submatrix _ _ = _
    rw [R.map_id]
    exact Matrix.submatrix_one_equiv _
  map_comp f g := by
    change (R.map _).submatrix _ _ = (R.map g).submatrix _ _ * (R.map f).submatrix _ _
    rw [R.map_comp, iso_sub_mul]
  map_adjoint f := by
    change (R.map _).submatrix _ _ = ((R.map f).submatrix _ _)ᴴ
    rw [R.map_adjoint, Matrix.conjTranspose_submatrix]
  μ := R.μN
  μ_coiso X Y := by
    unfold μN
    rw [Matrix.conjTranspose_submatrix, iso_sub_mul, R.μ_coiso]
    exact Matrix.submatrix_one_equiv _
  map_tensor f g := R.mapN_tensor f g
  map_associator X Y Z := R.mapN_associator X Y Z
  act_l X := (R.act_l X).submatrix (R.num X) ((R.num .empty).prodCongr (R.num X))
  act_r X := (R.act_r X).submatrix (R.num X) ((R.num X).prodCongr (R.num .empty))
  map_leftUnitor X := R.mapN_leftUnitor X
  map_rightUnitor X := R.mapN_rightUnitor X

end TypedIsoRealization

end SymPlGH.Decision.Spaces.Pair
