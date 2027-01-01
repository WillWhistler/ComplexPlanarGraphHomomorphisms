module

public import SymPlGH.Decision.Spaces.Pair.Realization
public import SymPlGH.Decision.Compile.Flat

/-!
# Strictifying a realization of words by matrices

See Theorem 45.2: the maps of balanced ranges are read as matrices after changes of
coordinates to balanced ranges by isometries. A `WordRealization` reads maps between words as
matrices, monoidal up to unitary tensorators `μ`. Conjugating by the composite tensorators
`τ_X` (`τ` of a letter is the identity, `τ` of the empty word the unit column, and
`τ_{X Y} = μ_{X,Y} (τ_X ⊗ τ_Y)`) turns the coordinates of a word into the product coordinates
of its letters. The conjugated matrices form a strict functor on words into the matrices on
words (`WordRealization.strictify`): the letter `a` goes to the letter of the alphabet of all
matrices named by its dimension.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Compile
open OrderedCoordinateMatrix
open scoped Matrix Kronecker

universe u v

section MatrixLemmas

variable {a a' b b' c c' : Type*} [Fintype a] [Fintype a'] [Fintype b] [Fintype b'] [Fintype c]
  [Fintype c'] [DecidableEq a] [DecidableEq a'] [DecidableEq b] [DecidableEq b'] [DecidableEq c]
  [DecidableEq c']

/-- The associativity matrix is the permutation matrix of the product associator. -/
theorem assocMat_eq (p q r : ℕ) :
    assocMat p q r = ofEquiv (Equiv.prodAssoc (Fin p) (Fin q) (Fin r)) := by
  ext y x
  simp [assocMat, Matrix.one_apply]

/-- Kronecker products are associative up to the permutation matrices of the product associator. -/
theorem kronecker_assoc_ofEquiv (A : Matrix a a' ℂ) (B : Matrix b b' ℂ) (C : Matrix c c' ℂ) :
    (A ⊗ₖ (B ⊗ₖ C)) * ofEquiv (Equiv.prodAssoc a' b' c') =
      ofEquiv (Equiv.prodAssoc a b c) * ((A ⊗ₖ B) ⊗ₖ C) := by
  rw [ofEquiv_mul, mul_ofEquiv]
  ext ⟨x, y, z⟩ ⟨⟨u, v⟩, w⟩
  exact (mul_assoc _ _ _).symm

/-- For an isometry `A`, `Aᴴ (A B) = B`. -/
theorem conjTranspose_mul_cancel {m n p : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) (h : Aᴴ * A = 1) : Aᴴ * (A * B) = B := by
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

end MatrixLemmas

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K]
variable {dK : MonoidalDagger K} {L : Type} {V : L → K}

namespace WordRealization

variable (Wr : WordRealization dK V)

/-- The letter of the alphabet of all matrices named by the dimension of a letter. -/
abbrev letterObj (a : L) : Obj (fullAlphabet fun n => n) := ⟨.letter (Wr.dim (.letter a))⟩

/-- The coordinates of the reading of a word in the letters `letterObj`. -/
abbrev Idx (X : Word L) : Type := Word.Index (fun n => n) (real Wr.letterObj X).word

/-- **The composite tensorator** of a word. -/
def tau : ∀ X : Word L, Matrix (Fin (Wr.dim X)) (Wr.Idx X) ℂ
  | .empty => Matrix.of fun _ _ => 1
  | .letter _ => 1
  | .tensor X Y => Wr.μ X Y * (tau X ⊗ₖ tau Y)

/-- The strictifying matrix of every word is unitary. -/
theorem tau_unitary : ∀ X : Word L, Wr.tau X * (Wr.tau X)ᴴ = 1 ∧ (Wr.tau X)ᴴ * Wr.tau X = 1
  | .empty => by
    have hs : Subsingleton (Fin (Wr.dim .empty)) := by rw [Wr.dim_empty]; infer_instance
    constructor
    · ext i j
      rw [Subsingleton.elim i j, Matrix.one_apply_eq, Matrix.mul_apply]
      show (∑ _u : Unit, (1 : ℂ) * star (1 : ℂ)) = 1
      simp
    · ext u w
      show (∑ _i : Fin (Wr.dim .empty), star (1 : ℂ) * 1) = (1 : Matrix Unit Unit ℂ) u w
      cases u; cases w
      simp [Wr.dim_empty]
  | .letter _ => by simp [tau]
  | .tensor X Y => by
    obtain ⟨hX₁, hX₂⟩ := tau_unitary X
    obtain ⟨hY₁, hY₂⟩ := tau_unitary Y
    obtain ⟨hμ₁, hμ₂⟩ := Wr.μ_unitary X Y
    constructor
    · show Wr.μ X Y * (Wr.tau X ⊗ₖ Wr.tau Y) * (Wr.μ X Y * (Wr.tau X ⊗ₖ Wr.tau Y))ᴴ = 1
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Wr.tau X ⊗ₖ Wr.tau Y), ← Matrix.mul_kronecker_mul, hX₁, hY₁,
        Matrix.one_kronecker_one, Matrix.one_mul, hμ₁]
    · show (Wr.μ X Y * (Wr.tau X ⊗ₖ Wr.tau Y))ᴴ * (Wr.μ X Y * (Wr.tau X ⊗ₖ Wr.tau Y)) = 1
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Wr.μ X Y)ᴴ, hμ₂, Matrix.one_mul, ← Matrix.mul_kronecker_mul, hX₂, hY₂,
        Matrix.one_kronecker_one]

/-- The matrix of a map in the product coordinates of the letters. -/
def smat {X Y : Word L} (f : real V X ⟶ real V Y) : Matrix (Wr.Idx Y) (Wr.Idx X) ℂ :=
  (Wr.tau Y)ᴴ * Wr.map f * Wr.tau X

/-- The strict matrix of a composite is the product of the strict matrices in reverse order. -/
theorem smat_comp {X Y Z : Word L} (f : real V X ⟶ real V Y) (g : real V Y ⟶ real V Z) :
    Wr.smat (f ≫ g) = Wr.smat g * Wr.smat f := by
  simp only [smat, Wr.map_comp, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Wr.tau Y) (Wr.tau Y)ᴴ, (Wr.tau_unitary Y).1, Matrix.one_mul]

/-- The strict matrix of an identity is the identity. -/
theorem smat_id (X : Word L) : Wr.smat (𝟙 (real V X)) = 1 := by
  rw [smat, Wr.map_id, Matrix.mul_one, (Wr.tau_unitary X).2]

/-- The strict matrix of an adjoint is the adjoint of the strict matrix. -/
theorem smat_adjoint {X Y : Word L} (f : real V X ⟶ real V Y) :
    Wr.smat (dK.adjoint f) = (Wr.smat f)ᴴ := by
  simp only [smat, Wr.map_adjoint, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- The strict matrix of a tensor product is the Kronecker product of the strict matrices. -/
theorem smat_tensor {X Y X' Y' : Word L} (f : real V X ⟶ real V Y) (g : real V X' ⟶ real V Y') :
    Wr.smat (X := .tensor X X') (Y := .tensor Y Y') (f ⊗ₘ g) = Wr.smat f ⊗ₖ Wr.smat g := by
  have hμ := (Wr.μ_unitary Y Y').2
  have hμ' := (Wr.μ_unitary X X').2
  show (Wr.μ Y Y' * (Wr.tau Y ⊗ₖ Wr.tau Y'))ᴴ * Wr.map (X := .tensor X X') (Y := .tensor Y Y')
    (f ⊗ₘ g) * (Wr.μ X X' * (Wr.tau X ⊗ₖ Wr.tau X')) = _
  rw [Wr.map_tensor, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker]
  calc ((Wr.tau Y)ᴴ ⊗ₖ (Wr.tau Y')ᴴ) * (Wr.μ Y Y')ᴴ * (Wr.μ Y Y' * (Wr.map f ⊗ₖ Wr.map g) *
        (Wr.μ X X')ᴴ) * (Wr.μ X X' * (Wr.tau X ⊗ₖ Wr.tau X'))
      = ((Wr.tau Y)ᴴ ⊗ₖ (Wr.tau Y')ᴴ) * ((Wr.μ Y Y')ᴴ * Wr.μ Y Y') * (Wr.map f ⊗ₖ Wr.map g) *
          ((Wr.μ X X')ᴴ * Wr.μ X X') * (Wr.tau X ⊗ₖ Wr.tau X') := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hμ, hμ', Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul]
        rfl

/-- The strict matrix of an associator is the matrix of the associativity equivalence. -/
theorem smat_associator (X Y Z : Word L) :
    Wr.smat (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
      (α_ (real V X) (real V Y) (real V Z)).hom =
      ofEquiv (Equiv.prodAssoc (Wr.Idx X) (Wr.Idx Y) (Wr.Idx Z)) := by
  obtain ⟨hX₁, hX₂⟩ := Wr.tau_unitary X
  obtain ⟨hY₁, hY₂⟩ := Wr.tau_unitary Y
  obtain ⟨hZ₁, hZ₂⟩ := Wr.tau_unitary Z
  have h1 := (Wr.μ_unitary X (.tensor Y Z)).2
  have h2 := (Wr.μ_unitary Y Z).2
  have h3 := (Wr.μ_unitary X Y).2
  have h4 := (Wr.μ_unitary (.tensor X Y) Z).2
  have hP : (Wr.μ X (.tensor Y Z) * (Wr.tau X ⊗ₖ (Wr.μ Y Z * (Wr.tau Y ⊗ₖ Wr.tau Z))))ᴴ *
      Wr.μ X (.tensor Y Z) * (1 ⊗ₖ Wr.μ Y Z) = (Wr.tau X)ᴴ ⊗ₖ ((Wr.tau Y)ᴴ ⊗ₖ (Wr.tau Z)ᴴ) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_kronecker, Matrix.mul_assoc _ (Wr.μ X (.tensor Y Z))ᴴ, h1,
      Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, h2,
      Matrix.mul_one]
  have hQ : ((Wr.μ X Y)ᴴ ⊗ₖ 1) * (Wr.μ (.tensor X Y) Z)ᴴ *
      (Wr.μ (.tensor X Y) Z * ((Wr.μ X Y * (Wr.tau X ⊗ₖ Wr.tau Y)) ⊗ₖ Wr.tau Z)) =
      (Wr.tau X ⊗ₖ Wr.tau Y) ⊗ₖ Wr.tau Z := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Wr.μ (.tensor X Y) Z)ᴴ, h4, Matrix.one_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, h3, Matrix.one_mul, Matrix.one_mul]
  show (Wr.μ X (.tensor Y Z) * (Wr.tau X ⊗ₖ (Wr.μ Y Z * (Wr.tau Y ⊗ₖ Wr.tau Z))))ᴴ *
    Wr.map (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
      (α_ (real V X) (real V Y) (real V Z)).hom *
    (Wr.μ (.tensor X Y) Z * ((Wr.μ X Y * (Wr.tau X ⊗ₖ Wr.tau Y)) ⊗ₖ Wr.tau Z)) = _
  rw [Wr.map_associator]
  calc _ = ((Wr.μ X (.tensor Y Z) * (Wr.tau X ⊗ₖ (Wr.μ Y Z * (Wr.tau Y ⊗ₖ Wr.tau Z))))ᴴ *
          Wr.μ X (.tensor Y Z) * (1 ⊗ₖ Wr.μ Y Z)) * assocMat (Wr.dim X) (Wr.dim Y) (Wr.dim Z) *
          (((Wr.μ X Y)ᴴ ⊗ₖ 1) * (Wr.μ (.tensor X Y) Z)ᴴ *
            (Wr.μ (.tensor X Y) Z * ((Wr.μ X Y * (Wr.tau X ⊗ₖ Wr.tau Y)) ⊗ₖ Wr.tau Z))) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hP, hQ, assocMat_eq, kronecker_assoc_ofEquiv, Matrix.mul_assoc,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          hX₂, hY₂, hZ₂, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one]

/-- The left unit matrix intertwines the comparisons with the unit equivalence. -/
theorem leftUnitMat_tau (X : Word L) :
    leftUnitMat (Wr.dim .empty) (Wr.dim X) * (Wr.tau .empty ⊗ₖ Wr.tau X) =
      Wr.tau X * ofEquiv (Equiv.uniqueProd (Wr.Idx X) Unit) := by
  rw [mul_ofEquiv]
  ext i ⟨u, x⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [leftUnitMat, Matrix.one_apply, tau, Wr.dim_empty]
  rfl

/-- The right unit matrix intertwines the comparisons with the unit equivalence. -/
theorem rightUnitMat_tau (X : Word L) :
    rightUnitMat (Wr.dim X) (Wr.dim .empty) * (Wr.tau X ⊗ₖ Wr.tau .empty) =
      Wr.tau X * ofEquiv (Equiv.prodUnique (Wr.Idx X) Unit) := by
  rw [mul_ofEquiv]
  ext i ⟨x, u⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [rightUnitMat, Matrix.one_apply, tau, Wr.dim_empty]
  rfl

/-- The strict matrix of a left unitor is the matrix of the unit equivalence. -/
theorem smat_leftUnitor (X : Word L) :
    Wr.smat (X := .tensor .empty X) (Y := X) (λ_ (real V X)).hom =
      ofEquiv (Equiv.uniqueProd (Wr.Idx X) Unit) := by
  show (Wr.tau X)ᴴ * Wr.map (X := .tensor .empty X) (Y := X) (λ_ (real V X)).hom *
    (Wr.μ .empty X * (Wr.tau .empty ⊗ₖ Wr.tau X)) = _
  rw [Wr.map_leftUnitor]
  calc _ = (Wr.tau X)ᴴ * leftUnitMat (Wr.dim .empty) (Wr.dim X) *
        ((Wr.μ .empty X)ᴴ * Wr.μ .empty X) * (Wr.tau .empty ⊗ₖ Wr.tau X) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [(Wr.μ_unitary .empty X).2, Matrix.mul_one, Matrix.mul_assoc, leftUnitMat_tau]
        exact conjTranspose_mul_cancel _ _ (Wr.tau_unitary X).2

/-- The strict matrix of a right unitor is the matrix of the unit equivalence. -/
theorem smat_rightUnitor (X : Word L) :
    Wr.smat (X := .tensor X .empty) (Y := X) (ρ_ (real V X)).hom =
      ofEquiv (Equiv.prodUnique (Wr.Idx X) Unit) := by
  show (Wr.tau X)ᴴ * Wr.map (X := .tensor X .empty) (Y := X) (ρ_ (real V X)).hom *
    (Wr.μ X .empty * (Wr.tau X ⊗ₖ Wr.tau .empty)) = _
  rw [Wr.map_rightUnitor]
  calc _ = (Wr.tau X)ᴴ * rightUnitMat (Wr.dim X) (Wr.dim .empty) *
        ((Wr.μ X .empty)ᴴ * Wr.μ X .empty) * (Wr.tau X ⊗ₖ Wr.tau .empty) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [(Wr.μ_unitary X .empty).2, Matrix.mul_one, Matrix.mul_assoc, rightUnitMat_tau]
        exact conjTranspose_mul_cancel _ _ (Wr.tau_unitary X).2

/-- The strict matrix of maps is injective. -/
theorem smat_injective {X Y : Word L} : Function.Injective (Wr.smat (X := X) (Y := Y)) := by
  intro f g h
  apply Wr.injective
  have e : ∀ k : real V X ⟶ real V Y,
      Wr.map k = Wr.tau Y * Wr.smat k * (Wr.tau X)ᴴ := by
    intro k
    simp only [smat, Matrix.mul_assoc, (Wr.tau_unitary X).1, Matrix.mul_one]
    rw [← Matrix.mul_assoc, (Wr.tau_unitary Y).1, Matrix.one_mul]
  rw [e f, e g, h]

/-- The strict functor on maps: the matrix in product coordinates as a map of the matrices on
words. -/
def strictMap {X Y : Word L} :
    (real V X ⟶ real V Y) →ₗ[ℂ] (real Wr.letterObj X ⟶ real Wr.letterObj Y) where
  toFun f := Obj.ofMem (Wr.smat f) ((fullAlphabet fun n => n).gen_mem (Wr.smat f))
  map_add' f g := Obj.read_injective <| by
    show Wr.smat (f + g) = Wr.smat f + Wr.smat g
    simp only [smat, map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c f := Obj.read_injective <| by
    show Wr.smat (c • f) = c • Wr.smat f
    simp only [smat, map_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- **The strictification of a realization of words by matrices**: a strict functor on words
into the matrices on words, the letter `a` going to the letter named by its dimension. -/
def strictify : WordFunctor dK (Obj.monoidalDagger (fullAlphabet fun n => n)) V Wr.letterObj where
  map := Wr.strictMap
  injective h := Wr.smat_injective (congrArg Obj.read h)
  map_id X := Obj.read_injective (Wr.smat_id X)
  map_comp f g := Obj.read_injective (Wr.smat_comp f g)
  map_adjoint f := Obj.read_injective (Wr.smat_adjoint f)
  map_tensor f g := Obj.read_injective (Wr.smat_tensor f g)
  map_associator X Y Z := Obj.read_injective (Wr.smat_associator X Y Z)
  map_leftUnitor X := Obj.read_injective (Wr.smat_leftUnitor X)
  map_rightUnitor X := Obj.read_injective (Wr.smat_rightUnitor X)

end WordRealization

end SymPlGH.Decision.Spaces.Pair
