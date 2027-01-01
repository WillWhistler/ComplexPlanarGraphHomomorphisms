module

public import SymPlGH.Decision.Spaces.Pair.BalStrictify

/-!
# Realizations by matrices as realizations in bimodules over the complex numbers

Section 43 (the case `K = ℂ`). Over the trivial Frobenius normalization
of the complex numbers the balancing projections are identities, the chosen coordinates of a
balanced product are unitary, and every matrix is a map of trivial bimodules. A realization of
words by matrices (`WordRealization`) is therefore a realization in bimodules over the complex
numbers (`WordRealization.toBim`): the word `X` goes to the trivial bimodule on its coordinates,
and the tensorators and the unit comparison are those of the matrices composed with the chosen
coordinates. Its strictification is a strict functor into the balanced word category on trivial
letters (`WordRealization.balStrictify`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Matrix MulOpposite
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat OrderedCoordinateMatrix
open scoped Kronecker

universe u v

/-- **Over the complex numbers the balancing projection is the identity.** -/
theorem balancing_C (M N : BimCat refFrobeniusC) :
    M.bim.balancing N.bim refFrobeniusC.toSeparability = 1 := by
  change ∑ i : Fin 1, M.bim.right (op 1) ⊗ₖ N.bim.left 1 = 1
  simp

/-- Over the complex numbers the balanced comparison is a coisometry. -/
theorem bc_unitary_C (M N : BimCat refFrobeniusC) : (bc M N).E * (bc M N).Eᴴ = 1 := by
  rw [(bc M N).range, balancing_C]

/-- Every matrix between trivial bimodules over the complex numbers is a map. -/
def ofMatC {M N : BimCat refFrobeniusC} (m : Matrix N.bim.ι M.bim.ι ℂ) : M ⟶ N :=
  ofMat m (fun a => by rw [left_C, left_C, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul])
    (fun b => by rw [right_C, right_C, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul])

section Steps

variable {a b c d e g h : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype d] [Fintype e]
  [Fintype g] [Fintype h] [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq d]
  [DecidableEq e] [DecidableEq g]

/-- Coisometries cancel in the middle of a conjugated tensor. -/
theorem balc_tensor_step (MY : Matrix e c ℂ)
    (EY : Matrix c d ℂ) (T : Matrix c b ℂ) (EX : Matrix b a ℂ) (MX : Matrix g b ℂ)
    (hY : EY * EYᴴ = 1) (hX : EX * EXᴴ = 1) :
    MY * EY * (EYᴴ * T * EX) * (EXᴴ * MXᴴ) = MY * T * MXᴴ := by
  calc MY * EY * (EYᴴ * T * EX) * (EXᴴ * MXᴴ) = MY * (EY * EYᴴ) * T * (EX * EXᴴ) * MXᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hY, hX, Matrix.mul_one, Matrix.mul_one]

/-- The product of isometries is an isometry. -/
theorem balc_iso_step (M : Matrix e c ℂ) (E : Matrix c d ℂ) (hM : Mᴴ * M = 1) (hE : Eᴴ * E = 1) :
    Eᴴ * Mᴴ * (M * E) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, hM, Matrix.one_mul, hE]

/-- The product of coisometries is a coisometry. -/
theorem balc_iso_step' (M : Matrix e c ℂ) (E : Matrix c d ℂ) (hM : M * Mᴴ = 1) (hE : E * Eᴴ = 1) :
    M * E * (Eᴴ * Mᴴ) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc E, hE, Matrix.one_mul, hM]

/-- The comparisons of the two bracketings of three words agree. -/
theorem balc_assoc_step {x r s t a' b' c' d1 d2 d3 d4 d5 d6 : Type*} [Fintype r] [Fintype s]
    [Fintype t] [Fintype a'] [Fintype b'] [Fintype c'] [Fintype d1] [Fintype d2] [Fintype d3]
    [Fintype d4] [Fintype d5] [Fintype d6] [DecidableEq a'] [DecidableEq b'] [DecidableEq c']
    [DecidableEq d1] [DecidableEq d2] [DecidableEq d3] [DecidableEq d4] [DecidableEq d5]
    [DecidableEq d6] [DecidableEq r] [DecidableEq s]
    (A : Matrix x (a' × r) ℂ) (B : Matrix r (b' × c') ℂ) (C : Matrix s (a' × b') ℂ)
    (D : Matrix t (s × c') ℂ) (E5 : Matrix (a' × r) d5 ℂ) (E2 : Matrix (b' × c') d2 ℂ)
    (E3 : Matrix (a' × d2) d3 ℂ) (E1 : Matrix (a' × b') d1 ℂ) (E6 : Matrix (d1 × c') d6 ℂ)
    (E4 : Matrix (s × c') d4 ℂ) (M3 : Matrix d3 d6 ℂ)
    (h3 : M3 = E3ᴴ * ((1 : Matrix a' a' ℂ) ⊗ₖ E2ᴴ) *
      (1 : Matrix (a' × (b' × c')) (a' × (b' × c')) ℂ).submatrix id (Equiv.prodAssoc a' b' c') *
      (E1ᴴᴴ ⊗ₖ (1 : Matrix c' c' ℂ)) * E6ᴴᴴ)
    (h5 : E5 * E5ᴴ = 1) (h2 : E2 * E2ᴴ = 1) (h3' : E3 * E3ᴴ = 1) (h1 : E1 * E1ᴴ = 1)
    (h6 : E6 * E6ᴴ = 1) (h4 : E4 * E4ᴴ = 1) :
    A * E5 * (E5ᴴ * ((1 : Matrix a' a' ℂ) ⊗ₖ (B * E2)) * E3) * M3 *
        (E6ᴴ * ((E1ᴴ * Cᴴ) ⊗ₖ (1 : Matrix c' c' ℂ)) * E4) * (E4ᴴ * Dᴴ) =
      A * ((1 : Matrix a' a' ℂ) ⊗ₖ B) *
        (1 : Matrix (a' × (b' × c')) (a' × (b' × c')) ℂ).submatrix id (Equiv.prodAssoc a' b' c') *
        (Cᴴ ⊗ₖ (1 : Matrix c' c' ℂ)) * Dᴴ := by
  subst h3
  simp only [conjTranspose_conjTranspose]
  calc _ = A * (E5 * E5ᴴ) * ((1 : Matrix a' a' ℂ) ⊗ₖ (B * E2)) * (E3 * E3ᴴ) *
        ((1 : Matrix a' a' ℂ) ⊗ₖ E2ᴴ) *
        (1 : Matrix (a' × (b' × c')) (a' × (b' × c')) ℂ).submatrix id (Equiv.prodAssoc a' b' c') *
        (E1 ⊗ₖ (1 : Matrix c' c' ℂ)) * (E6 * E6ᴴ) * ((E1ᴴ * Cᴴ) ⊗ₖ (1 : Matrix c' c' ℂ)) *
        (E4 * E4ᴴ) * Dᴴ := by simp only [Matrix.mul_assoc]
    _ = A * (((1 : Matrix a' a' ℂ) ⊗ₖ (B * E2)) * ((1 : Matrix a' a' ℂ) ⊗ₖ E2ᴴ)) *
        (1 : Matrix (a' × (b' × c')) (a' × (b' × c')) ℂ).submatrix id (Equiv.prodAssoc a' b' c') *
        ((E1 ⊗ₖ (1 : Matrix c' c' ℂ)) * ((E1ᴴ * Cᴴ) ⊗ₖ (1 : Matrix c' c' ℂ))) * Dᴴ := by
        rw [h5, h3', h6, h4]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by
        rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_assoc B, h2, ← Matrix.mul_assoc E1,
          h1, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]

end Steps

namespace WordRealization

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K]
variable {dK : MonoidalDagger K} {L : Type} {V : L → K} (Wr : WordRealization dK V)

/-- The trivial bimodule on the coordinates of a word. -/
abbrev bobj (X : Word L) : BimCat refFrobeniusC := trivBim (Wr.dim X)

/-- The tensorator on the coordinates of the trivial bimodules. -/
def cμ (X Y : Word L) :
    Matrix (Wr.bobj (.tensor X Y)).bim.ι ((Wr.bobj X).bim.ι × (Wr.bobj Y).bim.ι) ℂ :=
  Wr.μ X Y

/-- The tensorator comparison is unitary. -/
theorem cμ_unitary (X Y : Word L) : Wr.cμ X Y * (Wr.cμ X Y)ᴴ = 1 ∧ (Wr.cμ X Y)ᴴ * Wr.cμ X Y = 1 :=
  Wr.μ_unitary X Y

/-- The tensorator as a map of trivial bimodules. -/
def bμ (X Y : Word L) : Wr.bobj X ⊗ Wr.bobj Y ≅ Wr.bobj (.tensor X Y) where
  hom := ofMatC (Wr.cμ X Y * (bc (Wr.bobj X) (Wr.bobj Y)).E)
  inv := ofMatC ((bc (Wr.bobj X) (Wr.bobj Y)).Eᴴ * (Wr.cμ X Y)ᴴ)
  hom_inv_id := BimHom.ext
    (balc_iso_step _ _ (Wr.cμ_unitary X Y).2 (bc (Wr.bobj X) (Wr.bobj Y)).iso)
  inv_hom_id := BimHom.ext
    (balc_iso_step' _ _ (Wr.cμ_unitary X Y).1 (bc_unitary_C (Wr.bobj X) (Wr.bobj Y)))

/-- The comparison of the units on coordinates. -/
def cε : Matrix (Wr.bobj .empty).bim.ι (unitObj refFrobeniusC).bim.ι ℂ := Matrix.of fun _ _ => 1

/-- The unit comparison is unitary. -/
theorem cε_unitary : (Wr.cε)ᴴ * Wr.cε = 1 ∧ Wr.cε * (Wr.cε)ᴴ = 1 := by
  have h := Wr.dim_empty
  have hs : Subsingleton (Wr.bobj .empty).bim.ι := by
    change Subsingleton (Fin (Wr.dim .empty)); rw [h]; infer_instance
  have hs' : Subsingleton (unitObj refFrobeniusC).bim.ι := by
    change Subsingleton (Fin 1); infer_instance
  have hc : Fintype.card (Wr.bobj .empty).bim.ι = 1 := by
    change Fintype.card (Fin (Wr.dim .empty)) = 1; rw [Fintype.card_fin, h]
  have hc' : Fintype.card (unitObj refFrobeniusC).bim.ι = 1 := by
    change Fintype.card (Fin 1) = 1; rfl
  constructor <;> ext i j <;>
    simp [cε, Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j, hc, hc']

/-- The comparison of the units as a map of trivial bimodules. -/
def bε : 𝟙_ (BimCat refFrobeniusC) ≅ Wr.bobj .empty where
  hom := ofMatC Wr.cε
  inv := ofMatC (Wr.cε)ᴴ
  hom_inv_id := BimHom.ext Wr.cε_unitary.1
  inv_hom_id := BimHom.ext Wr.cε_unitary.2

/-- The left action composed with the adjoint unit comparison is the left unit matrix. -/
theorem leftUnit_step (X : Word L) :
    actL (Wr.bobj X) * ((Wr.cε)ᴴ ⊗ₖ (1 : Matrix (Wr.bobj X).bim.ι (Wr.bobj X).bim.ι ℂ)) =
      (leftUnitMat (Wr.dim .empty) (Wr.dim X) :
        Matrix (Wr.bobj X).bim.ι ((Wr.bobj .empty).bim.ι × (Wr.bobj X).bim.ι) ℂ) := by
  ext m ⟨j, p⟩
  simp [actL, left_C, Matrix.mul_apply, Matrix.one_apply, leftUnitMat, cε, Fintype.sum_prod_type]
  by_cases h : m = p
  · subst h
    simp only [ite_true, Finset.card_univ, Fintype.card_fin]
    change ((1 : ℕ) : ℂ) = (1 : Matrix (Wr.bobj X).bim.ι (Wr.bobj X).bim.ι ℂ) m m
    rw [Matrix.one_apply_eq, Nat.cast_one]
  · simp only [h, ite_false, Finset.card_empty, Nat.cast_zero]
    change (0 : ℂ) = (1 : Matrix (Wr.bobj X).bim.ι (Wr.bobj X).bim.ι ℂ) m p
    rw [Matrix.one_apply_ne h]

/-- The right action composed with the adjoint unit comparison is the right unit matrix. -/
theorem rightUnit_step (X : Word L) :
    actR (Wr.bobj X) * ((1 : Matrix (Wr.bobj X).bim.ι (Wr.bobj X).bim.ι ℂ) ⊗ₖ (Wr.cε)ᴴ) =
      (rightUnitMat (Wr.dim X) (Wr.dim .empty) :
        Matrix (Wr.bobj X).bim.ι ((Wr.bobj X).bim.ι × (Wr.bobj .empty).bim.ι) ℂ) := by
  ext m ⟨p, j⟩
  simp [actR, right_C, Matrix.mul_apply, Matrix.one_apply, rightUnitMat, cε, Fintype.sum_prod_type]
  by_cases h : m = p
  · subst h
    simp only [ite_true, Finset.card_univ, Fintype.card_fin]
    change ((1 : ℕ) : ℂ) = (1 : Matrix (Wr.bobj X).bim.ι (Wr.bobj X).bim.ι ℂ) m m
    rw [Matrix.one_apply_eq, Nat.cast_one]
  · simp only [h, ite_false, Finset.card_empty, Nat.cast_zero]
    change (0 : ℂ) = (1 : Matrix (Wr.bobj X).bim.ι (Wr.bobj X).bim.ι ℂ) m p
    rw [Matrix.one_apply_ne h]

/-- The matrices of a realization as maps of trivial bimodules. -/
def bmap {X Y : Word L} : (real V X ⟶ real V Y) →ₗ[ℂ] (Wr.bobj X ⟶ Wr.bobj Y) where
  toFun f := ofMatC (Wr.map f)
  map_add' f g := BimHom.ext (map_add Wr.map f g)
  map_smul' c f := BimHom.ext (map_smul Wr.map c f)

/-- **A realization by matrices is a realization in bimodules over the complex numbers.** -/
def toBim : BimWordRealization dK refFrobeniusC V where
  obj := Wr.bobj
  map := Wr.bmap
  injective h := Wr.injective (congrArg BimHom.mat h)
  map_id X := BimHom.ext (Wr.map_id X)
  map_comp f g := BimHom.ext (Wr.map_comp f g)
  map_adjoint f := BimHom.ext (Wr.map_adjoint f)
  μ := Wr.bμ
  μ_unitary X Y := BimHom.ext (Matrix.conjTranspose_mul _ _)
  ε := Wr.bε
  ε_unitary := rfl
  map_tensor {X Y X' Y'} f g := BimHom.ext ((Wr.map_tensor f g).trans
    (balc_tensor_step (Wr.cμ Y Y') (bc (Wr.bobj Y) (Wr.bobj Y')).E (Wr.map f ⊗ₖ Wr.map g)
      (bc (Wr.bobj X) (Wr.bobj X')).E (Wr.cμ X X') (bc_unitary_C _ _) (bc_unitary_C _ _)).symm)
  map_associator X Y Z := BimHom.ext ((Wr.map_associator X Y Z).trans
    (balc_assoc_step (Wr.cμ X (.tensor Y Z)) (Wr.cμ Y Z) (Wr.cμ X Y) (Wr.cμ (.tensor X Y) Z)
      (bc (Wr.bobj X) (Wr.bobj (.tensor Y Z))).E (bc (Wr.bobj Y) (Wr.bobj Z)).E
      (bc (Wr.bobj X) (Wr.bobj Y ⊗ Wr.bobj Z)).E (bc (Wr.bobj X) (Wr.bobj Y)).E
      (bc (Wr.bobj X ⊗ Wr.bobj Y) (Wr.bobj Z)).E (bc (Wr.bobj (.tensor X Y)) (Wr.bobj Z)).E
      _ (bim_assoc_real_step _ _ _ _) (bc_unitary_C _ _) (bc_unitary_C _ _) (bc_unitary_C _ _)
      (bc_unitary_C _ _) (bc_unitary_C _ _) (bc_unitary_C _ _)).symm)
  map_leftUnitor X := BimHom.ext ((Wr.map_leftUnitor X).trans (by
    rw [← Wr.leftUnit_step X]
    exact (balc_tensor_step (actL (Wr.bobj X)) (bc (unitObj refFrobeniusC) (Wr.bobj X)).E _
      (bc (Wr.bobj .empty) (Wr.bobj X)).E (Wr.cμ .empty X) (bc_unitary_C _ _)
      (bc_unitary_C _ _)).symm))
  map_rightUnitor X := BimHom.ext ((Wr.map_rightUnitor X).trans (by
    rw [← Wr.rightUnit_step X]
    exact (balc_tensor_step (actR (Wr.bobj X)) (bc (Wr.bobj X) (unitObj refFrobeniusC)).E _
      (bc (Wr.bobj X) (Wr.bobj .empty)).E (Wr.cμ X .empty) (bc_unitary_C _ _)
      (bc_unitary_C _ _)).symm))

end WordRealization

end SymPlGH.Decision.Spaces.Pair
