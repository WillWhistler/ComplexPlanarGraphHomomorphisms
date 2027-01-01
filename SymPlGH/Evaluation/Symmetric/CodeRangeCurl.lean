module

public import SymPlGH.Evaluation.Symmetric.RangeCurlRead
public import SymPlGH.Evaluation.Symmetric.CodeOpening
public import SymPlGH.Tensor.Symmetry.CurlBalance

/-!
# The curl of the code is the identity

See Section 17. The code `K` is a commutative special dagger
Frobenius algebra in the ranges. Its Frobenius cup `Δ η = μ_K^* η_K` is symmetric for the
literal flip of the two pair factors (commutativity, `frobeniusCup_symm`) and satisfies the snake
with its own adjoint (`frobeniusCup_snake`); so its Gram matrix is the projection onto the code
(`cupGram_frobeniusCup`), the same as that of the native cup. The self-passage fixes the
Frobenius cup (the diagonal lemma `self_comul`), and the right curl of `K` with the Frobenius
cup bends to the snake. Hence the right curl of the code with its native cup and the adjoint cap
is the identity (`code_curl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Structural.CodeOpeningInput

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open scoped Matrix Kronecker

variable {F : Alphabet Unit} {T : Passage F} (Kin : CodeOpeningInput T)

/-- The entries of a snake. -/
theorem snake_apply {I : Type*} [Fintype I] [DecidableEq I] (P Q : Matrix I I ℂ)
    (c : Matrix (I × I) Unit ℂ) (k : Matrix Unit (I × I) ℂ) (a a' : I) :
    (ofEquiv (Equiv.prodUnique I Unit) * (P ⊗ₖ k) * ofEquiv (Equiv.prodAssoc I I I) * (c ⊗ₖ Q) *
        ofEquiv (Equiv.uniqueProd I Unit).symm) a a' =
      ∑ x, ∑ b, ∑ y, P a x * c (x, b) () * k () (b, y) * Q y a' := by
  simp only [Matrix.mul_assoc, ofEquiv_mul, mul_ofEquiv]
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Equiv.prodUnique_symm_apply, Equiv.prodAssoc_apply, Equiv.uniqueProd_symm_apply, id]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl
    fun y _ => by
      change P a x * k () (b, y) * (c (x, b) () * Q y a') = _
      ring

/-- The Frobenius cup `Δ η` of the code. -/
def frobeniusCup : Matrix (Word.Index F.dim pair × Word.Index F.dim pair) Unit ℂ :=
  Kin.mulᴴ * Kin.unit

/-- The Frobenius cup is symmetric for the literal flip. -/
theorem frobeniusCup_symm (a b : Word.Index F.dim pair) :
    Kin.frobeniusCup (a, b) () = Kin.frobeniusCup (b, a) () := by
  have h := congrArg Matrix.conjTranspose Kin.mul_comm
  rw [Matrix.conjTranspose_mul, ofEquiv_adj] at h
  have e : Kin.frobeniusCup = ofEquiv (Equiv.prodComm (Word.Index F.dim pair)
      (Word.Index F.dim pair)).symm * Kin.frobeniusCup := by
    unfold frobeniusCup
    rw [← Matrix.mul_assoc, h]
  conv_lhs => rw [e]
  rw [ofEquiv_mul, Matrix.submatrix_apply]
  rfl

/-- The Frobenius cup lies in the code on both factors. -/
theorem frobeniusCup_support : (Kin.code ⊗ₖ Kin.code) * Kin.frobeniusCup = Kin.frobeniusCup := by
  have h := congrArg Matrix.conjTranspose Kin.mul_support
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Kin.code_adjoint] at h
  unfold frobeniusCup
  conv_rhs => rw [← h]
  simp only [Matrix.mul_assoc]
  rw [Kin.unit_support]

/-- **The snake of the Frobenius cup with its adjoint** (special commutative Frobenius algebra):
`(1 ⊗ (Δη)^*)(Δη ⊗ 1) = 1` on the code. -/
theorem frobeniusCup_snake :
    ofEquiv (Equiv.prodUnique (Word.Index F.dim pair) Unit) * (Kin.code ⊗ₖ (Kin.frobeniusCup)ᴴ) *
        ofEquiv (Equiv.prodAssoc (Word.Index F.dim pair) (Word.Index F.dim pair) (Word.Index F.dim pair)) *
        (Kin.frobeniusCup ⊗ₖ Kin.code) * ofEquiv (Equiv.uniqueProd (Word.Index F.dim pair) Unit).symm =
      Kin.code := by
  have fro := congrArg Matrix.conjTranspose Kin.frobenius
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, ofEquiv_adj, Kin.code_adjoint,
    Matrix.conjTranspose_conjTranspose, Equiv.symm_symm] at fro
  have mu := congrArg Matrix.conjTranspose Kin.mul_unit
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, ofEquiv_adj, Kin.code_adjoint,
    Equiv.symm_symm] at mu
  have um := Kin.unit_mul
  have l : Kin.code ⊗ₖ (Kin.frobeniusCup)ᴴ = (Kin.code ⊗ₖ Kin.unitᴴ) * (Kin.code ⊗ₖ Kin.mul) := by
    rw [← Matrix.mul_kronecker_mul, Kin.code_idem, frobeniusCup, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have r : Kin.frobeniusCup ⊗ₖ Kin.code = (Kin.mulᴴ ⊗ₖ Kin.code) * (Kin.unit ⊗ₖ Kin.code) := by
    rw [← Matrix.mul_kronecker_mul, Kin.code_idem, frobeniusCup]
  rw [l, r]
  simp only [Matrix.mul_assoc] at fro mu um ⊢
  have key : ∀ Y : Matrix (Word.Index F.dim pair × Word.Index F.dim pair)
      (Word.Index F.dim pair) ℂ,
      (Kin.code ⊗ₖ Kin.mul) * (ofEquiv (Equiv.prodAssoc (Word.Index F.dim pair) (Word.Index F.dim pair)
        (Word.Index F.dim pair)) * ((Kin.mulᴴ ⊗ₖ Kin.code) * Y)) = Kin.mulᴴ * (Kin.mul * Y) := by
    intro Y
    rw [← Matrix.mul_assoc (ofEquiv _), ← Matrix.mul_assoc (Kin.code ⊗ₖ Kin.mul), fro,
      Matrix.mul_assoc]
  rw [key, um, ← Matrix.mul_assoc (Kin.code ⊗ₖ Kin.unitᴴ), ← Matrix.mul_assoc, mu, Kin.code_idem]

/-- **The Gram matrix of the Frobenius cup is the projection onto the code.** -/
theorem cupGram_frobeniusCup : cupGram Kin.frobeniusCup = Kin.code := by
  have left : (Kin.code ⊗ₖ (1 : Matrix (Word.Index F.dim pair) (Word.Index F.dim pair) ℂ)) *
      Kin.frobeniusCup = Kin.frobeniusCup := by
    conv_lhs => rw [← Kin.frobeniusCup_support, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Kin.code_idem, Matrix.one_mul]
    exact Kin.frobeniusCup_support
  have right : ((1 : Matrix (Word.Index F.dim pair) (Word.Index F.dim pair) ℂ) ⊗ₖ Kin.code) *
      Kin.frobeniusCup = Kin.frobeniusCup := by
    conv_lhs => rw [← Kin.frobeniusCup_support, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Kin.code_idem, Matrix.one_mul]
    exact Kin.frobeniusCup_support
  have hl : ∀ a b, ∑ x, Kin.code a x * Kin.frobeniusCup (x, b) () = Kin.frobeniusCup (a, b) () := by
    intro a b
    have h := congrFun (congrFun left (a, b)) ()
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
    rw [← h]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single b]
    · simp [Matrix.kroneckerMap_apply]
    · intro y _ hy
      simp [Matrix.kroneckerMap_apply, Ne.symm hy]
    · simp
  have hr : ∀ b a', ∑ y, star (Kin.frobeniusCup (b, y) ()) * Kin.code y a' =
      star (Kin.frobeniusCup (b, a') ()) := by
    intro b a'
    have h := congrFun (congrFun right (b, a')) ()
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b] at h
    · rw [← h, star_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hc := congrFun (congrFun Kin.code_adjoint y) a'
      rw [Matrix.conjTranspose_apply] at hc
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, star_mul', ← hc]
      ring
    · intro x _ hx
      simp [Matrix.kroneckerMap_apply, Ne.symm hx]
    · simp
  ext a a'
  have s := congrFun (congrFun Kin.frobeniusCup_snake a) a'
  rw [snake_apply] at s
  rw [cupGram_apply, ← s]
  have e : ∀ x b y, Kin.code a x * Kin.frobeniusCup (x, b) () * (Kin.frobeniusCup)ᴴ () (b, y) *
      Kin.code y a' = (Kin.code a x * Kin.frobeniusCup (x, b) ()) *
        (star (Kin.frobeniusCup (b, y) ()) * Kin.code y a') := by
    intro x b y
    rw [Matrix.conjTranspose_apply]
    ring
  simp only [e, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul, hl, hr, Kin.frobeniusCup_symm a' b]

end SymPlGH.Evaluation.Structural.CodeOpeningInput

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix SymPlGH.Evaluation.Structural
open scoped Matrix Kronecker

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : CodeOpeningInput Φ.passage}

variable (Φ Kin) in
/-- The Frobenius cup `Δ η` of the code as a map of ranges. -/
def codeFrobeniusCup : 𝟙_ Φ.Ranges ⟶ codeRange Φ Kin ⊗ codeRange Φ Kin :=
  unitRange Φ Kin ≫ Φ.rangeDagger.adjoint (mulRange Φ Kin)

/-- The self-passage fixes the Frobenius cup. -/
theorem codeFrobeniusCup_braiding :
    codeFrobeniusCup Φ Kin ≫ (β_ (codeRange Φ Kin) (codeRange Φ Kin)).hom = codeFrobeniusCup Φ Kin := by
  apply TypedFamily.rread_injective
  change Φ.passage.c pair pair * (Kin.code ⊗ₖ Kin.code) * Kin.frobeniusCup = Kin.frobeniusCup
  rw [Matrix.mul_assoc, Kin.frobeniusCup_support]
  unfold CodeOpeningInput.frobeniusCup
  rw [← Matrix.mul_assoc, Kin.self_comul]

/-- **The snake of the Frobenius cup with its adjoint** in the ranges. -/
theorem codeFrobeniusCup_snake :
    (λ_ (codeRange Φ Kin)).inv ≫ codeFrobeniusCup Φ Kin ▷ codeRange Φ Kin ≫
        (α_ (codeRange Φ Kin) (codeRange Φ Kin) (codeRange Φ Kin)).hom ≫
        codeRange Φ Kin ◁ Φ.rangeDagger.adjoint (codeFrobeniusCup Φ Kin) ≫ (ρ_ (codeRange Φ Kin)).hom =
      𝟙 _ := by
  apply TypedFamily.rread_injective
  have rho : Φ.rread (ρ_ (codeRange Φ Kin)).hom =
      Obj.read ((codeRange Φ Kin ⊗ 𝟙_ Φ.Ranges).obj.p ≫ (ρ_ (codeRange Φ Kin).obj.X).hom) := rfl
  simp only [TypedFamily.rread_comp, TypedFamily.rread_whiskerLeft, TypedFamily.rread_whiskerRight,
    TypedFamily.rread_associator_hom, TypedFamily.rread_leftUnitor_inv, TypedFamily.rread_id, rho,
    TypedFamily.rread_adjoint, Obj.read_comp, Obj.read_rightUnitor_hom, Obj.read_associator_hom,
    Obj.read_leftUnitor_inv]
  change ((((ofEquiv (Equiv.prodUnique (Word.Index F₁.dim pair) Unit) *
      (Kin.code ⊗ₖ (1 : Matrix Unit Unit ℂ))) * (Kin.code ⊗ₖ (Kin.frobeniusCup)ᴴ)) *
      (ofEquiv (Equiv.prodAssoc (Word.Index F₁.dim pair) (Word.Index F₁.dim pair) (Word.Index F₁.dim pair)) *
        ((Kin.code ⊗ₖ Kin.code) ⊗ₖ Kin.code))) * (Kin.frobeniusCup ⊗ₖ Kin.code)) *
      (ofEquiv (Equiv.uniqueProd (Word.Index F₁.dim pair) Unit).symm * Kin.code) = Kin.code
  have l1 : (Kin.code ⊗ₖ (1 : Matrix Unit Unit ℂ)) * (Kin.code ⊗ₖ (Kin.frobeniusCup)ᴴ) =
      Kin.code ⊗ₖ (Kin.frobeniusCup)ᴴ := by
    rw [← Matrix.mul_kronecker_mul, Kin.code_idem, Matrix.one_mul]
  have l2 : ((Kin.code ⊗ₖ Kin.code) ⊗ₖ Kin.code) * (Kin.frobeniusCup ⊗ₖ Kin.code) =
      Kin.frobeniusCup ⊗ₖ Kin.code := by
    rw [← Matrix.mul_kronecker_mul, Kin.frobeniusCup_support, Kin.code_idem]
  have l3 : ofEquiv (Equiv.uniqueProd (Word.Index F₁.dim pair) Unit).symm * Kin.code =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ Kin.code) *
        ofEquiv (Equiv.uniqueProd (Word.Index F₁.dim pair) Unit).symm := by
    rw [mul_ofEquiv, ofEquiv_mul]
    ext ⟨u, a⟩ a'
    simp [Matrix.kroneckerMap_apply]
  have l4 : (Kin.frobeniusCup ⊗ₖ Kin.code) * ((1 : Matrix Unit Unit ℂ) ⊗ₖ Kin.code) =
      Kin.frobeniusCup ⊗ₖ Kin.code := by
    rw [← Matrix.mul_kronecker_mul, Kin.code_idem, Matrix.mul_one]
  have l2' : ∀ Y : Matrix (Unit × Word.Index F₁.dim pair) (Word.Index F₁.dim pair) ℂ, ((Kin.code ⊗ₖ Kin.code) ⊗ₖ Kin.code) * ((Kin.frobeniusCup ⊗ₖ Kin.code) * Y) =
      (Kin.frobeniusCup ⊗ₖ Kin.code) * Y := fun Y => by rw [← Matrix.mul_assoc, l2]
  have l4' : ∀ Y : Matrix (Unit × Word.Index F₁.dim pair) (Word.Index F₁.dim pair) ℂ,
      (Kin.frobeniusCup ⊗ₖ Kin.code) * (((1 : Matrix Unit Unit ℂ) ⊗ₖ Kin.code) * Y) =
      (Kin.frobeniusCup ⊗ₖ Kin.code) * Y := fun Y => by rw [← Matrix.mul_assoc, l4]
  have l1' : ∀ Y : Matrix (Word.Index F₁.dim pair × (Word.Index F₁.dim pair × Word.Index F₁.dim pair))
      (Word.Index F₁.dim pair) ℂ, (Kin.code ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
      ((Kin.code ⊗ₖ (Kin.frobeniusCup)ᴴ) * Y) = (Kin.code ⊗ₖ (Kin.frobeniusCup)ᴴ) * Y :=
    fun Y => by rw [← Matrix.mul_assoc, l1]
  simp only [Matrix.mul_assoc, l1', l2', l3, l4']
  simpa only [Matrix.mul_assoc] using Kin.frobeniusCup_snake

/-- **The curl of the code is the identity** (for Lemma 17.16): the right curl of the code with its native
cup, the adjoint cap and the self-passage. -/
theorem code_curl :
    rightTensorCurl (η_ (codeRange Φ Kin) (codeRange Φ Kin)ᘁ)
        (Φ.rangeDagger.adjoint (η_ (codeRange Φ Kin) (codeRange Φ Kin)ᘁ))
        (β_ (codeRange Φ Kin) (codeRange Φ Kin)).hom = 𝟙 _ := by
  have gram : cupGram (J := Word.Index F₁.dim (codeRange Φ Kin).obj.X.word)
      (D := Word.Index F₁.dim (codeRange Φ Kin).obj.X.word) (Φ.rread (codeFrobeniusCup Φ Kin)) =
      Obj.read (codeRange Φ Kin).obj.p := Kin.cupGram_frobeniusCup
  have h1 : rightTensorCurl (η_ (codeRange Φ Kin) (codeRange Φ Kin)ᘁ)
      (Φ.rangeDagger.adjoint (η_ (codeRange Φ Kin) (codeRange Φ Kin)ᘁ))
      (β_ (codeRange Φ Kin) (codeRange Φ Kin)).hom =
      rightTensorCurl (codeFrobeniusCup Φ Kin) (Φ.rangeDagger.adjoint (codeFrobeniusCup Φ Kin))
        (β_ (codeRange Φ Kin) (codeRange Φ Kin)).hom := by
    apply TypedFamily.rread_injective
    rw [TypedFamily.rread_rangeCurl, TypedFamily.rread_curl_of_cupGram _ gram]
  have h2 : (β_ (codeRange Φ Kin) (codeRange Φ Kin)).inv ≫ Φ.rangeDagger.adjoint (codeFrobeniusCup Φ Kin) =
      Φ.rangeDagger.adjoint (codeFrobeniusCup Φ Kin) := by
    rw [← Φ.range_braiding_unitary, ← Φ.rangeDagger.adjoint_comp, codeFrobeniusCup_braiding]
  rw [h1, Tensor.Symmetry.rightTensorCurl_eq_bend, h2]
  exact codeFrobeniusCup_snake

end SymPlGH.Evaluation.Symmetric
