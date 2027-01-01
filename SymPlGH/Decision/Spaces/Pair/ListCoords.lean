module

public import SymPlGH.Decision.Spaces.Pair.ListRealization
public import SymPlGH.Evaluation.Symmetric.Fibre
public import SymPlGH.Decision.Spaces.Pair.UnitaryMatrices

/-!
# The super fibre of the words of lists, in coordinates

See Lemma 15.17 (the faithful symmetric `*`-functor `ω` into super Hilbert spaces),
Section 15 and Lemma 13.19 (the coordinate rule).

For a realization `L` of the lists of letters (`ListRealization`) and a unitary super fibre `ω` of the ranges of
central words:

* a map `f : obj U → obj V` is read as the matrix `L.psi ω f = ω(lift f)`, functorially, injectively and compatibly
  with the adjoint; the identification of the fibre of a concatenation with the tensor product of the fibres,
  `L.Kmat ω U U' = ω(cT U U') J`, is unitary, the reading of a tensor product is the Kronecker product conjugated by
  it (`ListRealization.psi_tensor`), and it is associative on a word beginning with one letter
  (`ListRealization.Kmat_assoc`);
* given coordinates of the words (`WordCoordinates`: a finite type for every list, split letter by letter) and
  unitary coordinates `Wa a` of the fibre of every letter, the fibre of a word gets the coordinates
  `L.Wword ω K Wa U`, built letter by letter through `Kmat`: unitary and multiplicative for concatenations
  (`ListRealization.Wword_append`). The coordinate reading `L.Phi ω K Wa f = Wword V · ω(f) · Wword Uᴴ` is
  functorial, carries adjoints to conjugate transposes and tensor products to Kronecker products on the
  concatenated coordinates (`ListRealization.Phi_tensor`), and is injective.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents Matrix
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Evaluation.Symmetric OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Detectors.Retracts (wordRange)
open scoped Kronecker

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

/-- Taking rows of a product is taking rows of the left factor. -/
theorem submatrix_mul_id {l m n p : Type*} [Fintype n] (M : Matrix m n ℂ) (N : Matrix n p ℂ) (r : l → m) :
    (M * N).submatrix r id = M.submatrix r id * N := by
  ext i j
  simp [Matrix.mul_apply]

/-- The reading of a tensor product in a unitary super fibre. -/
theorem _root_.SymPlGH.Evaluation.Symmetric.UnitarySuperFibre.map_tensorHom_eq {B : Type u} [Category.{v} B]
    [MonoidalCategory B] [SymmetricCategory B] [Preadditive B] [Linear ℂ B] [MonoidalPreadditive B]
    [MonoidalLinear ℂ B] {e : MonoidalDagger B} (ω : UnitarySuperFibre B e) {A A' P P' : B} (f : A ⟶ P)
    (g : A' ⟶ P') : ω.map (f ⊗ₘ g) = ω.J P P' * (ω.map f ⊗ₖ ω.map g) * (ω.J A A')ᴴ := by
  rw [← ω.j_natural, Matrix.mul_assoc, (ω.j_unitary A A').2, Matrix.mul_one]

/-! ### Coordinates of words -/

/-- **Coordinates of the words in coordinates of the letters**: a finite type for every list, one point on the
empty list, and the coordinates of `a :: l` split into those of `a` and those of `l`. -/
structure WordCoordinates {Λ : Type} (S : Λ → Type) where
  /-- The coordinates of a list. -/
  W : List Λ → Type
  [fintype : ∀ l, Fintype (W l)]
  [decEq : ∀ l, DecidableEq (W l)]
  /-- One point on the empty list. -/
  nil : W [] ≃ Unit
  /-- The coordinates of a letter followed by a list. -/
  cons : ∀ a l, W (a :: l) ≃ S a × W l

attribute [instance] WordCoordinates.fintype WordCoordinates.decEq

namespace WordCoordinates

variable {Λ : Type} {S : Λ → Type} (K : WordCoordinates S)

/-- **The coordinates of a concatenation** of lists. -/
def appendEquiv : ∀ u u' : List Λ, K.W (u ++ u') ≃ K.W u × K.W u'
  | [], u' => (Equiv.punitProd (K.W u')).symm.trans (Equiv.prodCongr K.nil.symm (Equiv.refl _))
  | a :: u, u' => (K.cons a (u ++ u')).trans ((Equiv.prodCongr (Equiv.refl _) (appendEquiv u u')).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (K.cons a u).symm (Equiv.refl _))))

end WordCoordinates

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {D : Λ → C} {d : MonoidalDagger C}

namespace ListRealization

/-! ### The reading of maps of lists -/

section Reading

variable (L : ListRealization D) {Z : CentralLetters D d}
  (ω : UnitarySuperFibre (CentralRanges Z) (DaggerKaroubi.monoidalDagger (centralDagger Z)))

/-- The dimension of the fibre of the word of a list. -/
abbrev nn (U : List Λ) : ℕ := ω.n (wordRange Z (treeOf U))

/-- The empty list has one coordinate. -/
theorem nn_nil : nn ω ([] : List Λ) = 1 := ω.unit_dim

/-- **The reading of a map of lists** in the fibre. -/
def psi {U V : List Λ} (f : L.obj U ⟶ L.obj V) : Matrix (Fin (nn ω V)) (Fin (nn ω U)) ℂ :=
  ω.map (L.lift Z f)

/-- The coordinate matrix of a composite is the product of the matrices in reverse order. -/
theorem psi_comp {U V W : List Λ} (f : L.obj U ⟶ L.obj V) (g : L.obj V ⟶ L.obj W) :
    L.psi ω (f ≫ g) = L.psi ω g * L.psi ω f := by
  rw [psi, lift_comp, ω.map_comp]; rfl

/-- The coordinate matrix of an identity is the identity matrix. -/
theorem psi_id (U : List Λ) : L.psi ω (𝟙 (L.obj U)) = 1 := by
  rw [psi, lift_id, ω.map_id]

/-- The coordinate matrix of an adjoint is the conjugate transpose. -/
theorem psi_adjoint {U V : List Λ} (f : L.obj U ⟶ L.obj V) : L.psi ω (d.adjoint f) = (L.psi ω f)ᴴ := by
  rw [psi, lift_adjoint, ω.map_adjoint]; rfl

/-- Coordinate matrices determine maps. -/
theorem psi_injective {U V : List Λ} {f g : L.obj U ⟶ L.obj V} (h : L.psi ω f = L.psi ω g) : f = g :=
  L.lift_injective Z (ω.injective h)

/-- The reading as a linear map. -/
def psiL (U V : List Λ) : (L.obj U ⟶ L.obj V) →ₗ[ℂ] Matrix (Fin (nn ω V)) (Fin (nn ω U)) ℂ :=
  ω.map.comp (L.liftL Z U V)

/-- The linear coordinate map is the coordinate matrix. -/
theorem psiL_apply {U V : List Λ} (f : L.obj U ⟶ L.obj V) : L.psiL ω U V f = L.psi ω f := rfl

/-- **The identification of the fibre of a concatenation** with the tensor product of the fibres. -/
def Kmat (U U' : List Λ) : Matrix (Fin (nn ω (U ++ U'))) (Fin (nn ω U) × Fin (nn ω U')) ℂ :=
  ω.map (L.cT Z U U') * ω.J (wordRange Z (treeOf U)) (wordRange Z (treeOf U'))

/-- The image of the tensor identification is unitary. -/
theorem map_cT_unitary (U U' : List Λ) :
    (ω.map (L.cT Z U U'))ᴴ * ω.map (L.cT Z U U') = 1 ∧ ω.map (L.cT Z U U') * (ω.map (L.cT Z U U'))ᴴ = 1 := by
  rw [← ω.map_adjoint, adjoint_cT, ← ω.map_comp, ← ω.map_comp, cT_cTinv, cTinv_cT, ω.map_id, ω.map_id]
  exact ⟨rfl, rfl⟩

/-- The tensor matrix is unitary. -/
theorem Kmat_unitary (U U' : List Λ) :
    (L.Kmat ω U U')ᴴ * L.Kmat ω U U' = 1 ∧ L.Kmat ω U U' * (L.Kmat ω U U')ᴴ = 1 := by
  obtain ⟨c1, c2⟩ := L.map_cT_unitary ω U U'
  obtain ⟨j1, j2⟩ := ω.j_unitary (wordRange Z (treeOf U)) (wordRange Z (treeOf U'))
  unfold Kmat
  rw [conjTranspose_mul]
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (ω.map _), c1, Matrix.one_mul, j1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ω.J _ _), j2, Matrix.one_mul, c2]

/-- **The reading of a tensor product** is the Kronecker product conjugated by the identifications. -/
theorem psi_tensor {U V U' V' : List Λ} (f : L.obj U ⟶ L.obj V) (g : L.obj U' ⟶ L.obj V') :
    L.psi ω (U := U ++ U') (V := V ++ V')
        (eqToHom (L.obj_append U U').symm ≫ (f ⊗ₘ g) ≫ eqToHom (L.obj_append V V')) =
      L.Kmat ω V V' * (L.psi ω f ⊗ₖ L.psi ω g) * (L.Kmat ω U U')ᴴ := by
  rw [psi, lift_tensor, ω.map_comp, ω.map_comp, ω.map_tensorHom_eq, ← adjoint_cT, ω.map_adjoint]
  unfold Kmat
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rfl

/-- **The identifications are associative** on a word beginning with one letter. -/
theorem Kmat_assoc (a : Λ) (B B' : List Λ) :
    L.Kmat ω [a] (B ++ B') * ((1 : Matrix (Fin (nn ω [a])) (Fin (nn ω [a])) ℂ) ⊗ₖ L.Kmat ω B B') =
      L.Kmat ω ([a] ++ B) B' * (L.Kmat ω [a] B ⊗ₖ (1 : Matrix (Fin (nn ω B')) (Fin (nn ω B')) ℂ)) *
        ofEquiv (Equiv.prodAssoc (Fin (nn ω [a])) (Fin (nn ω B)) (Fin (nn ω B'))).symm := by
  have hJ := ω.J_assoc (wordRange Z (treeOf [a])) (wordRange Z (treeOf B)) (wordRange Z (treeOf B'))
  have hJ' : ω.J (wordRange Z (treeOf [a])) (wordRange Z (treeOf B) ⊗ wordRange Z (treeOf B')) *
      ((1 : Matrix (Fin (nn ω [a])) (Fin (nn ω [a])) ℂ) ⊗ₖ
        ω.J (wordRange Z (treeOf B)) (wordRange Z (treeOf B'))) =
      ω.map (α_ (wordRange Z (treeOf [a])) (wordRange Z (treeOf B)) (wordRange Z (treeOf B'))).hom *
        ω.J (wordRange Z (treeOf [a]) ⊗ wordRange Z (treeOf B)) (wordRange Z (treeOf B')) *
        (ω.J (wordRange Z (treeOf [a])) (wordRange Z (treeOf B)) ⊗ₖ
          (1 : Matrix (Fin (nn ω B')) (Fin (nn ω B')) ℂ)) *
          ofEquiv (Equiv.prodAssoc (Fin (nn ω [a])) (Fin (nn ω B)) (Fin (nn ω B'))).symm := by
    rw [hJ, Matrix.mul_assoc, ofEquiv_trans, Equiv.symm_trans_self, ofEquiv_refl, Matrix.mul_one]
  have n1 := ω.j_natural (𝟙 (wordRange Z (treeOf [a]))) (L.cT Z B B')
  have n2 := ω.j_natural (L.cT Z [a] B) (𝟙 (wordRange Z (treeOf B')))
  rw [ω.map_id] at n1 n2
  have e1 : (1 : Matrix (Fin (nn ω [a])) (Fin (nn ω [a])) ℂ) ⊗ₖ L.Kmat ω B B' =
      ((1 : Matrix (Fin (nn ω [a])) (Fin (nn ω [a])) ℂ) ⊗ₖ ω.map (L.cT Z B B')) *
        ((1 : Matrix (Fin (nn ω [a])) (Fin (nn ω [a])) ℂ) ⊗ₖ
          ω.J (wordRange Z (treeOf B)) (wordRange Z (treeOf B'))) := by
    rw [Kmat, ← mul_kronecker_mul, Matrix.one_mul]
  have e2 : L.Kmat ω [a] B ⊗ₖ (1 : Matrix (Fin (nn ω B')) (Fin (nn ω B')) ℂ) =
      (ω.map (L.cT Z [a] B) ⊗ₖ (1 : Matrix (Fin (nn ω B')) (Fin (nn ω B')) ℂ)) *
        (ω.J (wordRange Z (treeOf [a])) (wordRange Z (treeOf B)) ⊗ₖ
          (1 : Matrix (Fin (nn ω B')) (Fin (nn ω B')) ℂ)) := by
    rw [Kmat, ← mul_kronecker_mul, Matrix.one_mul]
  have key := congrArg ω.map (L.assoc_cT Z a B B')
  simp only [ω.map_comp] at key
  rw [e1, e2]
  unfold Kmat
  calc ω.map (L.cT Z [a] (B ++ B')) * ω.J (wordRange Z (treeOf [a])) (wordRange Z (treeOf (B ++ B'))) *
        (((1 : Matrix (Fin (nn ω [a])) (Fin (nn ω [a])) ℂ) ⊗ₖ ω.map (L.cT Z B B')) *
          ((1 : Matrix (Fin (nn ω [a])) (Fin (nn ω [a])) ℂ) ⊗ₖ
            ω.J (wordRange Z (treeOf B)) (wordRange Z (treeOf B'))))
      = ω.map (L.cT Z [a] (B ++ B')) * (ω.J (wordRange Z (treeOf [a])) (wordRange Z (treeOf (B ++ B'))) *
          ((1 : Matrix (Fin (nn ω [a])) (Fin (nn ω [a])) ℂ) ⊗ₖ ω.map (L.cT Z B B'))) *
          ((1 : Matrix (Fin (nn ω [a])) (Fin (nn ω [a])) ℂ) ⊗ₖ
            ω.J (wordRange Z (treeOf B)) (wordRange Z (treeOf B'))) := by
        simp only [Matrix.mul_assoc]
    _ = ω.map (L.cT Z [a] (B ++ B')) * ω.map (wordRange Z (treeOf [a]) ◁ L.cT Z B B') *
          (ω.J (wordRange Z (treeOf [a])) (wordRange Z (treeOf B) ⊗ wordRange Z (treeOf B')) *
          ((1 : Matrix (Fin (nn ω [a])) (Fin (nn ω [a])) ℂ) ⊗ₖ
            ω.J (wordRange Z (treeOf B)) (wordRange Z (treeOf B')))) := by
        rw [← n1, ← MonoidalCategory.id_tensorHom]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hJ']
        simp only [← Matrix.mul_assoc]
        rw [key, ← MonoidalCategory.tensorHom_id]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (ω.map (L.cT Z [a] B ⊗ₘ 𝟙 (wordRange Z (treeOf B')))), n2]
        simp only [Matrix.mul_assoc]

/-- The tensor matrix of the empty list and `U` is a permutation matrix. -/
theorem Kmat_nil_left (U : List Λ) :
    L.Kmat ω [] U = ofEquiv ((Equiv.prodCongr (finCongr (nn_nil ω)) (Equiv.refl _)).trans
      (Equiv.uniqueProd (Fin (nn ω U)) (Fin 1))) := by
  rw [Kmat, cT_nil_left]
  exact ω.J_unitLeft (wordRange Z (treeOf U))

end Reading

/-! ### Coordinates of the fibres of words -/

section Coordinates

variable (L : ListRealization D) {Z : CentralLetters D d}
  (ω : UnitarySuperFibre (CentralRanges Z) (DaggerKaroubi.monoidalDagger (centralDagger Z)))
  {S : Λ → Type} [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)] (K : WordCoordinates S)

/-- The coordinate of the fibre of the empty word. -/
def Wnil : Matrix (K.W []) (Fin (nn ω ([] : List Λ))) ℂ := Matrix.of fun _ _ => 1

/-- The empty word unitary is unitary. -/
theorem Wnil_unitary : (Wnil ω K)ᴴ * Wnil ω K = 1 ∧ Wnil ω K * (Wnil ω K)ᴴ = 1 := by
  have hs : ∀ i j : Fin (nn ω ([] : List Λ)), i = j := fun i j => by
    have := nn_nil ω (Λ := Λ)
    exact Fin.ext (by omega)
  have hr : ∀ r r' : K.W [], r = r' := fun r r' => K.nil.injective (Subsingleton.elim _ _)
  have cW : (Finset.univ : Finset (K.W [])).card = 1 := by
    rw [Finset.card_univ, Fintype.card_congr K.nil, Fintype.card_unit]
  have cF : (Finset.univ : Finset (Fin (nn ω ([] : List Λ)))).card = 1 := by
    rw [Finset.card_univ, Fintype.card_fin, nn_nil]
  constructor
  · ext i j
    simp only [Wnil, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, star_one, mul_one, Finset.sum_const,
      cW, one_smul, Matrix.one_apply, hs i j, ite_true]
  · ext r r'
    simp only [Wnil, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, star_one, mul_one, Finset.sum_const,
      cF, one_smul, Matrix.one_apply, hr r r', ite_true]

variable (Wa : ∀ a : Λ, Matrix (S a) (Fin (nn ω [a])) ℂ)

/-- **The coordinates of the fibre of a word**, letter by letter through the identifications `Kmat`. -/
def Wword : ∀ U : List Λ, Matrix (K.W U) (Fin (nn ω U)) ℂ
  | [] => Wnil ω K
  | a :: U => (Wa a ⊗ₖ Wword U).submatrix (K.cons a U) id * (L.Kmat ω [a] U)ᴴ

variable {Wa}

/-- If every letter unitary is unitary, so is every word unitary. -/
theorem Wword_unitary (hWa : ∀ a, (Wa a)ᴴ * Wa a = 1 ∧ Wa a * (Wa a)ᴴ = 1) : ∀ U : List Λ,
    (L.Wword ω K Wa U)ᴴ * L.Wword ω K Wa U = 1 ∧ L.Wword ω K Wa U * (L.Wword ω K Wa U)ᴴ = 1
  | [] => Wnil_unitary ω K
  | a :: U => unitary_mul (unitary_submatrix (unitary_kron (hWa a) (Wword_unitary hWa U)) (K.cons a U))
      (unitary_conjTranspose (L.Kmat_unitary ω [a] U))

/-- **The coordinates of a concatenation** are the tensor products of the coordinates, through `Kmat`. -/
theorem Wword_append : ∀ U U' : List Λ,
    L.Wword ω K Wa (U ++ U') =
      (L.Wword ω K Wa U ⊗ₖ L.Wword ω K Wa U').submatrix (K.appendEquiv U U') id * (L.Kmat ω U U')ᴴ
  | [], U' => by
    rw [Kmat_nil_left, ofEquiv_adj, mul_ofEquiv]
    ext r k
    simp [Wword, Wnil, WordCoordinates.appendEquiv]
  | a :: U, U' => by
    have ih := Wword_append U U'
    have hA := L.Kmat_assoc ω a U U'
    change (Wa a ⊗ₖ L.Wword ω K Wa (U ++ U')).submatrix (K.cons a (U ++ U')) id * (L.Kmat ω [a] (U ++ U'))ᴴ = _
    rw [ih]
    have e1 : Wa a ⊗ₖ ((L.Wword ω K Wa U ⊗ₖ L.Wword ω K Wa U').submatrix (K.appendEquiv U U') id *
        (L.Kmat ω U U')ᴴ) = (Wa a ⊗ₖ (L.Wword ω K Wa U ⊗ₖ L.Wword ω K Wa U').submatrix (K.appendEquiv U U') id) *
          ((1 : Matrix (Fin (nn ω [a])) (Fin (nn ω [a])) ℂ) ⊗ₖ (L.Kmat ω U U')ᴴ) := by
      rw [← mul_kronecker_mul, Matrix.mul_one]
    have e2 : ((1 : Matrix (Fin (nn ω [a])) (Fin (nn ω [a])) ℂ) ⊗ₖ (L.Kmat ω U U')ᴴ) *
        (L.Kmat ω [a] (U ++ U'))ᴴ = ofEquiv (Equiv.prodAssoc (Fin (nn ω [a])) (Fin (nn ω U)) (Fin (nn ω U'))) *
          ((L.Kmat ω [a] U)ᴴ ⊗ₖ (1 : Matrix (Fin (nn ω U')) (Fin (nn ω U')) ℂ)) * (L.Kmat ω ([a] ++ U) U')ᴴ := by
      have h := congrArg conjTranspose hA
      simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, ofEquiv_adj,
        Equiv.symm_symm] at h
      rw [h, Matrix.mul_assoc]
    have e3 : ((Wa a ⊗ₖ L.Wword ω K Wa U).submatrix (K.cons a U) id * (L.Kmat ω [a] U)ᴴ) ⊗ₖ L.Wword ω K Wa U' =
        ((Wa a ⊗ₖ L.Wword ω K Wa U).submatrix (K.cons a U) id ⊗ₖ L.Wword ω K Wa U') *
          ((L.Kmat ω [a] U)ᴴ ⊗ₖ (1 : Matrix (Fin (nn ω U')) (Fin (nn ω U')) ℂ)) := by
      rw [← mul_kronecker_mul, Matrix.mul_one]
    change _ = (((Wa a ⊗ₖ L.Wword ω K Wa U).submatrix (K.cons a U) id * (L.Kmat ω [a] U)ᴴ) ⊗ₖ
      L.Wword ω K Wa U').submatrix (K.appendEquiv (a :: U) U') id * (L.Kmat ω ([a] ++ U) U')ᴴ
    rw [e1, e3, submatrix_mul_id, submatrix_mul_id, Matrix.mul_assoc _ _ (L.Kmat ω [a] (U ++ U'))ᴴ, e2]
    simp only [← Matrix.mul_assoc]
    congr 2
    rw [mul_ofEquiv]
    ext r x
    rcases x with ⟨⟨i, j⟩, k⟩
    simp [WordCoordinates.appendEquiv, Matrix.kroneckerMap_apply, mul_assoc]

variable (Wa) in
/-- **The coordinate reading of a map of lists**. -/
def Phi {U V : List Λ} (f : L.obj U ⟶ L.obj V) : Matrix (K.W V) (K.W U) ℂ :=
  L.Wword ω K Wa V * L.psi ω f * (L.Wword ω K Wa U)ᴴ

variable (Wa) in
/-- The coordinate reading as a linear map. -/
def PhiL (U V : List Λ) : (L.obj U ⟶ L.obj V) →ₗ[ℂ] Matrix (K.W V) (K.W U) ℂ where
  toFun := L.Phi ω K Wa
  map_add' f g := by
    simp only [Phi, ← psiL_apply, map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c f := by
    simp only [Phi, ← psiL_apply, map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- The linear map `PhiL` is `Phi`. -/
theorem PhiL_apply {U V : List Λ} (f : L.obj U ⟶ L.obj V) : L.PhiL ω K Wa U V f = L.Phi ω K Wa f := rfl

variable (hWa : ∀ a, (Wa a)ᴴ * Wa a = 1 ∧ Wa a * (Wa a)ᴴ = 1)
include hWa

/-- `Phi` of a composite is the product in reverse order. -/
theorem Phi_comp {U V W : List Λ} (f : L.obj U ⟶ L.obj V) (g : L.obj V ⟶ L.obj W) :
    L.Phi ω K Wa (f ≫ g) = L.Phi ω K Wa g * L.Phi ω K Wa f := by
  unfold Phi
  rw [psi_comp]
  have h := (L.Wword_unitary ω K hWa V).1
  calc L.Wword ω K Wa W * (L.psi ω g * L.psi ω f) * (L.Wword ω K Wa U)ᴴ
      = L.Wword ω K Wa W * L.psi ω g * ((L.Wword ω K Wa V)ᴴ * L.Wword ω K Wa V) * L.psi ω f *
          (L.Wword ω K Wa U)ᴴ := by
        rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- `Phi` of an identity is the identity matrix. -/
theorem Phi_id (U : List Λ) : L.Phi ω K Wa (𝟙 (L.obj U)) = 1 := by
  rw [Phi, psi_id, Matrix.mul_one, (L.Wword_unitary ω K hWa U).2]

omit hWa in
/-- `Phi` of an adjoint is the conjugate transpose. -/
theorem Phi_adjoint {U V : List Λ} (f : L.obj U ⟶ L.obj V) :
    L.Phi ω K Wa (d.adjoint f) = (L.Phi ω K Wa f)ᴴ := by
  rw [Phi, Phi, psi_adjoint]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- `Phi` determines maps. -/
theorem Phi_injective {U V : List Λ} {f g : L.obj U ⟶ L.obj V} (h : L.Phi ω K Wa f = L.Phi ω K Wa g) :
    f = g := by
  apply L.psi_injective ω
  have hV := (L.Wword_unitary ω K hWa V).1
  have hU := (L.Wword_unitary ω K hWa U).1
  have e : ∀ k : L.obj U ⟶ L.obj V,
      L.psi ω k = (L.Wword ω K Wa V)ᴴ * L.Phi ω K Wa k * L.Wword ω K Wa U := fun k => by
    unfold Phi
    simp only [← Matrix.mul_assoc]
    rw [hV, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one]
  rw [e f, e g, h]

omit hWa in
/-- Taking rows and columns of a triple product is taking rows of the left and columns of the right
    factor. -/
theorem submatrix_mul_mul_submatrix {l m n o p q : Type*} [Fintype m] [Fintype o] (A : Matrix m n ℂ)
    (B : Matrix n o ℂ) [Fintype n] (M : Matrix o p ℂ) (r : l → m) (c : q → p) :
    A.submatrix r id * B * M.submatrix id c = (A * B * M).submatrix r c := by
  ext i j; simp [Matrix.mul_apply]

omit hWa in
/-- **The coordinate reading of a tensor product** is the Kronecker product on the concatenated coordinates. -/
theorem Phi_tensor {U V U' V' : List Λ} (f : L.obj U ⟶ L.obj V) (g : L.obj U' ⟶ L.obj V') :
    L.Phi ω K Wa (U := U ++ U') (V := V ++ V')
        (eqToHom (L.obj_append U U').symm ≫ (f ⊗ₘ g) ≫ eqToHom (L.obj_append V V')) =
      (L.Phi ω K Wa f ⊗ₖ L.Phi ω K Wa g).submatrix (K.appendEquiv V V') (K.appendEquiv U U') := by
  unfold Phi
  rw [psi_tensor, Wword_append, Wword_append]
  have kV := (L.Kmat_unitary ω V V').1
  have kU := (L.Kmat_unitary ω U U').1
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_submatrix]
  calc (L.Wword ω K Wa V ⊗ₖ L.Wword ω K Wa V').submatrix (K.appendEquiv V V') id * (L.Kmat ω V V')ᴴ *
        (L.Kmat ω V V' * (L.psi ω f ⊗ₖ L.psi ω g) * (L.Kmat ω U U')ᴴ) *
        (L.Kmat ω U U' * ((L.Wword ω K Wa U ⊗ₖ L.Wword ω K Wa U')ᴴ).submatrix id (K.appendEquiv U U'))
      = (L.Wword ω K Wa V ⊗ₖ L.Wword ω K Wa V').submatrix (K.appendEquiv V V') id *
          ((L.Kmat ω V V')ᴴ * L.Kmat ω V V') * (L.psi ω f ⊗ₖ L.psi ω g) * ((L.Kmat ω U U')ᴴ * L.Kmat ω U U') *
          ((L.Wword ω K Wa U ⊗ₖ L.Wword ω K Wa U')ᴴ).submatrix id (K.appendEquiv U U') := by
        simp only [Matrix.mul_assoc]
    _ = ((L.Wword ω K Wa V * L.psi ω f * (L.Wword ω K Wa U)ᴴ) ⊗ₖ
          (L.Wword ω K Wa V' * L.psi ω g * (L.Wword ω K Wa U')ᴴ)).submatrix
          (K.appendEquiv V V') (K.appendEquiv U U') := by
        rw [kV, kU, Matrix.mul_one, Matrix.mul_one, submatrix_mul_mul_submatrix, conjTranspose_kronecker,
          ← mul_kronecker_mul, ← mul_kronecker_mul]

end Coordinates

end ListRealization

end SymPlGH.Decision.Spaces.Pair
