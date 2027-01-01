module

public import SymPlGH.Tensor.Symmetry.DiagramValues
public import SymPlGH.Decision.Spaces.Concrete
public import SymPlGH.Decision.Spaces.Symmetric
public import SymPlGH.Decision.Spaces.Ordinary

/-!
# Ordinary matching diagrams

Theorem 13.32: every generator gets an ordinary Hilbert space of its dimension, and on these tagged words only
the linear spans of ordinary matching diagrams are taken.

For dimensions `n : I → ℕ` the letter `(i, b)` is read on `ℂ^{n i}`, the cup of a letter with its
conjugate as `Σ eₓ ⊗ eₓ`, the cap as its transpose and the swap of two letters as the flip
(`matchAlphabet`). The generated maps (`Obj (matchAlphabet n)`) form a symmetric monoidal dagger
category in which these cups are exchanged duals with loop values `n i` (`matchDuals`). The value
of a matching diagram there is its matrix (`read_evalD`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Tensor.Symmetry

universe u v

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces
open scoped Matrix Kronecker
open OrderedCoordinateMatrix

variable {I : Type} (n : I → ℕ)

/-- The ordinary values of the matching generators. -/
def matchRead : {X Y : Word (I × Bool)} → MatchGen I X Y → Word.Mat (fun a : I × Bool => n a.1) X Y
  | _, _, .cup a => coevM (Equiv.refl (Fin (n a.1)))
  | _, _, .cap a => evM (Equiv.refl (Fin (n a.1)))
  | _, _, .flip a b => ofEquiv (Equiv.prodComm (Fin (n a.1)) (Fin (n b.1)))

/-- The alphabet of ordinary matching diagrams. -/
def matchAlphabet : Alphabet (I × Bool) where
  dim a := n a.1
  Gen := MatchGen I
  read := matchRead n

/-- The matching alphabet has letter flips. -/
theorem match_flips : (matchAlphabet n).HasLetterFlips := fun a b =>
  (matchAlphabet n).read_mem (.gen (MatchGen.flip a b))

instance : SymmetricCategory (Obj (matchAlphabet n)) := Obj.symmetric (match_flips n)

/-- The object of a letter. -/
abbrev letterObj (a : I × Bool) : Obj (matchAlphabet n) := ⟨.letter a⟩

/-- A generator as a generated map. -/
def genHom {X Y : Word (I × Bool)} (g : MatchGen I X Y) :
    (⟨X⟩ : Obj (matchAlphabet n)) ⟶ ⟨Y⟩ :=
  Obj.ofMem (matchRead n g) ((matchAlphabet n).read_mem (.gen g))

/-- The cup of a letter. -/
def cupHom (a : I × Bool) :
    𝟙_ (Obj (matchAlphabet n)) ⟶ letterObj n a ⊗ letterObj n (bar a) :=
  genHom n (.cup a)

/-- The cap of a letter. -/
def capHom (a : I × Bool) :
    letterObj n (bar a) ⊗ letterObj n a ⟶ 𝟙_ (Obj (matchAlphabet n)) :=
  genHom n (.cap a)

/-- The cup reads the coevaluation matrix. -/
@[simp] theorem read_cupHom (a : I × Bool) :
    Obj.read (cupHom n a) = coevM (Equiv.refl (Fin (n a.1))) := rfl

/-- The cap reads the evaluation matrix. -/
@[simp] theorem read_capHom (a : I × Bool) :
    Obj.read (capHom n a) = evM (Equiv.refl (Fin (n a.1))) := rfl

section Matrices

variable (m : ℕ)

/-- The coevaluation is invariant under the factor swap. -/
theorem comm_coevM :
    ofEquiv (Equiv.prodComm (Fin m) (Fin m)) * coevM (Equiv.refl (Fin m)) =
      coevM (Equiv.refl (Fin m)) := by
  rw [ofEquiv_mul]
  ext ⟨x, y⟩ u
  simp only [Matrix.submatrix_apply, coevM, Matrix.of_apply, Equiv.refl_apply, id,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  by_cases h : x = y
  · simp [h]
  · simp [h, Ne.symm h]

/-- The evaluation is invariant under the factor swap. -/
theorem evM_comm :
    evM (Equiv.refl (Fin m)) * ofEquiv (Equiv.prodComm (Fin m) (Fin m)) =
      evM (Equiv.refl (Fin m)) := by
  rw [mul_ofEquiv]
  ext u ⟨x, y⟩
  simp only [Matrix.submatrix_apply, evM, Matrix.of_apply, Equiv.refl_apply, id,
    Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  by_cases h : x = y
  · simp [h]
  · simp [h, Ne.symm h]

/-- The evaluation after the coevaluation is the dimension. -/
theorem evM_coevM :
    evM (Equiv.refl (Fin m)) * coevM (Equiv.refl (Fin m)) = (m : ℂ) • (1 : Matrix Unit Unit ℂ) := by
  ext u v
  rw [Matrix.mul_apply]
  have key : ∀ p : Fin m × Fin m,
      evM (Equiv.refl (Fin m)) u p * coevM (Equiv.refl (Fin m)) p v = if p.1 = p.2 then 1 else 0 := by
    intro p
    simp only [evM, coevM, Matrix.of_apply]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl (fun p _ => key p), Fintype.sum_prod_type]
  simp

/-- The zigzag identity holds for the matrices. -/
theorem zag_mat :
    (((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ evM (Equiv.refl (Fin m))) *
        ofEquiv (Equiv.prodAssoc (Fin m) (Fin m) (Fin m))) *
        (coevM (Equiv.refl (Fin m)) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) =
      (ofEquiv (Equiv.prodUnique (Fin m) Unit))ᴴ * ofEquiv (Equiv.uniqueProd (Fin m) Unit) := by
  rw [ofEquiv_adj]
  exact snake_left (Equiv.refl (Fin m))

/-- The other zigzag identity holds for the matrices. -/
theorem zig_mat :
    ((evM (Equiv.refl (Fin m)) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
        (ofEquiv (Equiv.prodAssoc (Fin m) (Fin m) (Fin m)))ᴴ) *
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ coevM (Equiv.refl (Fin m))) =
      (ofEquiv (Equiv.uniqueProd (Fin m) Unit))ᴴ * ofEquiv (Equiv.prodUnique (Fin m) Unit) := by
  rw [ofEquiv_adj, ofEquiv_adj]
  exact snake_right (Equiv.refl (Fin m))

end Matrices

/-- **The ordinary exchanged duals**, with loop values `n i`. -/
def matchDuals : ExchangedDuals (letterObj n) where
  s i := cupHom n (i, true)
  r i := cupHom n (i, false)
  cs i := capHom n (i, false)
  cr i := capHom n (i, true)
  loop i := n i
  exch_cup i := Obj.read_injective (comm_coevM (n i))
  exch_cap i := Obj.read_injective (evM_comm (n i))
  zag_s i := Obj.read_injective (zag_mat (n i))
  zag_r i := Obj.read_injective (zag_mat (n i))
  zig_s i := Obj.read_injective (zig_mat (n i))
  zig_r i := Obj.read_injective (zig_mat (n i))
  loop_s i := Obj.read_injective (evM_coevM (n i))

/-- The matching duals have the cup homs. -/
theorem matchDuals_cup (a : I × Bool) : (matchDuals n).cup a = cupHom n a := by
  obtain ⟨i, b⟩ := a; cases b <;> rfl

/-- The matching duals have the cap homs. -/
theorem matchDuals_cap (a : I × Bool) : (matchDuals n).cap a = capHom n a := by
  obtain ⟨i, b⟩ := a; cases b <;> rfl

/-- The adjoint of the identity coevaluation matrix is the evaluation matrix. -/
theorem coevM_conjTranspose (m : ℕ) :
    (coevM (Equiv.refl (Fin m)))ᴴ = evM (Equiv.refl (Fin m)) := by
  ext u p
  simp only [Matrix.conjTranspose_apply, coevM, evM, Matrix.of_apply]
  split_ifs <;> simp_all

/-- The adjoint of a swap of two letters is the reverse swap. -/
theorem match_adjoint_braid (a b : I × Bool) :
    (Obj.monoidalDagger (matchAlphabet n)).adjoint (β_ (letterObj n a) (letterObj n b)).hom =
      (β_ (letterObj n b) (letterObj n a)).hom := by
  have h : (ofEquiv (Equiv.prodComm (Fin (n a.1)) (Fin (n b.1))))ᴴ =
      ofEquiv (Equiv.prodComm (Fin (n b.1)) (Fin (n a.1))) := by
    rw [ofEquiv_adj]; rfl
  exact Obj.read_injective h

/-- The adjoint of a cup is the crossed cap. -/
theorem match_adjoint_cup (a : I × Bool) :
    (Obj.monoidalDagger (matchAlphabet n)).adjoint ((matchDuals n).cup a) =
      (β_ (letterObj n a) (letterObj n (bar a))).hom ≫ (matchDuals n).cap a := by
  rw [matchDuals_cup, matchDuals_cap]
  have h : (coevM (Equiv.refl (Fin (n a.1))))ᴴ =
      evM (Equiv.refl (Fin (n a.1))) * ofEquiv (Equiv.prodComm (Fin (n a.1)) (Fin (n a.1))) := by
    rw [coevM_conjTranspose, evM_comm]
  exact Obj.read_injective h

/-! ### The value of a diagram is its matrix -/

/-- Transport of a matrix along equalities of its words. -/
def castMat {a b X Y : Word (I × Bool)} (ha : a = X) (hb : b = Y)
    (m : Word.Mat (matchAlphabet n).dim a b) : Word.Mat (matchAlphabet n).dim X Y := by
  subst ha; subst hb; exact m

/-- Casting along reflexivity is the identity. -/
theorem castMat_self {a b : Word (I × Bool)} (ha : a = a) (hb : b = b)
    (m : Word.Mat (matchAlphabet n).dim a b) : castMat n ha hb m = m := rfl

/-- Casting matrices is multiplicative. -/
theorem castMat_mul {a b c X Y Z : Word (I × Bool)} (ha : a = X) (hb : b = Y) (hc : c = Z)
    (f : Word.Mat (matchAlphabet n).dim a b) (g : Word.Mat (matchAlphabet n).dim b c) :
    castMat n ha hc (g * f) = castMat n hb hc g * castMat n ha hb f := by
  subst ha; subst hb; subst hc; rfl

/-- Casting commutes with Kronecker products. -/
theorem castMat_kron {a b c d X Y Z W : Word (I × Bool)} (ha : a = X) (hb : b = Y) (hc : c = Z)
    (hd : d = W) (h1 : Word.tensor a c = Word.tensor X Z) (h2 : Word.tensor b d = Word.tensor Y W)
    (f : Word.Mat (matchAlphabet n).dim a b) (g : Word.Mat (matchAlphabet n).dim c d) :
    castMat n h1 h2 (f ⊗ₖ g) = castMat n ha hb f ⊗ₖ castMat n hc hd g := by
  subst ha; subst hb; subst hc; subst hd; rfl

/-- Casting matrices commutes with the adjoint. -/
theorem castMat_conjTranspose {a b X Y : Word (I × Bool)} (ha : a = X) (hb : b = Y)
    (f : Word.Mat (matchAlphabet n).dim a b) :
    castMat n hb ha fᴴ = (castMat n ha hb f)ᴴ := by
  subst ha; subst hb; rfl

/-- Casting the identity matrix gives the identity. -/
theorem castMat_one {a X : Word (I × Bool)} (ha : a = X) :
    castMat n ha ha (1 : Word.Mat (matchAlphabet n).dim a a) = 1 := by
  subst ha; rfl

/-- Casting the associator matrix gives the associator matrix. -/
theorem castMat_assoc {a b c X Y Z : Word (I × Bool)} (ha : a = X) (hb : b = Y) (hc : c = Z)
    (h1 : Word.tensor (Word.tensor a b) c = Word.tensor (Word.tensor X Y) Z)
    (h2 : Word.tensor a (Word.tensor b c) = Word.tensor X (Word.tensor Y Z)) :
    castMat n h1 h2 (ofEquiv (Equiv.prodAssoc (Word.Index (matchAlphabet n).dim a)
      (Word.Index (matchAlphabet n).dim b) (Word.Index (matchAlphabet n).dim c))) =
      ofEquiv (Equiv.prodAssoc (Word.Index (matchAlphabet n).dim X)
        (Word.Index (matchAlphabet n).dim Y) (Word.Index (matchAlphabet n).dim Z)) := by
  subst ha; subst hb; subst hc; rfl

/-- Casting the left unitor matrix gives the left unitor matrix. -/
theorem castMat_unitL {a X : Word (I × Bool)} (ha : a = X)
    (h1 : Word.tensor Word.empty a = Word.tensor Word.empty X) :
    castMat n h1 ha (ofEquiv (Equiv.uniqueProd (Word.Index (matchAlphabet n).dim a) Unit)) =
      ofEquiv (Equiv.uniqueProd (Word.Index (matchAlphabet n).dim X) Unit) := by
  subst ha; rfl

/-- Casting the right unitor matrix gives the right unitor matrix. -/
theorem castMat_unitR {a X : Word (I × Bool)} (ha : a = X)
    (h1 : Word.tensor a Word.empty = Word.tensor X Word.empty) :
    castMat n h1 ha (ofEquiv (Equiv.prodUnique (Word.Index (matchAlphabet n).dim a) Unit)) =
      ofEquiv (Equiv.prodUnique (Word.Index (matchAlphabet n).dim X) Unit) := by
  subst ha; rfl

/-- The word of the object built from a word of letters is that word. -/
theorem word_eq : ∀ X : Word (I × Bool), (wordObj (letterObj n) X).word = X
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => by
    show Word.tensor (wordObj (letterObj n) X).word (wordObj (letterObj n) Y).word = _
    rw [word_eq X, word_eq Y]

/-- **The value of a matching diagram in the matching category is its matrix.** -/
theorem read_evalD : ∀ {X Y : Word (I × Bool)} (E : Diagram (MatchGen I) X Y),
    castMat n (word_eq n X) (word_eq n Y)
      (Obj.read (evalD (matchDuals n) (Obj.monoidalDagger (matchAlphabet n)) E)) =
      (matchAlphabet n).read' E := by
  intro X Y E
  induction E with
  | gen g =>
    cases g with
    | cup a =>
      simp only [evalD, MatchGen.eval]
      rw [matchDuals_cup]
      exact castMat_self n _ _ _
    | cap a =>
      simp only [evalD, MatchGen.eval]
      rw [matchDuals_cap]
      exact castMat_self n _ _ _
    | flip a b =>
      simp only [evalD, MatchGen.eval]
      exact castMat_self n _ _ _
  | id X =>
    simp only [evalD, Obj.read_id]
    exact castMat_one n _
  | assoc X Y Z =>
    simp only [evalD]
    exact castMat_assoc n (word_eq n X) (word_eq n Y) (word_eq n Z) _ _
  | unitL X =>
    simp only [evalD]
    exact castMat_unitL n (word_eq n X) _
  | unitR X =>
    simp only [evalD]
    exact castMat_unitR n (word_eq n X) _
  | comp g h ihg ihh =>
    simp only [evalD, Obj.read_comp]
    rw [castMat_mul n _ (word_eq n _) _, ihg, ihh]
    rfl
  | tensor g h ihg ihh =>
    simp only [evalD, Obj.read_tensorHom]
    refine (castMat_kron n (word_eq n _) (word_eq n _) (word_eq n _) (word_eq n _) _ _ _ _).trans ?_
    rw [ihg, ihh]
    rfl
  | adjoint g ih =>
    simp only [evalD, Obj.read_dagger]
    rw [castMat_conjTranspose n (word_eq n _) (word_eq n _), ih]
    rfl

/-- **Closed matching diagrams take their matrix value** in any symmetric dagger category with
exchanged duals of loop values `n i`. -/
theorem evalD_closed_matrix {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
    [MonoidalLinear ℂ C] {V : I × Bool → C} (D : ExchangedDuals V) (d : MonoidalDagger C)
    (hloop : ∀ i, D.loop i = n i)
    (hβ : ∀ a b : I × Bool, d.adjoint (β_ (V a) (V b)).hom = (β_ (V b) (V a)).hom)
    (hc : ∀ a : I × Bool, d.adjoint (D.cup a) = (β_ (V a) (V (bar a))).hom ≫ D.cap a)
    (E : Diagram (MatchGen I) .empty .empty) :
    evalD D d E = (matchAlphabet n).read' E () () • 𝟙 _ := by
  obtain ⟨c, h₁, h₂⟩ := evalD_closed (D₁ := D) (D₂ := matchDuals n) (funext hloop) d
    (Obj.monoidalDagger (matchAlphabet n)) hβ (match_adjoint_braid n) hc (match_adjoint_cup n) E
  have h := read_evalD n E
  rw [h₂] at h
  have h' : c • (1 : Matrix Unit Unit ℂ) = (matchAlphabet n).read' E := h
  rw [h₁, ← h']
  simp
end SymPlGH.Tensor.Symmetry
