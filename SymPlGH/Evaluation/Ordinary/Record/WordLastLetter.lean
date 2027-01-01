module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutGradeFibre

/-!
# A family of letter morphisms acting at the last letter of a word

See Lemma 17.27.

For a family `H` of endomorphisms of the readings of the letters, `wordLast R H X` acts on the reading of a
right-nested word `X` by `H` at its last letter, beside the identities of the letters before it, through the tensor
comparisons of the reading. It is defined on all words at once, so it commutes with the transports along equalities of
words (`eqToHom_wordLast`). On the fibres its operator is the operator at the last position of the word
(`shapeAt_wordLast`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open Matrix
open scoped Matrix Kronecker

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {L : Type} {F : Alphabet L} (R : GeneratedReading d F)

/-- **A family of letter morphisms acting at the last letter of a right-nested word**, beside the identities of the
letters before it, through the tensor comparisons. -/
def wordLast (H : ∀ a : L, R.w (.letter a) ⟶ R.w (.letter a)) : ∀ X : Word L, R.w X ⟶ R.w X
  | .tensor (.letter a) .empty => (R.e _ _).hom ≫ (H a ⊗ₘ 𝟙 _) ≫ (R.e _ _).inv
  | .tensor _ Y => (R.e _ _).hom ≫ (𝟙 _ ⊗ₘ wordLast H Y) ≫ (R.e _ _).inv
  | _ => 𝟙 _

variable (H : ∀ a : L, R.w (.letter a) ⟶ R.w (.letter a))

/-- The action at the last letter of the one-letter word `a` is `H a ⊗ 𝟙` conjugated by `R.e`. -/
theorem wordLast_one (a : L) :
    wordLast R H (.tensor (.letter a) .empty) = (R.e _ _).hom ≫ (H a ⊗ₘ 𝟙 _) ≫ (R.e _ _).inv := by
  rw [wordLast]

/-- The action at the last letter of `X ⊗ (Y ⊗ Z)` acts on `Y ⊗ Z`. -/
theorem wordLast_cons (X Y Z : Word L) :
    wordLast R H (.tensor X (.tensor Y Z)) =
      (R.e _ _).hom ≫ (𝟙 _ ⊗ₘ wordLast R H (.tensor Y Z)) ≫ (R.e _ _).inv := by
  cases X <;> rw [wordLast] <;> simp

/-- The action at the last letter commutes with the transports along equalities of words. -/
theorem eqToHom_wordLast {X Y : Word L} (h : X = Y) :
    eqToHom (congrArg R.w h) ≫ wordLast R H Y = wordLast R H X ≫ eqToHom (congrArg R.w h) := by
  subst h
  simp

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (Pl : PointedLabels d Lab) {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Pp : PlainPalette (R.regularFibre Pl) line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)

/-- **The operator at the last position of a word of the fibres of a family of letter morphisms is the fibre of the
family acting at the last letter.** -/
theorem shapeAt_wordLast (x : Fin n) :
    ∀ (ls : List (Fin n)) (a c : Lab),
      shapeAt Pp.fibre σ (fun y a b => R.fibreMor Pl (H (σ y)) a b) (ls ++ [x]) ls.length a c =
        R.fibreMor Pl (wordLast R H (ofList σ (ls ++ [x]))) a c
  | [], a, c => by
    have e2 : (fun a b => (1 : Matrix (Pp.fibre.Idx (ofList σ []) a b) (Pp.fibre.Idx (ofList σ []) a b) ℂ)) =
        fun a b => R.fibreMor Pl (𝟙 (R.w (ofList σ []))) a b :=
      funext fun a => funext fun b => (R.fibreMor_id Pl _ a b).symm
    change _ = R.fibreMor Pl (wordLast R H (.tensor (.letter (σ x)) .empty)) a c
    rw [wordLast_one]
    refine Eq.trans ?_ (fibreMor_tensorHom R Pl Pp _ _ a c).symm
    simp only [List.nil_append, List.length_nil, shapeAt]
    rw [e2]
  | y :: ls, a, c => by
    have e1 : shapeAt Pp.fibre σ (fun y a b => R.fibreMor Pl (H (σ y)) a b) (ls ++ [x]) ls.length =
        fun a b => R.fibreMor Pl (wordLast R H (ofList σ (ls ++ [x]))) a b :=
      funext fun a => funext fun b => shapeAt_wordLast x ls a b
    have e2 : (fun a b => (1 : Matrix (Pp.fibre.Idx (.letter (σ y)) a b) (Pp.fibre.Idx (.letter (σ y)) a b) ℂ)) =
        fun a b => R.fibreMor Pl (𝟙 (R.w (.letter (σ y)))) a b :=
      funext fun a => funext fun b => (R.fibreMor_id Pl _ a b).symm
    have hw : wordLast R H (ofList σ (y :: ls ++ [x])) =
        (R.e _ _).hom ≫ (𝟙 _ ⊗ₘ wordLast R H (ofList σ (ls ++ [x]))) ≫ (R.e _ _).inv := by
      cases ls with
      | nil => exact wordLast_cons R H _ _ _
      | cons z ls => exact wordLast_cons R H _ _ _
    rw [hw]
    refine Eq.trans ?_ (fibreMor_tensorHom R Pl Pp _ _ a c).symm
    have e3 : shapeAt Pp.fibre σ (fun y a b => R.fibreMor Pl (H (σ y)) a b) (y :: ls ++ [x]) (y :: ls).length a c =
        Pp.fibre.J (.letter (σ y)) (ofList σ (ls ++ [x])) a c *
          relKron Pp.fibre (fun a b => (1 : Matrix (Pp.fibre.Idx (.letter (σ y)) a b)
            (Pp.fibre.Idx (.letter (σ y)) a b) ℂ))
            (shapeAt Pp.fibre σ (fun y a b => R.fibreMor Pl (H (σ y)) a b) (ls ++ [x]) ls.length) a c *
          (Pp.fibre.J (.letter (σ y)) (ofList σ (ls ++ [x])) a c)ᴴ := rfl
    rw [e3, e1, e2]
    rfl

end SymPlGH.Evaluation.Ordinary.TypedRecord
