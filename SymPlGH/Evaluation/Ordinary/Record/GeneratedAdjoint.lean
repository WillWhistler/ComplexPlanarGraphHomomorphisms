module

public import SymPlGH.Evaluation.Ordinary.Record.GeneratedProduct

/-!
# The adjoint of a coupon between the unitors and the contraction of a cup with a cap

For a role `h : S → T` the matrix `i_T h i_S^*` between the whole words is used, and the first output is acted on
by the left action on the dual (Lemma 17.27).

Generated maps built from coupons on words of one and two letters, between the right unitors of the words of one
letter (`oneRead`): the adjoint of a coupon from one letter to two, a map from two letters to one (`adj12`), and the
left action of the input letter of a cup on its first output through a cap (`contract12`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

variable {L : Type} {F : Alphabet L} {n : ℕ} (σ : Fin n → L)

/-- **The adjoint of a coupon from one letter to two between the right unitors**, a map from two letters to one. -/
def adj12 (w₁ w₂ : List (Fin n)) (x z y : Fin n) (hw₁ : w₁ = [x]) (hw₂ : w₂ = [z, y])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂)) :
    F.homSpan (.tensor (.letter (σ z)) (.letter (σ y))) (.letter (σ x)) := by
  subst hw₁ hw₂
  exact ⟨(oneRead σ x).1 * (c.1ᴴ * ((1 : Mat F.dim (.letter (σ z)) (.letter (σ z))) ⊗ₖ (oneRead σ y).1ᴴ)),
    F.comp_mem (F.comp_mem (F.tensor_mem (F.one_mem _) (F.adjoint_mem (oneRead σ y).2)) (F.adjoint_mem c.2))
      (oneRead σ x).2⟩

/-- Composition of generated maps in the order of application. -/
abbrev qcomp {X Y Z : Word L} (f : F.homSpan X Y) (g : F.homSpan Y Z) : F.homSpan X Z :=
  ⟨g.1 * f.1, F.comp_mem f.2 g.2⟩

/-- **The contraction of a cup with a cap**: the left action of the input letter of a coupon from one letter to two
(`cup : [a] → [x, x̄]`) on `x` through a coupon from two letters to none (`cap : [x̄, x] → []`), between the right
unitors. -/
def contract12 (w₁ w₂ w₃ w₄ : List (Fin n)) (a x x' : Fin n) (h₁ : w₁ = [a]) (h₂ : w₂ = [x, x'])
    (h₃ : w₃ = [x', x]) (h₄ : w₄ = []) (cup : F.homSpan (ofList σ w₁) (ofList σ w₂))
    (cap : F.homSpan (ofList σ w₃) (ofList σ w₄)) :
    F.homSpan (.tensor (.letter (σ a)) (.letter (σ x))) (.letter (σ x)) := by
  subst h₁ h₂ h₃ h₄
  exact qcomp (qcomp (qcomp (qcomp (qcomp (qcomp
    (⟨_, F.tensor_mem (F.adjoint_mem (oneRead σ a).2) (F.one_mem (.letter (σ x)))⟩ :
      F.homSpan (.tensor (.letter (σ a)) (.letter (σ x))) (.tensor (ofList σ [a]) (.letter (σ x))))
    (⟨_, F.tensor_mem cup.2 (F.one_mem (.letter (σ x)))⟩ :
      F.homSpan (.tensor (ofList σ [a]) (.letter (σ x))) (.tensor (ofList σ [x, x']) (.letter (σ x)))))
    (⟨_, F.read_mem (.assoc _ _ _)⟩ : F.homSpan (.tensor (ofList σ [x, x']) (.letter (σ x)))
      (.tensor (.letter (σ x)) (.tensor (ofList σ [x']) (.letter (σ x))))))
    (⟨_, F.tensor_mem (F.one_mem (.letter (σ x))) (F.tensor_mem (oneRead σ x').2 (F.one_mem (.letter (σ x))))⟩ :
      F.homSpan (.tensor (.letter (σ x)) (.tensor (ofList σ [x']) (.letter (σ x))))
        (.tensor (.letter (σ x)) (.tensor (.letter (σ x')) (.letter (σ x))))))
    (⟨_, F.tensor_mem (F.one_mem (.letter (σ x))) (F.tensor_mem (F.one_mem (.letter (σ x')))
        (F.adjoint_mem (oneRead σ x).2))⟩ :
      F.homSpan (.tensor (.letter (σ x)) (.tensor (.letter (σ x')) (.letter (σ x))))
        (.tensor (.letter (σ x)) (ofList σ [x', x]))))
    (⟨_, F.tensor_mem (F.one_mem (.letter (σ x))) cap.2⟩ :
      F.homSpan (.tensor (.letter (σ x)) (ofList σ [x', x])) (.tensor (.letter (σ x)) .empty)))
    (⟨_, F.read_mem (.unitR _)⟩ : F.homSpan (.tensor (.letter (σ x)) .empty) (.letter (σ x)))

end SymPlGH.Evaluation.Ordinary.TypedRecord
