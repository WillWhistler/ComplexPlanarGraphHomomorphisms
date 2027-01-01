module

public import SymPlGH.Evaluation.Ordinary.Record.Physical

/-!
# The generated product and unit of coupons on words of one letter

Lemmas 17.27 and 17.16 (the
restricted COPY product of `N`).

A coupon on the words `[x]`, `[x, x]` gives a generated map from two letters to one (`genMul`: the adjoint of the
coupon between the right unitors of the word of one letter, `oneRead`), and a coupon on the words `[]`, `[x]` a
generated point of the letter (`genUnit`: the coupon followed by the right unitor).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

variable {L : Type} {F : Alphabet L} {n : ℕ} (σ : Fin n → L)

/-- The right unitor of a word of one letter, as a generated map to the letter. -/
def oneRead (x : Fin n) : F.homSpan (ofList σ [x]) (.letter (σ x)) :=
  ⟨ofEquiv (Equiv.prodUnique (Index F.dim (.letter (σ x))) Unit), F.read_mem (.unitR _)⟩

/-- **The generated product of a coupon on the words `[x]`, `[x, x]`**: the adjoint of the coupon between the right
unitors. -/
def genMul (w₁ w₂ : List (Fin n)) (x : Fin n) (hw₁ : w₁ = [x]) (hw₂ : w₂ = [x, x])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂)) :
    F.homSpan (.tensor (.letter (σ x)) (.letter (σ x))) (.letter (σ x)) := by
  subst hw₁ hw₂
  exact ⟨(oneRead σ x).1 * (c.1ᴴ * ((1 : Mat F.dim (.letter (σ x)) (.letter (σ x))) ⊗ₖ (oneRead σ x).1ᴴ)),
    F.comp_mem (F.comp_mem (F.tensor_mem (F.one_mem _) (F.adjoint_mem (oneRead σ x).2)) (F.adjoint_mem c.2))
      (oneRead σ x).2⟩

/-- **The generated unit of a coupon on the words `[]`, `[x]`**: the coupon followed by the right unitor. -/
def genUnit (w₀ w₁ : List (Fin n)) (x : Fin n) (hw₀ : w₀ = []) (hw₁ : w₁ = [x])
    (c : F.homSpan (ofList σ w₀) (ofList σ w₁)) : F.homSpan .empty (.letter (σ x)) := by
  subst hw₀ hw₁
  exact ⟨(oneRead σ x).1 * c.1, F.comp_mem c.2 (oneRead σ x).2⟩

end SymPlGH.Evaluation.Ordinary.TypedRecord
