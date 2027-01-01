module

public import SymPlGH.Decision.Spaces.Words.Passage

/-!
# Symmetric words and remainders as general words

See Lemma 43.2. The symmetric words `U` and the remainders `R_i` are readings of
general words in the letters `Λ ⊕ κ` (`symW`, `remW`); so are the normal words `R_i U`
(`real_symW`, `real_remW`, `real_normW`). Functors on the maps between general words act through
these identifications on the data of the word lemma.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces.Words

section Words

variable {κ Λ : Type}

variable (κ) in
/-- A symmetric word as a general word. -/
@[reducible] def symW : Word Λ → Word (Λ ⊕ κ)
  | .empty => .empty
  | .letter a => .letter (.inl a)
  | .tensor U V => .tensor (symW U) (symW V)

variable (Λ) in
/-- A remainder as a general word. -/
@[reducible] def remW : Option κ → Word (Λ ⊕ κ)
  | none => .empty
  | some l => .letter (.inr l)

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The realization of the general word of a symmetric word is the realization of the word. -/
theorem real_symW (R : κ → C) (D : Λ → C) : ∀ U : Word Λ, real (gl R D) (symW κ U) = real D U
  | .empty => rfl
  | .letter _ => rfl
  | .tensor U V => congrArg₂ (· ⊗ ·) (real_symW R D U) (real_symW R D V)

/-- The realization of the general word of a remainder is the remainder. -/
theorem real_remW (R : κ → C) (D : Λ → C) : ∀ i : Option κ, real (gl R D) (remW Λ i) = rem R i
  | none => rfl
  | some _ => rfl

/-- The realization of a remainder followed by a symmetric word is the normal word. -/
theorem real_normW (R : κ → C) (D : Λ → C) (i : Option κ) (U : Word Λ) :
    real (gl R D) (.tensor (remW Λ i) (symW κ U)) = normal R D i U :=
  congrArg₂ (· ⊗ ·) (real_remW R D i) (real_symW R D U)

end Words

end SymPlGH.Decision.Spaces.Pair
