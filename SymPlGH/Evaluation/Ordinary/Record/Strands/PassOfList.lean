module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreRoute

/-!
# The passage of the code past a word, letter by letter

See Lemma 17.27. The passage of the code past a word of letters is built letter by letter from the crossings of
the code with the letters (`passOfList`, from `passNil` and `passCons`). It is ray-realized (`rReal_passOfList`), and
it is a passage of the code fibre when the operations of the code are literal (`passage_passOfList`): the
constructive form of `passage_ofList`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {D : ℕ} {C : CodeFibre Φ D}

/-- **The passage of the code past a word of letters**, letter by letter. -/
def passOfList (O : CodeOps F) {n : ℕ} (σ' : Fin n → ι) : ∀ w : List (Fin n),
    Mat F.dim (.tensor codeLetter (ofList (someL σ') w)) (.tensor (ofList (someL σ') w) codeLetter)
  | [] => passNil
  | y :: w => passCons O (σ' y) (passOfList O σ' w)

/-- The passage of the code past each word is real. -/
theorem rReal_passOfList (O : CodeOps F) {n : ℕ} (σ' : Fin n → ι) :
    ∀ w : List (Fin n), RReal (passOfList O σ' w)
  | [] => passNil_real
  | y :: w => passCons_real (σ' y) (rReal_passOfList O σ' w)

/-- **The passage of the code past a word is a passage of the code fibre** when the operations of the code are
literal. -/
theorem passage_passOfList {O : CodeOps F} (hO : OpsLiteral C O) {n : ℕ} (σ' : Fin n → ι) :
    ∀ w : List (Fin n), Passage C (passOfList O σ' w) (rReal_passOfList O σ' w).mem
  | [] => passage_nil
  | y :: w => passage_cons hO (σ' y) (rReal_passOfList O σ' w) (passage_passOfList hO σ' w)

end SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
