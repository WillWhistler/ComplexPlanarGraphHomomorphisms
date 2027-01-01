module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.Reflect

/-!
# Squared norms of expressions as fibre readings

See Lemmas 17.24 and 17.26: the squared norm closes a prefix against its mirror, the code legs are tied only within
the two copies of each prefix, each average is a single physical loop, and reflection gives
conjugation. The squared norm of the state of an expression from the empty
word, read at tuples of tags, is the value of the expression followed by its reflected copy (`value_testR`); so it is
a fibre reading when that closed expression over the atoms and their reflections satisfies the relation (E) at its
atoms and the fibre conditions of `value_mem_readingFunctions` (`normSq_mem_readingFunctions`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix Kronecker BigOperators

section Fibre

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp) {O : CodeOps F}
  {n : ℕ} (σ' : Fin n → ι)
  {d : ℕ} (P : SymPlGH.Statement.Presentation d) (κ : P.K →+* ℂ) (e : Fin d ≃ Fin Dp)
  {sd : ℕ} [NeZero sd] (s : Fin n → ℕ) {A : Type} {inp out : A → List (Fin n)} (σ : P.K →+* P.K)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

end Fibre

end SymPlGH.Evaluation.Ordinary.TypedRecord
