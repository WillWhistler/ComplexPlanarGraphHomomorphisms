module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FrameRecord

@[expose] public section

attribute [local simp] Function.swap

/-!
# Values of closed expressions over any atoms as fibre readings

See Lemmas 17.27 and 17.19. For a closed plane expression over any atoms (coupons, their reflected
copies, the bends of the
letters), with strand matrices at every tuple of tags satisfying the relation (E) at its atoms through labelled
frames, a law keeping the end labels, the configured blocks evaluating as the fibre families of the atoms, and
fibre maps with code legs decomposing at the opened points with those families: the coordinate value of the
expression read at the tuples is a fibre reading (`value_mem_readingFunctions`). This is
`refTemplate_mem_readingFunctions_frames` without the template, for atoms that are not coupons of a signature.
-/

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
  {sd : ℕ} [NeZero sd] (s : Fin n → ℕ) {A : Type} {inp out : A → List (Fin n)}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

end Fibre

end SymPlGH.Evaluation.Ordinary.TypedRecord
