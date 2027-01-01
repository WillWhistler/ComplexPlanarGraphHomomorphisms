module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FrameRange

/-!
# Frames of atoms in the graded frames

See Lemma 17.19. In the graded frames of one choice of grades and matrix-unit coordinates for all tags,
with orthonormal and complete matrix-unit coordinates on each grade and grades determining the right labels, a set of
atoms has frames with reflections (`gradedAtomFrames`) when, at every atom, the strand matrix read between the
frames of paths with common end labels is the fibre block of the map with code legs at its tags (the form of the
atom), and its nonzero entries respect the supports of the paths in both directions (its transitions).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs Ribbon
open Matrix
open scoped Matrix BigOperators

section Fibre

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {n : ℕ} {σ' : Fin n → ι}
  {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} {κ : P.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] {s : Fin n → ℕ} {σ : P.K →+* P.K}
  {Gr : Type} [DecidableEq Gr] {kk : ℕ} {crd : Gr × Fin kk ↪ Fin sd}
  {gr : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Gr}
  {B : ∀ x (l l' : J₀), Matrix (Fin (s x) → Fin kk) (Φ.Idx (.letter (someL σ' x)) l l') ℂ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

end Fibre

end SymPlGH.Evaluation.Ordinary.TypedRecord
