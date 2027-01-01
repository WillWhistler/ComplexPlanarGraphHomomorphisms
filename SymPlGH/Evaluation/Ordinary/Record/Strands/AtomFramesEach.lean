module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.AtomFramesOf

/-!
# Frames of a set of atoms from frames of each atom

Lemma 17.27: the relation (E) and the maps with code legs are given role by role. Frames of every
single atom, each with its own maps with code legs, glue to frames of all atoms (`AtomRel.ofEach`,
`AtomFrames.ofEach`), and frames of a set restrict to every subset (`AtomRel.mono`, `AtomFrames.mono`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Fibre

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {n : ℕ} {σ' : Fin n → ι}
  {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} {κ : P.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] {s : Fin n → ℕ} {σ : P.K →+* P.K}
  {A : Type} {inp out : A → List (Fin n)} {k : ℕ}
  {M : (Fin k → Fin d) → ∀ a, Matrix (WordIdx (strandDim (d := sd) s) (out a))
    (WordIdx (strandDim (d := sd) s) (inp a)) P.K}
  {W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **Frames of a subset** from frames of a set. -/
def AtomRel.mono {S S' : Set A} (hS : S ⊆ S') (R : AtomRel Φ C σ' P κ e s S' k M W) :
    AtomRel Φ C σ' P κ e s S k M W where
  legs := R.legs
  idx := R.idx
  idx_lt a ha := R.idx_lt a (hS ha)
  Ψ := R.Ψ
  G := R.G
  G_real := R.G_real
  dec := R.dec
  blk := R.blk
  rel t a ha := R.rel t a (hS ha)
  ends t a ha := R.ends t a (hS ha)
  fibre t a ha := R.fibre t a (hS ha)

/-- **Frames with reflections of a subset** from frames with reflections of a set. -/
def AtomFrames.mono {S S' : Set A} (hS : S ⊆ S') (F : AtomFrames Φ C σ' P κ e s σ S' k M W) :
    AtomFrames Φ C σ' P κ e s σ S k M W where
  toAtomRel := F.toAtomRel.mono hS
  blkR := F.blkR
  relR t a ha := F.relR t a (hS ha)
  endsR t a ha := F.endsR t a (hS ha)
  fibreR t a ha := F.fibreR t a (hS ha)

end Fibre

end SymPlGH.Evaluation.Ordinary.TypedRecord
