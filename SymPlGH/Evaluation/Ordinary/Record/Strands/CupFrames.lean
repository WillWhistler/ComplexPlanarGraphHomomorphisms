module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.AtomFramesOf
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompareTests
public import SymPlGH.Evaluation.Ordinary.Record.Strands.StrandWiring

/-!
# Frames of the letter cups

See Section 17. The cup of a letter `x` on strands is `s x` nested
identity cups (`letterCupMat`); in the fibre it is the cup of the letter bends (`LetterBends.cupF`), a generated
map without code legs. When the strand cup is related by the frames to the fibre blocks of the fibre cup at common
end labels, the cups have frames (`cupRel`), and with orthonormal frames of the words `x* x` and the adjoint keeping
the span of the frames of the empty word, frames with reflections (`cupFrames`). A letter and its dual have equally
many strands (`sOf_dualL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix SymPlGH.OrderedCoordinateMatrix
open scoped Matrix BigOperators

namespace Ribbon

/-- **A letter and its dual have equally many strands.** -/
theorem sOf_dualL {N : ℕ} [NeZero N] {W : Type}
    {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
    (y : CompiledLetter N) : sOf ρ (ρ.letter (CompiledLetter.dualL y)) = sOf ρ (ρ.letter y) := by
  rw [sOf_letter ρ, sOf_letter ρ]
  cases y <;> rfl

section Fibre

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  (σ' : Fin T.letters → ι) (B : LetterBends ρ F σ')
  {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} (κ : P.K →+* ℂ) (e : Fin d ≃ Fin Dp)
  {sd : ℕ} [NeZero sd] (s : Fin T.letters → ℕ) (par : Fin sd → ZMod 2) (σ : P.K →+* P.K)

/-- The fibre family of the cups of the letter bends. -/
def cupFamily (y : CompiledLetter N) (b c : J₀) :
    Matrix (Φ.Idx (ofList (someL σ') [ρ.letter (CompiledLetter.dualL y), ρ.letter y]) b c)
      (Φ.Idx (ofList (someL σ') ([] : List (Fin T.letters))) b c) ℂ :=
  Φ.map ⟨B.cupF y, (B.cupF_real y).mem⟩ b c

open Classical in
/-- The blocks of the cup of a letter: the fibre blocks of the fibre cup at common end labels. -/
def cupBlk (x : CompiledLetter N) (p : Path J₀ ([] : List (Fin T.letters)))
    (q : Path J₀ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) :
    Matrix (WordIdx (pdim Φ (someL σ')) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
      (WordIdx (pdim Φ (someL σ')) ([] : List (Fin T.letters))) ℂ :=
  if q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) then
    fibreBlkΨ Φ (someL σ') (inp := fun _ : CompiledLetter N => ([] : List (Fin T.letters)))
      (out := fun y => [ρ.letter (CompiledLetter.dualL y), ρ.letter y]) (cupFamily ρ Φ σ' B) x p q
  else 0

/-- **Frames of the letter cups** from the relation of the strand cups to the fibre cups through the frames. -/
def cupRel {k : ℕ} (Wf : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ)
    (hE : ∀ x p, (letterCupMat (K := P.K) ρ s par x).map κ * wordFrame Wf [] p =
      ∑ q, wordFrame Wf [ρ.letter (CompiledLetter.dualL x), ρ.letter x] q * cupBlk ρ Φ σ' B x p q) :
    AtomRel Φ C σ' P κ e s (inp := fun _ : CompiledLetter N => ([] : List (Fin T.letters)))
      (out := fun y => [ρ.letter (CompiledLetter.dualL y), ρ.letter y]) Set.univ k
      (fun _ => letterCupMat ρ s par) Wf where
  legs _ := 0
  idx _ i := i.elim0
  idx_lt _ _ i := i.elim0
  Ψ y _ := cupFamily ρ Φ σ' B y
  G y := ofEquiv (Equiv.prodUnique (Index F.dim (ofList (someL σ') [ρ.letter (CompiledLetter.dualL y), ρ.letter y]))
    Unit).symm * B.cupF y
  G_real y := (B.cupF_real y).comp ((RReal.of_diagram (F := F) (.adjoint (.unitR _))).congr (ofEquiv_adj _))
  dec y := legDecomp_noLeg (C := C) (B.cupF_real y)
  blk _ x := cupBlk ρ Φ σ' B x
  rel _ x _ p := hE x p
  ends _ x _ p q j i h := by
    classical
    unfold cupBlk at h
    split_ifs at h with hc
    · exact hc
    · exact absurd rfl h
  fibre _ x _ p q h0 h1 := by
    classical
    unfold cupBlk
    exact ite_eq_left_of_eq_true _ _ (eq_true ⟨h0, h1⟩)

end Fibre

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
