module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCapFramesLive
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The pure cups of type Q in the graded frames of the whole fibre

See Lemma 17.27.

When the fibre cup of every letter, in Kronecker coordinates, matches the coordinates of the letter and of its dual
with inverse grades and reversed tuples of type Q, the pure cups have their form in the graded frames of type Q
(`QTuplesF.pureCupFormF`), hence labelled frames with reflections (`QTuplesF.pureCupFramesF`), and with the atoms of
type Q (`QTuplesF.capFramesF`). The supports of the frames are dual on the reversed wire when every coordinate has a
partner on the dual letter (`QTuplesF.spF_dual`), and carry one bit on all strands when the tuples of the coordinates do
(`QTuplesF.spF_bits`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word CodeLegs
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand Ribbon
open Matrix SymPlGH.OrderedCoordinateMatrix
open scoped Matrix Kronecker BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Cups

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} (Cf : CodeFibre Φ Dp)
  {σ' : Fin T.letters → ι} (LB : LetterBends ρ F σ')
  {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} (κ : P.K →+* ℂ) (e : Fin d ≃ Fin Dp)
  {s : Fin T.letters → ℕ} (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  {live : ∀ x, Fin (pdim Φ (someL σ') x) → Prop} [∀ x, DecidablePred (live x)]

open scoped Ribbon.Notation.K₀_2

namespace QTuplesF

variable {C : QCoordsK (liveCoords K₀ live)} {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ}
  (Q : QTuplesF C G k s) {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)

/-- **The supports of type Q are dual on the reversed wire** when every coordinate of a letter has a partner on the dual
letter at the exchanged labels with the inverse grade and the reversed tuple. -/
theorem spF_dual
    (hdualF : ∀ (x : CompiledLetter N) (t : Fin (pdim Φ (someL σ') (ρ.letter x))),
      ∃ t' : Fin (pdim Φ (someL σ') (ρ.letter (CompiledLetter.dualL x))),
        coordLabels Φ (someL σ') _ t' = ((coordLabels Φ (someL σ') _ t).2, (coordLabels Φ (someL σ') _ t).1) ∧
        Q.grF _ t' = (Q.grF _ t)⁻¹ ∧ Q.tupF _ t' = Q.tupF _ t ∘ cupRevIdx ρ s hsd x) :
    ∀ x (m l : J₀) (h : G) (ιQ : Fin (s (ρ.letter x)) → Fin (k * 2)), Q.SpF (ρ.letter x) m l h ιQ →
      Q.SpF (ρ.letter (CompiledLetter.dualL x)) l m h⁻¹ (ιQ ∘ cupRevIdx ρ s hsd x) := by
  intro x m l h ιQ hsp
  rw [spF_iff] at hsp ⊢
  obtain ⟨t, hl, rfl, rfl⟩ := hsp
  obtain ⟨t', hl', hg, ht⟩ := hdualF x t
  exact ⟨t', by rw [hl', hl], hg, ht⟩

/-- **Every tuple of the support carries one bit on all strands** when the tuples of the coordinates do. -/
theorem spF_bits
    (hbits : ∀ x t, ∃ (ιm : Fin (s x) → Fin k) (b : Fin (C.μx x)),
      Q.tupF x t = fun j => finProdFinEquiv (ιm j, qBit (Q.hμ x) b)) :
    ∀ x (l l' : J₀) (g : G) (ιQ : Fin (s x) → Fin (k * 2)), Q.SpF x l l' g ιQ →
      ∃ (ιm : Fin (s x) → Fin k) (b : Fin (C.μx x)), ιQ = fun j => finProdFinEquiv (ιm j, qBit (Q.hμ x) b) := by
  intro x l l' g ιQ hsp
  rw [spF_iff] at hsp
  obtain ⟨t, -, -, rfl⟩ := hsp
  exact hbits x t

variable (σ : P.K →+* P.K) (hσ : ∀ z, κ (σ z) = star (κ z))

end QTuplesF

end Cups

end SymPlGH.Evaluation.Ordinary.TypedRecord
