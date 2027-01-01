module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QFramesLive
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# Labelled frames with reflections of the atoms and pure cups of type Q on the whole fibre

See Lemma 17.27.

For atoms whose families vanish off the tuples of live letters, with a bit split of their restriction to the live
coordinates and tables of matrix parts in the range of the frames of the matrix parts, the padded atoms of type Q have
labelled frames with reflections in the graded frames of type Q of the whole fibre (`QTuplesF.atomFramesF`). The pure
cups of type Q have their form when the fibre cups match the coordinates with inverse grades and reversed tuples
(`QTuplesF.pureCupFormF`), and with the atoms labelled frames with reflections (`QTuplesF.capFramesF`). The graded
frames are partial isometries onto their supports (`QTuplesF.letter_proj_f`); the supports are dual on the reversed wire
when every coordinate has a partner on the dual letter (`QTuplesF.spF_dual`), and every tuple of the support carries
one bit on all strands when the tuples of the coordinates do (`QTuplesF.spF_bits`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word CodeLegs
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand Ribbon
open Matrix SymPlGH.OrderedCoordinateMatrix
open scoped Matrix Kronecker BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Frames

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} (Cf : CodeFibre Φ Dp)
  {n : ℕ} {σ' : Fin n → ι}
  {d : ℕ} [NeZero d] (P : SymPlGH.Statement.Presentation d) (κ : P.K →+* ℂ) (e : Fin d ≃ Fin Dp)
  (σ : P.K →+* P.K) (hκσ : ∀ x, κ (σ x) = star (κ x))
  {live : ∀ x, Fin (pdim Φ (someL σ') x) → Prop} [∀ x, DecidablePred (live x)]

open scoped Ribbon.Notation.K₀_2

namespace QTuplesF

variable {C : QCoordsK (liveCoords K₀ live)} {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} {s : Fin n → ℕ}
  (Q : QTuplesF C G k s) {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) {dQ : Fin n → ℕ}
  (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (C.μx x))

/-- **The graded frames of type Q are partial isometries onto their supports.** -/
theorem letter_proj_f : LetterProj (Q.Wfull crd) (grSuppOn (qCrd crd) s Q.SpF) :=
  grFrame_letterProjOn Φ (someL σ') (qCrd crd) s Q.frames.gr Q.frames.B Q.frames.sp Q.pos Q.frames.span

end QTuplesF

end Frames

end SymPlGH.Evaluation.Ordinary.TypedRecord
