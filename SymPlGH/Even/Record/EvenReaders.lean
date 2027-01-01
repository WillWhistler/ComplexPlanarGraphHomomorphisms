module

public import SymPlGH.Even.Record.EvenDatum
public import SymPlGH.Evaluation.Odd.Record.ComplexReaders

/-!
# The readers of the even record datum

Lemma 13.19 (the readers are the right actions of the central point
images of the pointed codes), Sections 13 and 14.

The readers of a piece of the even datum are the opened slot readers: for each sort `s` a pointed
code in the reference algebra (`PointedSlots`, the frame's slot images of the pointed code of `s`)
with one slot image `z_j` for each slot of `s`, and the reader at slot `j` of a piece is the right
action of `z_j` on `R ⊗ piece` (`EvenRecordInputs.withSlotReaders`). The cuts of the pieces are the
reader selections of the table (Lemma 13.23); the readers are not.

`evenLaws_of_slots`: the laws of the even datum with these readers, from the laws of the reference
algebra, the passage laws of the pieces (proved from the carriers), central self-adjoint slot images
moved by the slot action (rule 2), and the remaining laws.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- **The laws of the reference algebra of the even datum** (Section 13): associativity, units,
special, Frobenius, and multiplicativity of the slot automorphisms. -/
structure FrameReferenceLaws (C : ComplexRecordData) : Prop where
  mul_assoc : ∀ i a b c, ∑ t, C.mul i (t, c) * C.mul t (a, b) = ∑ t, C.mul i (a, t) * C.mul t (b, c)
  unit_mul : ∀ i b, ∑ a, C.unit a * C.mul i (a, b) = if i = b then 1 else 0
  mul_unit : ∀ i a, ∑ b, C.unit b * C.mul i (a, b) = if i = a then 1 else 0
  special : C.mul * C.comul = 1
  frobenius : ∀ i j a b, ∑ t, C.mul i (a, t) * C.comul (t, j) b =
    ∑ t, C.comul (i, j) t * C.mul t (a, b)
  slotAction_mul_hom : ∀ g i a b, ∑ t, C.slotAction g i t * C.mul t (a, b) =
    ∑ s, ∑ s', C.mul i (s, s') * C.slotAction g s a * C.slotAction g s' b

variable (Λ : EvenLetterFamily F) {N : ℕ} (sort : Fin N → σ) {k : ℕ}
  (ι : Matrix (F.Tup sort) (Fin k) ℂ) (I : EvenRecordInputs F Λ k)

/-- **The remaining laws of the record datum**: the slot group action and resolution Lemma 13.27,
the cups and caps (Section 15) and the root pair (Section 15). -/
structure RemainingLaws (C : ComplexRecordData) : Prop where
  slotAction_one : C.slotAction 1 = 1
  slotAction_mul : ∀ g g', C.slotAction (g * g') = C.slotAction g * C.slotAction g'
  slotAction_unitary : ∀ g, C.slotAction g * (C.slotAction g)ᴴ = 1
  slotAction_unit : ∀ g, C.slotAction g *ᵥ C.unit = C.unit
  pi_orth : ∀ g g', C.pi g * (C.pi g')ᴴ = if g = g' then 1 else 0
  pi_complete : ∑ g, (C.pi g)ᴴ * C.pi g = 1
  cup_natural : ∀ a (p : Fin C.rdim × Unit) (q : WordIdx C.letterDim [a, C.dual a] × Fin C.rdim),
    ∑ x, wordC C.passage [a, C.dual a] q (p.1, x) * C.cup a x p.2 =
      ∑ y, C.cup a q.1 y * wordC C.passage [] (y, q.2) p
  cap_natural : ∀ a (p : Fin C.rdim × WordIdx C.letterDim [C.dual a, a]) (q : Unit × Fin C.rdim),
    ∑ x, wordC C.passage [] q (p.1, x) * C.cap a x p.2 =
      ∑ y, C.cap a q.1 y * wordC C.passage [C.dual a, a] (y, q.2) p
  root_central : C.IsCentral C.root
  root_idem : C.prod C.root C.root = C.root
  reading_mul : ∀ z z', C.IsCentral z → C.IsCentral z' →
    ∑ i, C.reading i * C.prod z z' i = (∑ i, C.reading i * z i) * (∑ i, C.reading i * z' i)
  reading_unit : ∑ i, C.reading i * C.unit i = 1
  reading_star : ∀ z, C.IsCentral z →
    ∑ i, C.reading i * C.star z i = starRingEnd ℂ (∑ i, C.reading i * z i)
  reading_root : ∑ i, C.reading i * C.root i = 1

end SymPlGH.Even.Record
