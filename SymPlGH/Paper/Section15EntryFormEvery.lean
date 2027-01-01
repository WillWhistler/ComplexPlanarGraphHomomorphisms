module

public import SymPlGH.Paper.Section15EntryForm
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowCut

/-!
# The form of one entry at every gated labelling (Theorem 15.20, all top labels)

`entryForm_allInputs` gives the form of one entry for the inputs whose top label lies in the group
of slot moves of the inputs of the complete entries. Here the remaining labels are treated. The
group contains every renumbering at the root that fixes the letter atom `c₁` read as one, that is
the cut of the base point. A labelling that passes the gate and whose top label moves `c₁` has its
tree map and the adjoint of its cap map both vanishing on that cut: the tree term is twisted by its
top label, the cap term by the inverse (the gate), and a map twisted by a renumbering that moves an
atom kills that atom. So at such a labelling the two projections, cut by the base point, are zero,
and the form of one entry holds there with the scalar zero.

* `tree_cut_eq_zero_of_moves`: `t(z) L_{c₁} = 0` when the top label of the tree moves `c₁`;
* `cap_cut_eq_zero_of_moves`: `c(z)^* L_{c₁} = 0` under the gate, when the top label of the tree
  moves `c₁`;
* `entryForm_everyLabel`: **Theorem 15.20 at every gated labelling**: at every record frame of the
  codes of the verification component there are inputs of the complete entries and a letter atom
  `c₁` read as one such that (a) every top label fixing `c₁` lies in the group of slot moves, and
  every input of the domain with such a label has the form of one entry at the member of its slot
  atom; (b) at every gated read input of the datum whose top label moves `c₁`, the tree map and the
  adjoint of the cap map vanish on `c₁`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open SymPlGH.Evaluation.Odd.Record
open RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

section Vanishing

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {ls : Set (Fin R.letters)}

/-- **The tree map vanishes on an atom moved by its top label**: if the top label of the tree of a
shaped input moves a letter atom `c` passing the letters of its word, then `t(z) L_c = 0`. -/
theorem tree_cut_eq_zero_of_moves {c : R.Reg → L.K} (hc : R.IsLetterAtomOn laws ls c) (x : ShapedInput R)
    (hw : ∀ b ∈ x.word, b ∈ ls) (hg : R.slotAction (R.topLabel x.tree x.treeLabels) *ᵥ c ≠ c) :
    R.termX laws x.tree x.treeLabels * R.cutMat c = 0 :=
  termX_mul_cutMat_eq_zero laws hc x.tree x.treeLabels (Subgroup.mem_top _) hg hw

/-- **The adjoint of the cap map vanishes on an atom moved by the top label of the tree**: under
the gate the cap term is twisted by the inverse of the top label of the tree, so its adjoint is
twisted by that label, and `c(z)^* L_c = 0` when the label moves the letter atom `c`. -/
theorem cap_cut_eq_zero_of_moves {c : R.Reg → L.K} (hc : R.IsLetterAtomOn laws ls c) (x : ShapedInput R)
    (hgate : x.gate) (hw : ∀ b ∈ x.word, b ∈ ls)
    (hg : R.slotAction (R.topLabel x.tree x.treeLabels) *ᵥ c ≠ c) :
    R.adj (R.termX laws x.caps x.capLabels) * R.cutMat c = 0 := by
  have hv : R.Twisted laws (R.topLabel x.tree x.treeLabels) (R.adj (R.termX laws x.caps x.capLabels)) := by
    have h := R.twisted_adj laws (R.twisted_termX laws x.caps x.capLabels)
    rwa [inv_eq_of_mul_eq_one_right hgate.2] at h
  exact twisted_mul_cutMat_eq_zero laws hc (Subgroup.mem_top _) hg hw hv
    (TermR.adj (TermR.term x.caps x.capLabels)).root_term_r.rightLin

end Vanishing

/-- **The form of one entry at every gated labelling** (Theorem 15.20): at entry period `2^s` with
`s > 1`, finite raw type and conjugation roots, at every support pair, every cell, every placement
of the codes of the verification component at the cell and every record frame with its facts, the
fused record inputs `I` have inputs `A` of the complete entries, whose letter atom `A.c₁` is read as
one and passes the letters of every gated read input, such that:
(a) every top label fixing `A.c₁` lies in the group `A.G`; the domain `A.Dw` contains the images of
the inputs with natural letter caps; and every input of the domain that passes the gate, is read
and has a top label in `A.G` has the form of one entry at the member of the slot atom of its label;
(b) at every gated read input of the datum whose top label moves `A.c₁`, the tree map and the
adjoint of the cap map vanish on `A.c₁`, so that both projections cut by the base point are zero. -/
theorem entryForm_everyLabel {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (N : FrobNewCodes S) (Np : N.Placement) (hN : RNatCodes cell Np)
    {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
    (E : X.ExtendedReaders) {q' : ℕ}
    (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
    (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q')
    (hF : RNatFrameFacts cell Np R' (cell.cellFrameSlot N Cd false cell.lastSlotL)
      (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF) :
    let I := X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws
    ∃ A : EntryAtomInputs I,
      (∑ i, I.datum.reading i * A.c₁ i = 1) ∧
      (∀ g, I.datum.slotAction g *ᵥ A.c₁ = A.c₁ → g ∈ A.G) ∧
      (∀ x, I.datum.LetterCapInput I.laws x → A.Dw (wembInput A.W x)) ∧
      (∀ g (hg : g ∈ A.G) (x : ShapedInput (I.datum.adjoinWire A.W)), A.Dw x → x.gate → x.IsRead →
        (I.datum.adjoinWire A.W).topLabel x.tree x.treeLabels = g → EntryFormAt (A.lab g hg).Rl x) ∧
      ∀ x : ShapedInput I.datum, x.gate → x.IsRead →
        I.datum.slotAction (I.datum.topLabel x.tree x.treeLabels) *ᵥ A.c₁ ≠ A.c₁ →
          I.datum.termX I.laws x.tree x.treeLabels * I.datum.cutMat A.c₁ = 0 ∧
          I.datum.adj (I.datum.termX I.laws x.caps x.capLabels) * I.datum.cutMat A.c₁ = 0 := by
  intro I
  obtain ⟨A⟩ := nonempty_entryAtomInputs_atFrames C hs finite roots pair S cell N Np hN R' X E CL PF hF
  refine ⟨A, A.hζ, A.hfix, A.hD, fun g hg x hx hgate hread htop => entryFormAt_of_inputs _ x ?_,
    fun x hgate hread hg => ⟨tree_cut_eq_zero_of_moves I.laws A.hc x (A.hw x hgate hread) hg,
      cap_cut_eq_zero_of_moves I.laws A.hc x hgate (A.hw x hgate hread) hg⟩⟩
  exact (A.lab g hg).Q.hin x hgate hread (by rw [(A.lab g hg).hPD]; exact hx) htop

end SymPlGH.Paper.EntryForm
