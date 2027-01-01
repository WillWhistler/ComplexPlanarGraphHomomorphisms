module

public import SymPlGH.Evaluation.Odd.Record.EntryBentClosed
public import SymPlGH.Evaluation.Odd.Record.Bent.BentCellsMemClosed
public import SymPlGH.Evaluation.Odd.Record.EntryRouteCells
public import SymPlGH.Evaluation.Odd.Record.R.RNatEntryInputs

/-!
# The form of one entry, for all inputs at once (Theorem 15.20)

Theorem 15.20 says that at every labelling that passes the gate, the projections of the tree map
and of the cap map, cut to their pieces, are read in signed coordinates as scalars times the graded
projections of two products of vectors from one finite list, the scalar vanishing only with the
projection, and that the two lists of factors are printed in polynomial time.

In the library the data of this statement are the structure `PhaseComp.Realizes` (the realization
of a member, the word of pieces of every input, a set of inputs with the two density fields
`tree_spans`, `cap_spans`, and the program printing the product pair of an input). The proof of the
odd half of the dichotomy builds such a realization at the member of the slot atom of every label
of a group of slot moves, inside the inputs of the complete entries (`EntryAtomInputs`), and the
inputs of the label are shown to lie in its set of inputs (`AtomStepInputs.hin`). Here this is
stated at every instance of the route at once: at every support pair, every cell, every placement
of the codes and every record frame of the codes of the verification component.

* `nonempty_entryAtomInputs_atFrames`: the inputs of the complete entries exist at every record
  frame of the codes of the verification component;
* `entryForm_allInputs`: **Theorem 15.20, existence for all inputs at once**: at every such frame
  there are inputs of the complete entries such that, for every label of their group of slot moves
  and every shaped input of the datum with the wire adjoined that lies in the domain of the phase
  data, passes the gate, is read and has that top label, the tree density and the cap density of
  the input at the member of the slot atom of the label are the actions of realised states read as
  scalar multiples of the graded densities of the two products of listed vectors of its pair, the
  scalar vanishing only with the density, and the pair is printed from the token word and the
  labels of the input. The domain contains the images of the shaped inputs of the datum with
  natural letter caps; a label outside the group moves the letter atom read as one, so that the
  group contains every label that fixes it.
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

section Form

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
  {A : PhaseAction V} {C : PhaseComp A} {P : PhaseRecipe R laws} {E : TreeEncoding P}

/-- **The form of one entry at a shaped input** `x`, read through a realization `Rl` of the phase
data `P` at a member: `x` is an input of the realization; the compressed density of its tree state
on its word of pieces is the action of a realised state whose reading is a scalar `c` times the
graded density of the first product of listed vectors of its pair, `c` vanishing only with the
density; the same for the compressed density of its cap system and the second product; and when `x`
passes the gate its pair is printed from its token word and the codes of its labels. -/
def EntryFormAt (Rl : C.Realizes P E) (x : ShapedInput R) : Prop :=
  ∃ hx : Rl.inputs x,
    (∃ y ∈ Rl.realization.dom [] (Rl.pieceWord x),
      A.act (Rl.pieceWord x) y = C.stateDensity (Rl.pieceWord x)
        (ocast R rfl (Rl.pieceWord_base x (Rl.inputs_dom x hx)).symm (Record.termOf R laws x.tree x.treeLabels)) ∧
      ∃ c : P.L'.K, (c = 0 → C.stateDensity (Rl.pieceWord x)
          (ocast R rfl (Rl.pieceWord_base x (Rl.inputs_dom x hx)).symm
            (Record.termOf R laws x.tree x.treeLabels)) = 0) ∧
        Rl.realization.omega' [] (Rl.pieceWord x) y =
          c • gradedDensity P.conj' (Rl.pieceWord x) fun s =>
            listProductValue P.spinors (P.overlapInput x).1 (P.overlapInput x).2.1 (wordIdxNats s)) ∧
    (∃ y ∈ Rl.realization.dom [] (Rl.pieceWord x),
      A.act (Rl.pieceWord x) y = C.costateDensity (Rl.pieceWord x)
        (ocast R (Rl.pieceWord_base x (Rl.inputs_dom x hx)).symm rfl (Record.termOf R laws x.caps x.capLabels)) ∧
      ∃ c : P.L'.K, (c = 0 → C.costateDensity (Rl.pieceWord x)
          (ocast R (Rl.pieceWord_base x (Rl.inputs_dom x hx)).symm rfl
            (Record.termOf R laws x.caps x.capLabels)) = 0) ∧
        Rl.realization.omega' [] (Rl.pieceWord x) y =
          c • gradedDensity P.conj' (Rl.pieceWord x) fun s =>
            listProductValue P.spinors (P.overlapInput x).1 (P.overlapInput x).2.2 (wordIdxNats s)) ∧
    ∀ {d : ℕ} (code : R.Perms ↪ Fin d), (∀ a, R.readerCount a ≤ d) → x.gate →
      ∀ z : Fin (Expr.arity x.expr) → Fin d, Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
        (Rl.overlapProgram code).run (x.expr.tokens, List.ofFn z) = P.overlapInput x

/-- Every input of a realization has the form of one entry there. -/
theorem entryFormAt_of_inputs (Rl : C.Realizes P E) (x : ShapedInput R) (hx : Rl.inputs x) :
    EntryFormAt Rl x :=
  ⟨hx, Rl.tree_spans x hx, Rl.cap_spans x hx,
    fun code hr hg z hz => Rl.overlapProgram_run code hr x (Rl.inputs_dom x hx) hg z hz⟩

end Form

/-- **The inputs of the complete entries at every record frame of the codes of the verification
component**: at entry period `2^s` with `s > 1`, finite raw type and conjugation roots, at every
support pair, every cell, every placement of the codes of the verification component at the cell
and every record frame with its facts, the fused record inputs have inputs of the complete entries
(`EntryAtomInputs`). -/
theorem nonempty_entryAtomInputs_atFrames {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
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
    Nonempty (EntryAtomInputs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws)) := by
  obtain ⟨rd, hδ⟩ := hF.readers
  obtain ⟨B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, -⟩ :=
    rnatBentCellsMem C hs finite roots pair S cell N Np hN R' X E rd hδ hF.ownReaders hF.ranked hF.chain_overL
      hF.opening hF.resolution hF.centre hF.available hF.support
  have Bp := B.bentPremisesMem rd hδ hF.available hF.support hMb hV hT hcr hcl hcov hcovr hor hS hP
    (B.cornerDensitiesMem_of rd hδ hF.available hF.support hF.atoms hMb hV hT hcr hcl hS hw)
  exact ((Bp.bentRouteInputsMem rd hδ hF.available hF.support).entryRouteClassInputs rd hδ hF.available
    hF.support).nonempty_entryAtomInputs (X.fusedBend_snakeSys E.srt E.rs E.readerL) hF.bends

/-- **The form of one entry, for all inputs at once** (Theorem 15.20): at entry period `2^s` with
`s > 1`, finite raw type and conjugation roots, at every support pair, every cell, every placement
of the codes of the verification component at the cell and every record frame with its facts, the
fused record inputs `I` have inputs `A` of the complete entries, with the wire letters `A.W`, a group
`A.G` of slot moves and a domain `A.Dw` of shaped inputs of the datum with the wire adjoined that
contains the images of the shaped inputs of the datum with natural letter caps, such that every
shaped input of the domain that passes the gate, is read and has a top label `g` in the group has
the form of one entry (`EntryFormAt`) through the realization at the member of the slot atom of `g`.
-/
theorem entryForm_allInputs {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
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
      (∀ x, I.datum.LetterCapInput I.laws x → A.Dw (wembInput A.W x)) ∧
      ∀ g (hg : g ∈ A.G) (x : ShapedInput (I.datum.adjoinWire A.W)), A.Dw x → x.gate → x.IsRead →
        (I.datum.adjoinWire A.W).topLabel x.tree x.treeLabels = g → EntryFormAt (A.lab g hg).Rl x := by
  intro I
  obtain ⟨A⟩ := nonempty_entryAtomInputs_atFrames C hs finite roots pair S cell N Np hN R' X E CL PF hF
  refine ⟨A, A.hD, fun g hg x hx hgate hread htop => entryFormAt_of_inputs _ x ?_⟩
  exact (A.lab g hg).Q.hin x hgate hread (by rw [(A.lab g hg).hPD]; exact hx) htop

end SymPlGH.Paper.EntryForm
