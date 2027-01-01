module

public import SymPlGH.Evaluation.Odd.Record.EntrySlotParts
public import SymPlGH.Evaluation.Odd.Record.CompiledChoiceInputs

/-!
# The parts of the complete entries at the fused frames from the phase inputs at the slot atoms

Lemmas 15.17 and 15.24.

`EntryAtomInputs I`: at record inputs `I`, the wire letters of the datum, the whole lifts of the datum with the wire
adjoined, the reading atom read as `1`, a group of slot moves of the whole lifts with, at each label, shared data, a
corner passing their readers above the slot atom of the label and the phase inputs at the slot atom in the types of its
charts, and a letter atom of the datum read as `1` whose fixing slot moves lie in the group. They give the parts of
the complete entries (`EntryAtomInputs.entry_label_parts`), and phase inputs of the fused inputs at every record frame
of the codes of the verification component give `RNatEntry` (`rnatEntry_of_atomInputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

section Inputs

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}

/-- **The phase inputs of the complete entries at record inputs** (Lemmas 15.17 and 15.24): the wire letters of the
datum with their laws and an old letter; the whole lifts of the datum with the wire adjoined, finitely many atoms; the
reading atom `e₀` read as `1`; a group `G` of slot moves of the whole lifts and, at every label of `G`, the inputs of
the label at the slot atom of the label: shared data, a corner passing their readers above the slot atom (the sum of
the atoms of its class under the transport along the readers, the type of the pieces being fixed along live transport),
a lawful reading of the slot atom in the types of the charts of that corner and the phase inputs at its member, on a
domain containing the images of the shaped inputs of the datum with natural letter caps; and a letter atom `c₁` of the
datum read as `1`, passing the letters of the words of the gated read shaped inputs, whose fixing slot moves lie in
`G`. -/
structure EntryAtomInputs (I : OddRecordInputs D period) where
  /-- The wire letters. -/
  W : I.datum.WireLetters
  hW : W.Laws
  /-- The laws of the datum with the wire adjoined. -/
  laws' : (I.datum.adjoinWire W).Laws
  /-- An old letter. -/
  b₀ : Fin I.datum.letters
  /-- The whole lifts of the datum with the wire adjoined. -/
  Wh : (I.datum.adjoinWire W).WholeLifts laws'
  /-- The atoms are finitely many. -/
  fin : Fintype Wh.Atom
  hWh : Wh.Laws
  hsplit : Wh.Split
  /-- The reading atom. -/
  e₀ : Wh.Atom
  hζ₀ : ∑ i, (I.datum.adjoinWire W).reading i * e₀.1 i = 1
  /-- The group of the slot moves of the labels. -/
  G : Subgroup I.datum.Perms
  hGW : G ≤ Wh.slotGroup
  /-- The domain of the phase data: it contains the images of the shaped inputs of the datum with natural letter caps.
  -/
  Dw : ShapedInput (I.datum.adjoinWire W) → Prop
  hD : ∀ x, I.datum.LetterCapInput I.laws x → Dw (wembInput W x)
  /-- The inputs of the labels at their slot atoms. -/
  lab : ∀ g (hg : g ∈ G), WholeLifts.LabelInputs hWh hsplit (WholeLifts.slotAtom hWh g (hGW hg) e₀) I.code g Dw
  snake : (I.datum.adjoinWire W).Snake
  /-- The letters passed by the letter atom. -/
  ls : Set (Fin I.datum.letters)
  /-- The letter atom read as `1`. -/
  c₁ : I.datum.Reg → I.L.K
  hc : I.datum.IsLetterAtomOn I.laws ls c₁
  hζ : ∑ i, I.datum.reading i * c₁ i = 1
  hw : ∀ x : ShapedInput I.datum, x.gate → x.IsRead → ∀ b ∈ x.word, b ∈ ls
  hfix : ∀ g, I.datum.slotAction g *ᵥ c₁ = c₁ → g ∈ G

/-- **The parts of the complete entries from their phase inputs** (`entryLabelParts_of_atomInputs`). -/
theorem EntryAtomInputs.entry_label_parts {I : OddRecordInputs D period} (A : EntryAtomInputs I) :
    EntryLabelParts I := by
  have := A.fin
  exact entryLabelParts_of_atomInputs I A.W A.hW A.b₀ A.hWh A.hsplit A.e₀ A.hζ₀ A.G A.hGW A.hD A.lab A.snake A.hc
    A.hζ A.hw A.hfix

end Inputs

/-- **The parts of the complete entries at every record frame of the codes of the verification component from the
phase inputs there** (Lemmas 15.17 and 15.24): phase inputs of the fused inputs at every record
frame rooted below the cell's position give the parts of the complete entries there for every top label. -/
theorem rnatEntry_of_atomInputs
    (h : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (N : FrobNewCodes S) (Np : N.Placement), RNatCodes cell Np →
          ∀ {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
            (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
              (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
            (E : X.ExtendedReaders) {q' : ℕ}
            (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
              (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
            (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q'),
            RNatFrameFacts cell Np R' (cell.cellFrameSlot N Cd false cell.lastSlotL)
                (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF →
              Nonempty (EntryAtomInputs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws))) :
    RNatEntry := by
  intro q P Rp D s C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E q' CL PF hF
  exact (h C hs finite roots pair S cell N Np hN R' X E CL PF hF).some.entry_label_parts

end SymPlGH.Evaluation.Odd.Record
