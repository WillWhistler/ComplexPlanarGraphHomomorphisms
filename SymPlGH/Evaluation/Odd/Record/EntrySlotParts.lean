module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomPhaseInputs
public import SymPlGH.Evaluation.Odd.Record.EntryLabelPartsWire

/-!
# The parts of the complete entries of record inputs from the members of the slot atoms

Lemma 15.24 (at the member of the slot orbit reached by a top label, the inputs of that label; the type
is fixed along live transport while the support moves with each reader), Lemma 15.17.

* `WholeLifts.PassingCorner`: a central self-adjoint idempotent passing the readers of the pieces, with lawful charts
  of the readers cut by it and the readers live at an atom reaching an atom. The sum of the atoms of a class closed
  under the transport along the readers is such a corner, with the charts of the type of the class.
* `WholeLifts.LabelInputs`: the inputs of a top label at an atom: shared data, a corner passing their readers above
  the atom and the phase inputs there; they give the parts at the label (`LabelInputs.label_parts`, by
  `WholeLifts.labelPartsAt_of_atomInputs` at the corner).
* `entryLabelParts_of_atomInputs`: the parts of Lemma 15.24 of record inputs over a datum `R`, from the whole lifts of
  `R⁺ = R.adjoinWire W` and the inputs of the labels of a group `G` of slot moves at their slot atoms, on a domain
  containing the images of the shaped inputs of `R` with natural letter caps, read back to `R` at the labels of `G` and
  given by the zero program at the others (`entryLabelParts_of_adjoinWire`), when `G` contains the slot moves fixing
  the letter atom read as `1`. The shared data and the corner may differ from label to label.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Phase (PhysPhaseProgram)
open RecordDatum Matrix
open SymPlGH.TwoSorted SymPlGH.Evaluation.Summation

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A corner passing the readers** (Section 15): a central self-adjoint idempotent `c` with
`c Θ_a = Θ_a c` for the readers of the pieces, charts of the readers cut by `c` with their laws, the reader laws, and
every reader cut by `c` live at an atom reaching an atom. -/
structure PassingCorner (W : R.WholeLifts laws) (S : VerShared R laws) where
  /-- The corner. -/
  c : R.Reg → L.K
  /-- The readers cut by the corner. -/
  rd : R.PieceReaders S.base
  /-- The charts of the cut readers. -/
  Ch : W.LocalCharts rd
  hCh : Ch.Laws
  hrd : ∀ a, rd a = ocut R c (S.reader a)
  hR : W.ReaderLaws rd
  hc : R.IsCentral c
  hci : R.prod c c = c
  hcs : R.star c = c
  hpass : ∀ a, ocut R c (S.reader a) = rcut laws c (S.reader a)
  hreach : ∀ (a : Fin S.pieces) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none

variable {W : R.WholeLifts laws}

/-- **The inputs of a top label at an atom** (Lemmas 15.17 and 15.24): shared data, a corner passing their readers
above the atom `e`, a lawful reading of `e` in the types of the charts of the corner, phase data on the domain `D`
whose conjugation is that of the record field, at the member of `e` for that data, the sites read back to the pieces,
and the inputs of Lemma 15.24 at the label `g`. -/
structure LabelInputs (hW : W.Laws) (hsplit : W.Split) (e : W.Atom) {d : ℕ} (code : R.Perms ↪ Fin d)
    (g : R.Perms) (D : ShapedInput R → Prop) where
  /-- The shared data. -/
  S : VerShared R laws
  /-- The corner above the atom. -/
  K : W.PassingCorner S
  hK : R.prod e.1 K.c = e.1
  /-- The reading of the atom. -/
  ρ : W.AtomReading K.Ch.ty S.spin S.parity e
  hρ : ρ.Laws
  /-- The phase data on the domain. -/
  P : PhaseRecipe R laws
  hPD : P.dom = D
  hconj : ∀ c : L.K, P.conj' (P.ι (R.conj c)) = P.ι c
  hconj2 : ∀ c, P.conj' (P.conj' c) = c
  /-- The realization condition at the member of the atom. -/
  Rl : (atomMember S K.Ch K.c hW hsplit e hK ρ hρ).Realizes P
    (R.recordTreeEncodingV laws P code code.injective R.slotAct)
  /-- The sites read back to the pieces. -/
  piece : Fin P.sites.types → Fin S.pieces
  hpiece : ∀ a, piece (Rl.siteOf a) = a
  /-- The inputs of Lemma 15.24 at the label. -/
  Q : AtomStepInputs S K.Ch K.c hW hsplit e hK ρ hρ code Rl g

/-- **The parts at a top label from its inputs at an atom** (`labelPartsAt_of_atomInputs` at the corner), the atom
reading the block after `α_g⁻¹`. -/
theorem LabelInputs.label_parts [Fintype W.Atom] {hW : W.Laws} {hsplit : W.Split} {e : W.Atom} {d : ℕ}
    {code : R.Perms ↪ Fin d} {g : R.Perms} {D : ShapedInput R → Prop} (A : LabelInputs hW hsplit e code g D)
    (snake : R.Snake) (hread : ∑ i, R.reading i * (R.slotAction g⁻¹ *ᵥ e.1) i = 1) :
    LabelPartsAtOn R laws D code g :=
  A.hPD ▸ labelPartsAt_of_atomInputs A.S A.K.Ch A.K.c hW hsplit e A.hK A.ρ A.hρ A.P A.hconj A.hconj2 code A.Rl
    A.piece A.hpiece g A.Q A.K.hCh snake A.K.hrd A.K.hR A.K.hc A.K.hci A.K.hcs A.K.hpass A.K.hreach hread

end RecordDatum.WholeLifts

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}

/-- **The parts of the complete entries from the inputs of the labels at the slot atoms**
(Lemmas 15.17 and 15.24): the whole lifts `Wh` of the datum with the wire adjoined, the reading atom `e₀` read as
`1`, a group `G` of slot moves of the whole lifts, at every label of `G` its inputs at the slot atom of the label
(shared data, a corner passing their readers above it and the phase inputs) on a domain containing the images of the
shaped inputs of the datum with natural letter caps; and a letter atom of the datum read as `1`, passing the letters
of the words of the gated read shaped inputs, whose fixing slot moves lie in `G`. -/
theorem entryLabelParts_of_atomInputs (I : OddRecordInputs D period) (W : I.datum.WireLetters) (hW : W.Laws)
    {laws' : (I.datum.adjoinWire W).Laws} (b₀ : Fin I.datum.letters) {Wh : (I.datum.adjoinWire W).WholeLifts laws'}
    [Fintype Wh.Atom] (hWh : Wh.Laws) (hsplit : Wh.Split)
    (e₀ : Wh.Atom) (hζ₀ : ∑ i, (I.datum.adjoinWire W).reading i * e₀.1 i = 1)
    (G : Subgroup I.datum.Perms) (hGW : G ≤ Wh.slotGroup) {Dw : ShapedInput (I.datum.adjoinWire W) → Prop}
    (hD : ∀ x, I.datum.LetterCapInput I.laws x → Dw (wembInput W x))
    (lab : ∀ g (hg : g ∈ G), WholeLifts.LabelInputs hWh hsplit (WholeLifts.slotAtom hWh g (hGW hg) e₀) I.code g Dw)
    (snake : (I.datum.adjoinWire W).Snake)
    {ls : Set (Fin I.datum.letters)} {c₁ : I.datum.Reg → I.L.K} (hc : I.datum.IsLetterAtomOn I.laws ls c₁)
    (hζ : ∑ i, I.datum.reading i * c₁ i = 1)
    (hw : ∀ x : ShapedInput I.datum, x.gate → x.IsRead → ∀ b ∈ x.word, b ∈ ls)
    (hfix : ∀ g, I.datum.slotAction g *ᵥ c₁ = c₁ → g ∈ G) :
    EntryLabelParts I :=
  entryLabelParts_of_adjoinWire I W hW b₀ G hD
    (fun g hg => (lab g hg).label_parts snake (WholeLifts.slotAtom_reads hWh g (hGW hg) e₀ hζ₀)) hc hζ hw hfix

end SymPlGH.Evaluation.Odd.Record
