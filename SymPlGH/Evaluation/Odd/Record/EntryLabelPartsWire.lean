module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireLabelParts
public import SymPlGH.Evaluation.Odd.Record.LabelPartsOutside
public import SymPlGH.Evaluation.Odd.Record.CompiledSupport

/-!
# The parts at every top label from the slot labels of the datum with the wire adjoined

Lemma 15.24 (the parts at one top label), Lemma 15.17 (the slot arrows act
by bijections of the members), Section 15 (the wire letters adjoined in front of the old letters),
Lemma 13.27 (the gate at the root).

The parts of Lemma 15.24 are built at the datum `R⁺ = R.adjoinWire W`, at the labels of a group `G` of slot moves
(the members of the slot atoms), and asked at `R` for every top label on a domain `D₀` of shaped inputs. At a label of
`G` they are the parts of `R⁺` on a domain containing the images of the inputs of `D₀`, read back along `wemb`
(`labelPartsAtOn_of_adjoinWire`). At a label outside `G`, which moves the letter atom read as `1`
when `G` contains the slot moves fixing it, the parts at the label `1` with the zero program of Lemma 15.24 give them
(`labelPartsAt_of_slot_ne`). So the parts at the labels of `G` at `R⁺` give the parts at every top label of `R`
(`labelPartsAt_of_adjoinWire_mem`), and the parts of Lemma 15.24 of record inputs over `R` on the inputs with natural
letter caps (`entryLabelParts_of_adjoinWire`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open Matrix

section Datum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : R.WireLetters)

/-- **The parts at every top label from the parts at the labels of a group at `R⁺`** (Section 15,
Lemmas 15.17 and 15.24), on a domain `D₀` of shaped inputs of `R`: at a label of the group, the
parts of `R⁺ = R.adjoinWire W` on a
domain containing the images of the inputs of `D₀`, read back along `wemb`; at a label outside it,
which moves the letter atom `c` read as `1` when the group contains the slot moves fixing `c`, the parts at the label
`1` with the zero program. The atom passes the letters of a set containing the letters of the words of the gated read
shaped inputs. -/
theorem labelPartsAt_of_adjoinWire_mem (hW : W.Laws) {laws' : (R.adjoinWire W).Laws} (b₀ : Fin R.letters) {d : ℕ}
    (code : R.Perms ↪ Fin d) (G : Subgroup R.Perms) {Dw : ShapedInput (R.adjoinWire W) → Prop}
    {D₀ : ShapedInput R → Prop} (hD : ∀ x, D₀ x → Dw (wembInput W x))
    (hG : ∀ g ∈ G, LabelPartsAtOn (R.adjoinWire W) laws' Dw code g)
    {ls : Set (Fin R.letters)} {c : R.Reg → L.K} (hc : R.IsLetterAtomOn laws ls c) (hζ : ∑ i, R.reading i * c i = 1)
    (hw : ∀ x : ShapedInput R, x.gate → x.IsRead → ∀ b ∈ x.word, b ∈ ls)
    (hfix : ∀ g, R.slotAction g *ᵥ c = c → g ∈ G) (g : R.Perms) : LabelPartsAtOn R laws D₀ code g := by
  by_cases h : g ∈ G
  · exact labelPartsAtOn_of_adjoinWire W hW b₀ code g hD (hG g h)
  · exact labelPartsAt_of_slot_ne code (labelPartsAtOn_of_adjoinWire W hW b₀ code 1 hD (hG 1 G.one_mem)) hc hζ hw
      fun h' => h (hfix g h')

end Datum

section Inputs

open SymPlGH.TwoSorted SymPlGH.Evaluation.Summation

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}

/-- **The parts of Lemma 15.24 of record inputs from the parts at the slot labels of their datum with the wire
adjoined** (Section 15, Lemmas 15.17 and 15.24): the parts at every top label of the datum of the inputs on the inputs
with natural letter caps, from the parts at the labels of a group of slot moves at `R⁺` on a domain containing their
images and the letter atom read as `1` (`labelPartsAt_of_adjoinWire_mem`). -/
theorem entryLabelParts_of_adjoinWire (I : OddRecordInputs D period) (W : I.datum.WireLetters) (hW : W.Laws)
    {laws' : (I.datum.adjoinWire W).Laws} (b₀ : Fin I.datum.letters) (G : Subgroup I.datum.Perms)
    {Dw : ShapedInput (I.datum.adjoinWire W) → Prop} (hD : ∀ x, I.datum.LetterCapInput I.laws x → Dw (wembInput W x))
    (hG : ∀ g ∈ G, LabelPartsAtOn (I.datum.adjoinWire W) laws' Dw I.code g) {ls : Set (Fin I.datum.letters)}
    {c : I.datum.Reg → I.L.K} (hc : I.datum.IsLetterAtomOn I.laws ls c)
    (hζ : ∑ i, I.datum.reading i * c i = 1)
    (hw : ∀ x : ShapedInput I.datum, x.gate → x.IsRead → ∀ b ∈ x.word, b ∈ ls)
    (hfix : ∀ g, I.datum.slotAction g *ᵥ c = c → g ∈ G) : EntryLabelParts I :=
  fun g =>
    let ⟨P, E, _, h⟩ := labelPartsAt_of_adjoinWire_mem W hW b₀ I.code G hD hG hc hζ hw hfix g
    ⟨P, E, h⟩

end Inputs

end SymPlGH.Evaluation.Odd.Record
