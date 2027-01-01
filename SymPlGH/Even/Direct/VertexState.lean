module

public import SymPlGH.Even.Direct.CarryMateDual
public import SymPlGH.Even.Direct.FieldDecoderColumn
public import SymPlGH.Problem.Native.NativeBodyWordGrouping

/-!
# The vertex state of a column vertex as a paid state

Section 14 (`beta_v = a_(r,0)^* f = (I_(W_r) ⊗ k_f)(coev ⊗ f)`), Lemma 14.12
( `W_(s,r)^v = W_(s,-r)`), Lemmas 14.13 and 14.20 (the field state
becomes `J f` on the field current). At a column vertex of grade `g` the decoder of Lemma 14.13 reads the input word
`Z_in`: the carry of the mate of the string carry of degree `g` (the power `-g` on the path `1 → 1 + 2g`) and the field
current. The old state of the vertex is `coev ⊗ J f`: the genuine cup of the decoder carry, its dual leg read as the
string carry of degree `g` (Lemma 14.12) and encoded by its pads, beside the field state on the current. It is an actual
state on the word `E_g Z_in`, `E_g` the padded string of degree `g`, with the vector `ι(x, c) F(z)`.

* `EvenTableLetters.vertexInput`, `vertexPacket`: the input word of the decoder and the word of the vertex state.
* `EvenTableLetters.vertexVector`, `vertexState`: the vertex state, from a paid field state on the current.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The input word of the column decoder at grade `g`** (Lemmas 14.13 and 14.20): the carry of the mate of
the string carry of degree `g`, on the path `1 → 1 + 2g`, followed by the field current on the path `1 + 2g → 1`. -/
def vertexInput (g : ℕ) {x : DL.Label} (fl : E.ColumnFieldLetter x (stringLabel C divides twoPower g).start) :
    E.WordPacket [(tableLetterIndex D DL DR (.inl (.inl (columnCarry C.large
        (stringLabel C divides twoPower g).mate.power (stringLabel C divides twoPower g).start
        (stringLabel C divides twoPower g).mate.property))), false),
      (tableLetterIndex D DL DR fl.key, false)] :=
  E.columnPacket (stringLabel C divides twoPower g).mate.power (stringLabel C divides twoPower g).start
    (stringLabel C divides twoPower g).mate.property fl

/-- **The word packet of the vertex state** (Lemma 14.20): the padded string of degree `g` followed by the input word
of the decoder. -/
def vertexPacket (g : ℕ) {x : DL.Label} (fl : E.ColumnFieldLetter x (stringLabel C divides twoPower g).start) :=
  E.appendChain (E.paddedChain (stringLabel C divides twoPower g)) (E.vertexInput divides twoPower g fl)

/-- The vector of the vertex state: the encoded class vector of the class of the decoder carry beside the field
state. -/
def vertexVector (g : ℕ) (fv : Fin L.split.blockCount → ℂ)
    (y : (E.paddedChain (stringLabel C divides twoPower g)).Index × (Fine × Fin L.split.blockCount)) : ℂ :=
  padInsert D DL DR y.1 y.2.1 * fv y.2.2

/-- **The vertex state** (Lemmas 14.12, 14.13 and 14.20): the genuine cup of the decoder carry, its dual
leg read as the string carry and encoded by its pads, beside a paid field state `F` on the field current: an actual
state on the cut of the word of the vertex state with the vector `ι(x, c) F(z)`. -/
def vertexState (g : ℕ) {x : DL.Label} (fl : E.ColumnFieldLetter x (stringLabel C divides twoPower g).start)
    {fv : Fin L.split.blockCount → ℂ}
    (field : (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap fl.packet.cut
      (Matrix.of fun z (_ : Unit) => fv z)) :
    (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap
      ((E.paddedChain (stringLabel C divides twoPower g)).packet.cut.tensor
        ((C.packetAt DL.control (stringLabel C divides twoPower g).mate).val.cut.tensor fl.packet.cut))
      (Matrix.of fun y (_ : Unit) => E.vertexVector divides twoPower g fv y) := by
  let dec := (C.packetAt DL.control (stringLabel C divides twoPower g).mate).val
  let cup := dec.cut.oppositeGenuineCup DL.control
  let W := (C.mateDual DL.control (stringLabel C divides twoPower g)).series
    (E.paddedWrite (stringLabel C divides twoPower g))
  let part1 := cup.series (W.tensor (NativePacketCut.PaidMap.identity dec.cut))
  let part2 := part1.tensor field
  let PE := NativeBodyPort.ofPacket (I := Fin q) (E.paddedChain (stringLabel C divides twoPower g)).packet
  let PD := NativeBodyPort.ofPacket (I := Fin q) dec
  let PF := NativeBodyPort.ofPacket (I := Fin q) fl.packet
  let part3 := (NativeBodyPort.Reindex.leftUnit
    (NativeBodyPort.empty : NativeBodyPort D.residuePalette D.presentation.field.complexEmbedding (Fin q))).chart.input
      part2
  let part4 := (NativeBodyPort.Reindex.assocRight PE PD PF).chart.output part3
  refine part4.castMatrix ?_
  ext ⟨y, c, z⟩ ⟨⟩
  have l2 : (NativeBodyPort.Reindex.assocRight PE PD PF).chart.labels (y, c, z) = ((y, c), z) := rfl
  simp only [Matrix.submatrix_apply, id, l2]
  generalize (NativeBodyPort.Reindex.leftUnit
    (NativeBodyPort.empty : NativeBodyPort D.residuePalette D.presentation.field.complexEmbedding (Fin q))).chart.labels
      PUnit.unit = w
  obtain ⟨⟨⟩, ⟨⟩⟩ := w
  simp only [Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, pairingRow, Matrix.one_apply,
    Matrix.of_apply, Fintype.sum_prod_type, vertexVector, Matrix.mul_one]
  congr 1
  simp

end EvenTableLetters

end SymPlGH.Record.Direct
