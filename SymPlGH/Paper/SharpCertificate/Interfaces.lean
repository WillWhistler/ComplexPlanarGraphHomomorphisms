module

public import SymPlGH.Paper.SharpCertificate.GradeOne

/-!
# The two statements on the entrance used by the sharper certificate

* `GradeOneJunctions`: with the phase period `2h` and residue orders dividing `2h`, the stored strings of both shores
  have junctions of grade one at `h` grades.
* `ClosingPadsDrop`: seed data whose strings are the stored row strings and the duals of the padded carries, with their
  vectors, give seed data with the same grades whose string of degree `j` has at most `2j` letters (the closing pad on
  the path from the source one to itself left out) and whose decoder words are no longer.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.NativeOwner

/-- **The junctions of grade one at `h` grades**: for the phase period `2h` and residue orders dividing `2h`, the
junctions of grade one of the row strings and of the column strings, from the string of degree one to the strings of
degrees one and `h`. -/
def GradeOneJunctions : Prop :=
  ∀ {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
    {D : FramedProductData P₀ R₀}
    {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
      (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
    {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
      (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
    {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
    (E : EvenTableLetters D DL DR C) (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)
    (h : ℕ), 1 ≤ h → phasePeriod = 2 * h → D.residuePalette.leftOrder ∣ 2 * h →
      D.residuePalette.rightOrder ∣ 2 * h →
      RowGradeOneJunction E divides twoPower h ∧ ColumnGradeOneJunction E divides twoPower h

/-- **The closing pads of the strings can be left out**: seed data with the stored row strings and the duals of the
padded carries as strings, with their vectors, give seed data with the same number of grades whose string of degree
`j` has at most `2j` letters and whose decoder words are no longer than before. -/
def ClosingPadsDrop : Prop :=
  ∀ {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
    {D : FramedProductData P₀ R₀}
    {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
      (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
    {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
      (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
    {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
    (E : EvenTableLetters D DL DR C) (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)
    {N : ℕ} (data : EntranceSeedData E N),
    (∀ j, data.str false j = rowStringWord D DL DR C divides twoPower j) →
    (∀ j, data.str true j = WordNode.dualWord (paddedWord D DL DR C (stringLabel C divides twoPower j))) →
    data.vec false = E.rowStringVec divides twoPower → data.vec true = E.columnVec divides twoPower →
    ∃ data' : EntranceSeedData E N, (∀ s j, 1 ≤ j → j ≤ N → (data'.str s j).length ≤ 2 * j) ∧
      ∀ s m, (data'.dd s m).word.length ≤ (data.dd s m).word.length

end SymPlGH.Decision.Even.Exist
