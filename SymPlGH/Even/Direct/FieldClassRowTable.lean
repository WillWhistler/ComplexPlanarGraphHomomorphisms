module

public import SymPlGH.Even.Direct.FieldClassTable
public import SymPlGH.Problem.NativeField.NativeFieldRowBankLabel
public import SymPlGH.Problem.Native.NativeLeftMirrorSourceSign

@[expose] public section

attribute [local simp] Function.swap

/-!
# The field class of a left field is matched on the letter of its field current

Lemmas 14.13 and 14.21 (Section 14), Lemma 14.13 (the mirror on
`A_R`). A left field of the datum is a right field of the transposed datum, decoded there at the units `a`, `b`. Its
conjugate field current is a label `y` of `Bank_R` (`exists_rowFieldBankLabel`), and the letter of the key
`fieldCurrentKey true y u` carries, for the strand `A_L`, the restriction of the mixed cable of the mirror crossings at
`u` and `1`. The mirror crossing at a source is the adjoint of the original crossing, which is the crossing of the
transposed datum at the opposite unit (`originalSourceCrossing_of_mirror`): with `a = -u` and `b = -1` the cable is the
one of the field packet of the transposed datum, whose copied column gives the matched vector.

* `fieldColumnR`, `fieldColumnR_read`: the placed field column on the two sites of a current of `Bank_R`.
* `FramedProductData.mirrorSourceCrossing`: the mirror crossing at `u` is the crossing of the transposed datum at `-u`.
* `EvenTableLetters.fieldClass_matched_table_row`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle SymPlGH.Envelope
open scoped BigOperators Matrix Classical

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

local notation "embed" => D.presentation.field.complexEmbedding
local notation "LC" => (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "RC" => (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "pinsR" => physicalChannelNumbering (FieldReaderCycle.rightCarryColour q q)

omit [Nonempty (Fin q)] in
/-- **The mirror crossing is the crossing of the transposed datum at the opposite unit** (Lemma 14.13): the mirror of
the original source at `u` has the crossing of the transposed datum at `-u`. -/
theorem mirrorSourceCrossing (D : FramedProductData P₀ R₀) (divides : phasePeriod ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (hadamard : D.presentation.complexMatrix.IsHadamard)
    (control : CheckerboardEncoderControl D.residuePalette false LC D.presentation.field.complexEmbedding)
    (S : PlacedCheckerboardSource D.residuePalette false true LC RC D.presentation.field.complexEmbedding)
    (u : NativeSourceUnit period phasePeriod)
    (hS : S.matrix = leftPowerSourceMatrix (P := D.presentation) D.presentation.field.complexEmbedding u.val.val) :
    checkerboardSourceCrossing (S.mirrorSource control).matrix =
      checkerboardSourceCrossing
        (leftPowerSourceMatrix (P := D.transpose.presentation) D.presentation.field.complexEmbedding
          (u.negate divides).val.val) := by
  have h := D.originalSourceCrossing_of_mirror divides torsion hadamard (u.negate divides)
  rw [NativeSourceUnit.negate_negate] at h
  change checkerboardSourceCrossing S.matrixᴴ = _
  rw [checkerboardSourceCrossing_conjTranspose, hS, ← h, Matrix.conjTranspose_conjTranspose]

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

local notation "PT" => D.transpose.presentation
local notation "RT" => D.transpose.residuePalette
local notation "HT" => Matrix.of (fun x y => embed (D.transpose.presentation.block x y))
local notation "host" => neutralChannelWord false

end EvenTableLetters

end SymPlGH.Record.Direct
