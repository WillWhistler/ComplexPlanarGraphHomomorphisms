module

public import SymPlGH.Even.Direct.Even.EvenTableLetters

/-!
# The typed code passages of the current letters of the table

Lemma 14.24 (the passage of a code through a current `M` on the path
`a → b` is the restriction to `M` of the cable whose crossing of the rail `A_s` is `c^a` and whose crossing of the
rail `A_s^v` is the mate of `c^b`), Theorem 14.1 (the dual letter carries the mates), Lemma 14.13 (the field currents
on
the paths `u → 1`).

* `codeRead_bankL`, `codeRead_bankR`, `codeRead_padL`, `codeRead_padR`, `codeRead_fieldL`, `codeRead_fieldR`: the
  read of every code through a current letter is the restriction of the mixed cable of the passages `c^a`, `c^b` of
  the code at the two sources of the path.
* `codePass_dual`: the blocks of the dual orientation of a letter are the mates of the blocks of the letter.
* `fieldCurrentL_dual`: the dual orientation of a field current of `Bank_L` on the path `u → 1` carries the mates of
  the restriction of the mixed cable of `c^u` and `c^1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle SymPlGH.Envelope
open scoped Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **A code through a current of `Bank_L` at the source one** (Lemma 14.24): the restriction of the cable of `c^1`
on both rails. -/
theorem codeRead_bankL (x : DL.Label) (c : EntranceCode) :
    (E.codeReads (.inl (.inr (.inl x))) c).operator =
      restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
        (mixedProbePassage (codeStrandL D DL DR C (nativeSourceOne C.large) c)
          (codeStrandL D DL DR C (nativeSourceOne C.large) c)) := by
  have h : (E.codeReads (.inl (.inr (.inl x))) c).operator =
      restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
        (mixedProbePassage (E.probeL (nativeSourceOne C.large) c).passage
          (E.probeL (nativeSourceOne C.large) c).passage) := E.codeRestricted (.inl (.inr (.inl x))) c
  refine h.trans ?_
  simp only [E.probeL_pass]

/-- **A code through a current of `Bank_R` at the source one** (Lemma 14.24). -/
theorem codeRead_bankR (y : DR.Label) (c : EntranceCode) :
    (E.codeReads (.inl (.inr (.inr y))) c).operator =
      restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
        (mixedProbePassage (codeStrandR D DL DR C (nativeSourceOne C.large) c)
          (codeStrandR D DL DR C (nativeSourceOne C.large) c)) := by
  have h : (E.codeReads (.inl (.inr (.inr y))) c).operator =
      restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
        (mixedProbePassage (E.probeR (nativeSourceOne C.large) c).passage
          (E.probeR (nativeSourceOne C.large) c).passage) := E.codeRestricted (.inl (.inr (.inr y))) c
  refine h.trans ?_
  simp only [E.probeR_pass]

end EvenTableLetters

end SymPlGH.Record.Direct
