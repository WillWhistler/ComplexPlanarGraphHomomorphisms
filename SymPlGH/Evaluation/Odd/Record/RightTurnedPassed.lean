module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyLetterMirror
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyLetterKron
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedTRCharts
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyOps
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwistCorners
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotOrbitSum
public import SymPlGH.Evaluation.Odd.Record.LandOfPinnedCopy

/-!
# The right action of a passed state is a left action through the passage (Lemma 15.17)

Lemma 15.17 (at the common reference the inclusions of the copies pass
the letters, `r_(B,S)(j_i ⊗ 1_S) = 1_S ⊗ ĵ_i` and `r_(B̂,Sᵛ)(ĵ_i ⊗ 1_(Sᵛ)) = 1_(Sᵛ) ⊗ j_i`; the right action on `dᵛ`
carried back through `d`).

An operator `D` on `R ⊗ Z` carried through the passage of a word `l` is the loop of `D` through `l`
(`RecordDatum.rightCutOp_eq_loopC`); for the value of an opened map `f` it is the value of `1_l ⊗ f`, read along the
splitting of the word (`RecordDatum.rightCutOp_unitValC`). If the passages `P_l`, `P_a` of the host through the letters
`l` and `a` pass a state `c`, `P (c ⊗ 1) = 1 ⊗ c`, then `1_l ⊗ (c ↦ G)` (the right action of `c` on `a` through `G`,
beside `l`) is the left action of `c` on `l a` through `(1_l ⊗ G P_a)(P_l ⊗ 1_a)`
(`RecordDatum.otensor_oid_stateActRO_of_passes`, from the monoidal identity `whisker_stateActR_of_passes`), also after a
slot twist (`RecordDatum.rightCutOp_unitValC_otwist_stateActRO_of_passes`): the carried right operator has the form of a
left turned operator on the pair word. A left pinned operator on the pair word lands on a refined piece from the pin
selection, the column readings through `A ⊗ B`, the commutations and the idempotence of the place cut
(`land_of_pinnedCopyJ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Cat

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

end Cat

namespace RecordDatum

section Loop

variable {Λ Y Z : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **The carried operator is the loop through the passage.** -/
theorem rightCutOp_eq_loopC (P : RefPassage Λ Y ℂ) (D : Matrix (Λ × Z) (Λ × Z) ℂ) :
    rightCutOp P D = loopC P D := by
  ext ⟨r, y', w'⟩ ⟨b, y, w⟩
  rw [loopC_apply]
  rfl

end Loop

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The value of an opened map carried through a word is the value of the map beside the word**, read along the
splitting of the word. -/
theorem rightCutOp_unitValC (l : List (Fin R.letters)) {u : List (Fin R.letters)} {f : R.OMap u u}
    (hf : R.OBimod laws f) :
    rightCutOp (R.wordPassC laws l) (R.unitValC laws f) =
      (R.unitValC laws (otensor laws (oid laws l) f)).submatrix
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim l u)).symm
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim l u)).symm := by
  have h := wordMatChart_whiskerLeft_wordRd laws l hf
  have e : (⟨l⟩ : WordCat laws) ◁ wordRd laws f = wordRd laws (otensor laws (oid laws l) f) := by
    rw [wordRd_otensor laws (obimod_oid laws l) hf, wordRd_oid, MonoidalCategory.id_tensorHom]
  rw [e, wordMatChart_wordRd laws (obimod_otensor (obimod_oid laws l) hf)] at h
  rw [h, rightCutOp_eq_loopC]
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp

end RecordDatum

section Joint

variable {r Y₁ Y₂ T H : Type} [Fintype r] [DecidableEq r] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂]
  [DecidableEq Y₂] [Fintype T] [DecidableEq T] [Fintype H]

/-- The place cut of a refined piece from the twisted right multiplications and the slices on the pair of letters:
`D = Σ_(h, h') w(h, h') (α R_h β ⊗ 1)(1 ⊗ σ_(h'))`. -/
def pinnedPlaceCutJ (α β : Matrix r r ℂ) (w : H × H → ℂ) (Rr : H → Matrix r r ℂ)
    (σ : H → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) : Matrix (r × (Y₁ × Y₂)) (r × (Y₁ × Y₂)) ℂ :=
  ∑ h, ∑ h', w (h, h') • (((α * Rr h * β) ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) *
    ((1 : Matrix r r ℂ) ⊗ₖ σ h'))

end Joint

end SymPlGH.Evaluation.Odd.Record
