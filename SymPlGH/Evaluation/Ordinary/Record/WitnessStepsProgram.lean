module

public import SymPlGH.Evaluation.Ordinary.Record.WitnessLayoutFold

/-!
# The witness steps as a program

From the layers of templates, `witnessStepsProg` prints the cap steps `witnessStepsT`: the layout fold
gives the product start and its caps, the inserted templates are flattened, and one step is printed per
cap from its index and its slot. The rotations in a comparison stay inside the state when the slot of each
cap is at most twice the length of the state before it (`capSlotT_le`, from the validity of the layers).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open Strand

section Programs

variable {m R : ℕ} [NeZero R] [NeZero m] (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m)
  (adjKind conjKind : Fin R → Fin R)

abbrev WitnessStepsProgram.SI (m R : ℕ) :=
  prodBitEncoding (prodBitEncoding (tlBits m R) (tlBits m R)) (prodBitEncoding natBitEncoding (templateBits m R))
open WitnessStepsProgram

/-- One cap step, from the inserted templates `B`, the caps `C`, and the index and entry of a cap. -/
def stepClient : Program ((List (TemplateEntry m R) × List (TemplateEntry m R)) × (ℕ × TemplateEntry m R))
    (CapStep m R) (SI m R) (capStepBits m R) := by
  let B := (projectFirst (tlBits m R) (tlBits m R)).comp (projectFirst _ (prodBitEncoding natBitEncoding (templateBits m R)))
  let C := (projectSecond (tlBits m R) (tlBits m R)).comp (projectFirst _ (prodBitEncoding natBitEncoding (templateBits m R)))
  let t := (projectFirst natBitEncoding (templateBits m R)).comp (projectSecond (prodBitEncoding (tlBits m R) (tlBits m R)) _)
  let e := (projectSecond natBitEncoding (templateBits m R)).comp (projectSecond (prodBitEncoding (tlBits m R) (tlBits m R)) _)
  let st := fun (n : Program _ ℕ (SI m R) natBitEncoding) =>
    (appendFramedList (templateBits m R)).comp (B.fanout ((takeFramedList (templateBits m R)).comp (n.fanout C)))
  let t1 := add.comp (t.fanout (constant (SI m R) natBitEncoding 1))
  exact ((compareTProg idLetter adjLetter conjLetter adjKind conjKind).comp ((eSlot.comp e).fanout (st t))).fanout
    ((testTProg adjLetter conjLetter adjKind conjKind).comp (st t1))

/-- The step client computes one witness step. -/
theorem stepClient_run (B C : List (TemplateEntry m R)) (t : ℕ) (e : TemplateEntry m R) :
    (stepClient idLetter adjLetter conjLetter adjKind conjKind).run ((B, C), (t, e)) =
      ((compareTProg idLetter adjLetter conjLetter adjKind conjKind).run (e.1.2.1, B ++ C.take t),
        (testTProg adjLetter conjLetter adjKind conjKind).run (B ++ C.take (t + 1))) := by
  simp only [stepClient, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    add_run, takeFramedList_run, appendFramedList_run]
  rfl

end Programs

/-! ## The slot of a cap -/

section Slots

open PlanarCounting.Statement Matrix

variable {m R D : ℕ} [NeZero R] [NeZero D] [NeZero m] (idLetter : Fin m)
  (L : ExactFieldPresentation) {d : ℕ} [NeZero d]
  (T : Fin m → Matrix (Fin d) (Fin d) L.K) (tagLetter : Fin R → Fin D → Fin m)

end Slots

end SymPlGH.Evaluation.Ordinary.TypedRecord
