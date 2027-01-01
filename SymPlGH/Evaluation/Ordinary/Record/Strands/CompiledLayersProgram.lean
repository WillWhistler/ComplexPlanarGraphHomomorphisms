module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledLayersCost

/-!
# The template layers of the compiled expression as a program

See Lemmas 17.26 and 17.27. From the group codes, `compiledLayersSProgram` prints the
template layers on strands of the compiled expression (`compiledLayersS` with the rule `stdConfig`):
the layer codes of the groups, annotated with the numbers of readers before them, are folded by the
pass `stepS` (a costed fold: `measure_stepS`, `size_stepS`), and the root layer is put in front
(`compiledLayersSProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement
open Strand

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) [NeZero T.letters] {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  {m R : ℕ} [NeZero R] [NeZero m] (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))

/-- The layer codes of the group codes. -/
def layerCodesProgram : Program (List (GroupCode M)) (List (LayerCode T.letters M))
    (listBitEncoding (groupCodeBits M)) (listBitEncoding (layerCodeBits T.letters M)) :=
  (flattenFramedList (layerCodeBits T.letters M)).comp
    (mapFramedList (groupLayersProgram ρ roleCode (fun a : Fin T.letters => a)))

/-- The layer code program computes the codes of the layers of the groups. -/
theorem layerCodesProgram_run (groups : List (Group N W)) :
    (layerCodesProgram ρ roleCode).run (groups.map (encodeGroup roleCode)) =
      (groups.flatMap (Group.layers ρ.words)).map (layerCode ρ roleCode (fun a : Fin T.letters => a)) := by
  simp only [layerCodesProgram, Program.comp_run, mapFramedList_run, flattenFramedList_run, List.map_map,
    List.map_flatMap]
  rw [List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro g _
  simp only [Function.comp, groupLayersProgram_run, decodeGroup_encodeGroup]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
