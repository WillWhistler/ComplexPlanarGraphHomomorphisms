module

public import SymPlGH.Paper.Section14RecordAssemblyConcrete
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceReadouts

/-!
# The entrance at the matrix of the datum covers its faces and has split readout leaves (Lemma 14.21, Lemma 14.23)

The record of the entrance at the matrix of the datum (`concreteEntrance`) is the record of `D₀` with forms, named by
codes whose class wires do not depend on the grade (`routeCodes_classWire_one`); it is covered by the catalogue (the
invariant of the expansion at the entrance). So it covers its faces and has split readout leaves
(`concreteEntrance_coverSpec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Record SymPlGH.Source

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} (Cp : FramedCyclicPresentation D period')

/-- **The entrance at the matrix of the datum covers its faces, has split readout leaves and its maps of rotations
read sides of rotations**, at an entrance keeping the invariants of the run and of the expansion. -/
theorem concreteEntrance_coverSpec
    (hent : EntranceSpec D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteCat X) (concreteEntrance X Cp)) :
    EntranceCoverSpec D (recordKit X Cp.tagPeriod) (concreteCat X) (concreteEntrance X Cp) := fun x =>
  ⟨(entranceWithForms_coverSplit (routeCodes X Cp.tagPeriod) x (concreteWt X Cp x) (routeFormOps X Cp.tagPeriod)
    (concreteBoxes X Cp.tagPeriod) _ (concreteCat X) (routeCodes_classWire_one X Cp.tagPeriod)
    (hent x).2.2.2.2.2.covered).1,
  (entranceWithForms_coverSplit (routeCodes X Cp.tagPeriod) x (concreteWt X Cp x) (routeFormOps X Cp.tagPeriod)
    (concreteBoxes X Cp.tagPeriod) _ (concreteCat X) (routeCodes_classWire_one X Cp.tagPeriod)
    (hent x).2.2.2.2.2.covered).2, concreteEntrance_rotSides X Cp x⟩

end Route

end SymPlGH.Paper.Section14Record
