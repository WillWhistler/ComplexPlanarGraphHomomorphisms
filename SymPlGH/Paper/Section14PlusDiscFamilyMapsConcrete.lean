module

public import SymPlGH.Paper.Section14PlusDiscFamilyMapsRun
public import SymPlGH.Paper.Section14PlusDiscFamilyMapsPlain
public import SymPlGH.Paper.Section14PlusDiscFamilyMapsLeaf
public import SymPlGH.Paper.Section14PlusDiscFamilyMapsEntrance
public import SymPlGH.Paper.Section14PlusDiscFamilyMapsClearWLP
public import SymPlGH.Paper.Section14PlusDiscFamilyMapsClearWB
public import SymPlGH.Paper.Section14PlusDiscFamilyAllLegs
public import SymPlGH.Paper.Section14RecordAssemblyFinalConcrete
public import SymPlGH.Paper.Section14RecordPlusDatumProgramsKit

/-! The cost invariant for applied maps along the run (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}


theorem concrete_moveSpecMaps (W : RouteWireSystem X) :
    ∀ kind, MoveSpecMaps D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) kind (concreteOp X W Cp.tagPeriod kind) := by
  intro k x r d hr ha r' h
  cases k with
  | contraction => exact m2Op_mapsGrow (concreteFormOps X Cp.tagPeriod) h
  | shadedBigon =>
    change some (r.sbF d (concreteFormOps X Cp.tagPeriod)) = some r' at h
    rw [← Option.some.inj h]
    exact Record.sbF_mapsGrow (concreteFormOps X Cp.tagPeriod) r d
  | unshadedBigon => exact concreteUbOp_mapsGrow X Cp.tagPeriod W hr ha h
  | shadedLeaf => exact shadedLeafOp_mapsGrow (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar h
  | unshadedLeaf => exact concrete_wlpOp_mapsGrow X Cp.tagPeriod W x r d hr ha h

theorem Section14ConcreteParts.mapCosts {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) :
    H.concrete.pieces.MapCosts where
  entrance := concreteEntrance_mapsPaid X Cp
  moves k := (concrete_moveSpecMaps (Cp := Cp) W k).shaped

theorem Section14Concrete.fullLegsP_outcome (S : Section14Concrete X Cp)
    (hc : S.pieces.MapCosts) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) :
    (fullLegsP (datumKitPrograms X Cp.tagPeriod)).run r =
      legsFrom (recordKit X Cp.tagPeriod) r.program [] r.exprs := by
  obtain ⟨_,_,_,_,hinv,_⟩ := S.pieces.outcome_spec h
  exact fullLegsP_run _ r hinv (S.pieces.outcome_mapsPaid hc h)

/-- All item lists used by the gap program are computed at any outcome of the five moves. -/
theorem Section14ConcreteParts.fullLegsP_outcome {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    (fullLegsP (datumKitPrograms X Cp.tagPeriod)).run r =
      legsFrom (recordKit X Cp.tagPeriod) r.program [] r.exprs :=
  H.concrete.fullLegsP_outcome H.mapCosts h


end Route

end SymPlGH.Paper.Section14Record
