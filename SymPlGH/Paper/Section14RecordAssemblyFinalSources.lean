module

public import SymPlGH.Paper.Section14RecordAssemblyFinalConcrete
public import SymPlGH.Paper.Section14CompositeSourcesConcrete
public import SymPlGH.Paper.Section14CompositeSourcesMoveLeafOp
public import SymPlGH.Paper.Section14CompositeSourcesMoveShaded
public import SymPlGH.Paper.Section14CompositeSourcesWBStageMove
public import SymPlGH.Paper.Section14CompositeSourcesWLPConcrete
public import SymPlGH.Paper.Section14RecordMoveWBClearSpec

/-!
# The sources of the nodes with discs at the matrix of the datum (Lemma 14.43)

At the matrix of the datum the contraction, the shaded bigon and the shaded leaf check the sources of the nodes with
discs (`m2_moveSpecSrc`, `sbF_moveSpecSrc`, `shadedLeaf_moveSpecSrc`), and so does the unshaded bigon
(`concrete_unshadedBigon_moveSpecSrc`) and the unshaded doubled leaf (`concrete_wlp_moveSpecSrc`). So every record of the run of
the construction at the matrix of the datum has bounded ports (`Section14ConcreteParts.sourcesBounded`, from
`Section14Concrete.sourcesBounded`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14Composite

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

/-- **The five moves at the matrix of the datum check the sources of the nodes with discs.** -/
theorem concrete_moveSpecSrc (W : RouteWireSystem X) :
    ∀ kind, MoveSpecSrc D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) kind (concreteOp X W Cp.tagPeriod kind)
  | .contraction => m2_moveSpecSrc D _ _ (concreteFormOps X Cp.tagPeriod)
  | .shadedBigon => sbF_moveSpecSrc (concreteFormOps X Cp.tagPeriod) (recordKit_rotSrc X Cp.tagPeriod) D _ _
      (recordKit_detachedLocal X Cp.tagPeriod) (fun b => (recordKit_base_vac X Cp.tagPeriod b).2.1)
  | .unshadedBigon => concrete_unshadedBigon_moveSpecSrc X Cp.tagPeriod W
      (wbClearSpec_rec _ (recordKit_detachedLocal X Cp.tagPeriod) (recordKit_bank_letters X Cp.tagPeriod))
  | .shadedLeaf => shadedLeaf_moveSpecSrc D (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar
      (recordKit_detachedLocal X Cp.tagPeriod) (fun b => (recordKit_base_vac X Cp.tagPeriod b).2.1)
      (recordKit_rotSrc X Cp.tagPeriod) (recordKit_detachedSrc X Cp.tagPeriod)
  | .unshadedLeaf => concrete_wlp_moveSpecSrc (X := X) (rk := Cp.tagPeriod) W

/-- **The sources of the nodes with discs of every record of the run are bounded ports** (Lemma 14.43, 'A port is
bounded') at the construction of the matrix of the datum from its clauses. -/
theorem Section14ConcreteParts.sourcesBounded {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature) (x : Input D) :
    ∀ r ∈ (recordRun D (concreteEntrance X Cp) selectMove H.concrete.ops x).records,
      Record.SourcesBounded (concreteCat X) leg (recordKit X Cp.tagPeriod) r :=
  Section14Composite.Section14Concrete.sourcesBounded Cp H.concrete (concrete_moveSpecSrc W) leg x

end Route

end SymPlGH.Paper.Section14Record
