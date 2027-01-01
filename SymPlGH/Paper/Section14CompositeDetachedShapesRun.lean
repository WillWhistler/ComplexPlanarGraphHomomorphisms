module

public import SymPlGH.Paper.Section14CompositeDetachedSplit
public import SymPlGH.Paper.Section14RecordDetachedRouteReady

/-!
# The readout leaves of the detached trees of the run are split (Section 14.10, Lemma 14.40; Lemma 14.43)

The five moves at the matrix of the datum keep the readout leaves of the detached trees split, given those of the
trees (`concrete_moveSpecKeepsR_detSplit`), and the entrance has no detached tree. So the readout leaves of the
detached trees of every record of the run have the shape of their absorbed crossings (`Record.detachedShapes_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

/-! ## At the matrix of the datum -/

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

/-- **The five moves at the matrix of the datum keep the readout leaves of the detached trees split**, given the
split readout leaves of the trees. -/
theorem concrete_moveSpecKeepsR_detSplit (W : RouteWireSystem X) (rk : ℕ) :
    ∀ kind, MoveSpecKeepsR D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) Record.DetSplit kind (concreteOp X W rk kind)
  | .contraction => moveSpecKeepsR_of_keeps _ _ _ _ _ _ _ _ _
      (m2_moveSpecKeeps_detSplit D _ _ _ _ _ (concreteFormOps X rk))
  | .shadedBigon => moveSpecKeepsR_of_keeps _ _ _ _ _ _ _ _ _
      (sbF_moveSpecKeeps_detSplit D _ _ _ _ _ (concreteFormOps X rk))
  | .unshadedBigon => moveSpecKeepsR_of_keeps _ _ _ _ _ _ _ _ _
      (ub_moveSpecKeeps_detSplit D _ _ _ _ _ (concreteFormOps X rk))
  | .shadedLeaf => sl_moveSpecKeepsR_detSplit D (recordKit X rk) (concreteKt X) _ _ (concretePM X)
      (concreteFormOps X rk) (fun Q w => by rw [recordKit_transport_src]; rfl) (fun t ws w => detachedMapR_src t ws w)
      (routeTest W) dispScalar
  | .unshadedLeaf => moveSpecKeepsR_of_keeps _ _ _ _ _ _ _ _ _
      (wlp_moveSpecKeeps_detSplit D _ _ _ _ _ (concreteFormOps X rk) (leafEmission_noDetached _ _ _))

/-- **The readout leaves of the detached trees of every record of the run are split** (Section 14.10, Lemma 14.40),
at the construction of the matrix of the datum: every readout leaf of the tree of a node `detached t w` of the
expressions has the shape of its absorbed crossings on the program of the record. -/
theorem Record.detachedShapes_run {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (x : Input D) :
    ∀ r ∈ (recordRun D (concreteEntrance X Cp) selectMove H.concrete.ops x).records, Record.DetachedShapes r := by
  have hall := Section14Pieces.keeps_recordsR H.concrete.pieces Record.DetSplit
    (fun x => fun e he t w hE => absurd hE (entranceWithForms_noDetached _ x _ _ _ _ e he t w))
    (fun kind => moveSpecKeepsR_shapedOp _ _ _ _ _ _ _ kind _ (concrete_moveSpecKeepsR_detSplit W Cp.tagPeriod kind)) x
  intro r hr
  exact (hall r hr).detachedShapes

end Route

end SymPlGH.Paper.Section14Composite
