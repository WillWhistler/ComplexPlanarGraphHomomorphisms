module

public import SymPlGH.Paper.Section14PlusPortGrowLeaf
public import SymPlGH.Paper.Section14RecordFormCodesTargetsEntrance
public import SymPlGH.Paper.Section14RecordAssemblyFinalConcrete
public import SymPlGH.Paper.Section14RecordDetachedReadyMoves

/-!
# The local tensors in the ports of the constructions (C1) along the run (Section 14.10, Lemma 14.43, (C1))

The contents of the faces of the entrance are written by steps that grow the expressions with bounded ports: boxes with
their completed maps, cups, rotations, closings, fixed scalars and juxtapositions, whose composite composes the
gathering map, a fixed map of the kit written just before it, with the tensor product of the two maps
(`entranceWithForms_portInv`). The five moves at the matrix of the datum grow the expressions with bounded ports
(`concreteOp_portGrow`). So in every record of the run, and in the closed record of every outcome, the node to which a
map is applied and the first map of every composite have at most one local tensor in their ports
(`Section14ConcreteParts.records_portShape`, `Section14ConcreteParts.outcome_portShape`; Lemma 14.43, (C1): one local
tensor `Λ`, or none).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

/-! ## The entrance -/

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (banks : List ℕ) (base₀ : ℕ)

theorem boxStep_portGrow (R L : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record) :
    PortGrow r (boxStep banks base₀ R L tag t g r).1 :=
  PortGrow.pushFree _ (by simp [ENode.isC1])

theorem cupStep_portGrow (p : ℕ) (r : Record) : PortGrow r (cupStep p r).1 :=
  PortGrow.pushFree _ (by simp [ENode.isC1])

theorem scalarStep_portGrow (c : ℕ) (rf : Record × BVForm) : PortGrow rf.1 (scalarStep c rf).1 :=
  PortGrow.pushFree _ (by simp [ENode.isC1])

theorem scalarsStep_portGrow : ∀ (cs : List ℕ) (rf : Record × BVForm), PortGrow rf.1 (scalarsStep cs rf).1
  | [], _ => PortGrow.refl _
  | c :: cs, rf => by
    show PortGrow rf.1 (scalarsStep cs (scalarStep c rf)).1
    exact (scalarStep_portGrow c rf).trans (scalarsStep_portGrow cs _)

/-- **A juxtaposition of the entrance grows the expressions with bounded ports**: its composite composes the
gathering map, a fixed map of the kit written just before it. -/
theorem juxtStep_portGrow (f₁ : BVForm) (rf : Record × BVForm) : PortGrow rf.1 (juxtStep banks base₀ ops f₁ rf).1 := by
  refine (PortGrow.pushFree rf.1 (l := [_]) (by simp [ENode.isC1])).trans
    (PortGrow.pushExprs _ (juxtNodes_portBlock' _ _ _ _ _ ?_))
  simp only [Record.pushExprs_eq]
  exact portBound_block (k := 0) rfl (by simp [ENode.portLocals])

theorem rotStep_portGrow (p k : ℕ) (rf : Record × BVForm) : PortGrow rf.1 (rotStep ops p k rf).1 :=
  PortGrow.pushExprs _ (rotateNodes_portBlock ops _ _ _ _)

end Steps

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

theorem sectorStep_portGrow (s : Bool) (key m o k : ℕ) (r : Record) :
    PortGrow r (sectorStep C x wt ops B banks s key m o k r).1 := by
  unfold sectorStep
  split_ifs
  · exact boxStep_portGrow _ _ _ _ _ _ _ _
  · exact cupStep_portGrow _ _
  · exact (boxStep_portGrow _ _ _ _ _ _ _ _).trans (rotStep_portGrow ops _ _ _)
  · exact ((((boxStep_portGrow _ _ _ _ _ _ _ _).trans (rotStep_portGrow ops _ _ _)).trans
      (boxStep_portGrow _ _ _ _ _ _ _ _)).trans (juxtStep_portGrow ops banks _ _ _)).trans (closeStep_portGrow _ _ _)

theorem dartStep_portGrow (d : Fin (board D x).dartCount) (r : Record) :
    PortGrow r (dartStep C x wt ops B banks d r).1 :=
  sectorStep_portGrow C x wt ops B banks _ _ _ _ _ r

theorem pairStep_portGrow (dR dL : Fin (board D x).dartCount) (r : Record) :
    PortGrow r (pairStep C x wt ops B banks dR dL r).1 := by
  unfold pairStep
  exact (((((((boxStep_portGrow _ _ _ _ _ _ _ _).trans (rotStep_portGrow ops _ _ _)).trans
    (dartStep_portGrow C x wt ops B banks dR _)).trans (juxtStep_portGrow ops banks _ _ _)).trans
    (closeStep_portGrow _ _ _)).trans (rotStep_portGrow ops _ _ _)).trans
    (dartStep_portGrow C x wt ops B banks dL _)).trans (juxtStep_portGrow ops banks _ _ _) |>.trans
    (closeStep_portGrow _ _ _)

theorem pairsRest_portGrow : ∀ (l : List (Fin (board D x).dartCount)) (rf : Record × BVForm),
    PortGrow rf.1 (pairsRest C x wt ops B banks l rf).1
  | dR :: dL :: l, rf => by
    rw [pairsRest]
    exact ((pairStep_portGrow C x wt ops B banks dR dL rf.1).trans (juxtStep_portGrow ops banks _ _ _)).trans
      (pairsRest_portGrow l _)
  | [], _ => PortGrow.refl _
  | [_], _ => PortGrow.refl _

theorem faceStep_portGrow (d : Fin (board D x).dartCount) (r : Record) :
    PortGrow r (faceStep C x wt ops B banks d r).1 := by
  unfold faceStep
  split
  · exact (pairStep_portGrow C x wt ops B banks _ _ r).trans (pairsRest_portGrow C x wt ops B banks _ _)
  · exact boxStep_portGrow _ _ _ _ _ _ _ _

theorem facesStep_portGrow : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record),
    PortGrow r (facesStep C x wt ops B banks first ds r).1
  | _, [], _ => PortGrow.refl _
  | first, d :: ds, r => by
    simp only [facesStep]
    refine PortGrow.trans ?_ (facesStep_portGrow false ds _)
    split
    · exact (faceStep_portGrow C x wt ops B banks d r).trans (scalarsStep_portGrow _ _)
    · exact faceStep_portGrow C x wt ops B banks d r

/-- **The expressions of the record of `D₀` with forms have bounded ports** (Lemma 14.21, proof of Lemma 14.23,
`Boxes`). -/
theorem entranceWithForms_portInv : ExprsPortInv (entranceWithForms C x wt ops B banks).exprs := by
  have h := facesStep_portGrow C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)
  exact (PortGrow.congr_right (r₃ := entranceWithForms C x wt ops B banks) rfl h).inv
    (by simpa [entranceBase] using ExprsPortInv.nil)

end Instance

/-! ## The moves and the run at the matrix of the datum -/

section Concrete

open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

variable (X Cp) in
/-- **The expressions of the entrance at the matrix of the datum have bounded ports.** -/
theorem concreteEntrance_portInv (x : Input D) : ExprsPortInv (concreteEntrance X Cp x).exprs :=
  entranceWithForms_portInv _ _ _ _ _ _

/-- **The five moves at the matrix of the datum grow the expressions with bounded ports.** -/
theorem concreteOp_portGrow (W : RouteWireSystem X) (rk : ℕ) :
    ∀ (kind : MoveKind) (r r' : Record) (d : ℕ), concreteOp X W rk kind r d = some r' → PortGrow r r'
  | .contraction, _, _, _, h => m2Op_portGrow (concreteFormOps X rk) h
  | .shadedBigon, r, _, d, h => by
      simp only [concreteOp, Option.some.injEq] at h
      subst h
      exact Record.sbF_portGrow (concreteFormOps X rk) r d
  | .unshadedBigon, _, _, _, h =>
      ubOp_portGrow (nr := normRec) (fun r i => wbClearRec_portGrow (concreteFormOps X rk) r i)
        (fun r i => ((vacRec_portGrow (concreteFormOps X rk) r i).trans
          (visitRec_portGrow (concreteFormOps X rk) _ i)).trans (mergeCloseRoot_portGrow (concreteFormOps X rk) _ i _))
        (fun _ => rfl) h
  | .shadedLeaf, _, _, _, h => shadedLeafOp_portGrow (concreteFormOps X rk) (routeTest W) dispScalar h
  | .unshadedLeaf, _, _, _, h =>
      wlpOp_portGrow (nr := normRec) (fun _ => rfl)
        (fun s i => leafEmission_portBlock (concreteFormOps X rk) vacScalar routeDecoder s i) h

/-- **The five moves at the matrix of the datum keep bounded ports.** -/
theorem concrete_moveSpecKeeps_portInv (W : RouteWireSystem X) (rk : ℕ) :
    ∀ kind, MoveSpecKeeps D (recordKit X rk) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (fun r => ExprsPortInv r.exprs) kind (concreteOp X W rk kind) :=
  fun kind _ r d _ _ hr r' hop => (concreteOp_portGrow W rk kind r r' d hop).inv hr

/-- **Every record of the run has bounded ports**, at the construction of the matrix of the datum from its clauses. -/
theorem Section14ConcreteParts.records_portInv {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
    (x : Input D) : ∀ r ∈ (H.concrete.pieces.run x).records, ExprsPortInv r.exprs :=
  Section14Pieces.keeps_records H.concrete.pieces (fun r => ExprsPortInv r.exprs) (concreteEntrance_portInv X Cp)
    (fun kind => moveSpecKeeps_shapedOp _ _ _ _ _ _ _ kind _ (concrete_moveSpecKeeps_portInv W Cp.tagPeriod kind)) x

/-- **In every record of the run the node to which a map is applied, and the first map of every composite, have at
most one local tensor in their ports** (Lemma 14.43, (C1)), at the construction of the matrix of the datum from its
clauses. -/
theorem Section14ConcreteParts.records_portShape {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
    (x : Input D) : ∀ r ∈ (H.concrete.pieces.run x).records, ExprsPortShape r.exprs :=
  fun r hr => (H.records_portInv x r hr).shape

/-- **In the closed record of an outcome of the run the node to which a map is applied, and the first map of every
composite, have at most one local tensor in their ports** (Lemma 14.43, (C1): one local tensor `Λ`, or none). -/
theorem Section14ConcreteParts.outcome_portShape {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    ExprsPortShape r.exprs := by
  obtain ⟨-, -, h3, -⟩ := H.concrete.pieces.run_spec
  obtain ⟨-, -, -, -, hmem, -⟩ := h3 x r root h
  exact H.records_portShape x r hmem

end Concrete

end SymPlGH.Paper.Section14Record
