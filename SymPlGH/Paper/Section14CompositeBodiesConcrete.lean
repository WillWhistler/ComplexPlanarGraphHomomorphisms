module

public import SymPlGH.Paper.Section14CompositeBodiesEntranceRun
public import SymPlGH.Paper.Section14CompositeBodiesMoveShaded
public import SymPlGH.Paper.Section14CompositeBodiesMoveLeaf
public import SymPlGH.Paper.Section14CompositeBodiesWidths
public import SymPlGH.Paper.Section14CompositeSourcesConcrete
public import SymPlGH.Paper.Section14CompositeBodiesWLPConcrete
public import SymPlGH.Paper.Section14CompositeBodiesWBMove
public import SymPlGH.Paper.Section14RecordAssemblyFinalConcrete

/-!
# The constructions (C1) of the nodes along the run at the matrix of the datum (Section 14.10, Lemma 14.43)

A guarded move checks the constructions when the move does (`moveSpecBodies_shapedOp`). At the matrix of the datum the entrance has its nodes checked and the maps
of its forms the shape (`concreteEntrance_bodies`), the strings of the wire types are bounded by `routeWlBound X`
(`Section14CompositeBodiesWidths`), and the five moves check the constructions (`concrete_moveSpecBodies`); so the
constructions (C1) of the discs of the nodes of every
record of the run are bounded, by bounds that depend on the datum only (`Section14ConcreteParts.bodiesBounded`,
Lemma 14.43, 'A port is bounded').
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {leg : ℕ → ℕ → ℕ → Letter → CExpr Pd.R.signature}
  {K : RecordKit} {Dc Bc Lc c : ℕ}

section Move

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **A guarded move checks the constructions** when the move does. -/
theorem moveSpecBodies_shapedOp {kind : MoveKind} {op : Record → ℕ → Option Record}
    (h : MoveSpecBodies D K Kt letters decs PM Cat leg Dc Bc Lc c kind op) :
    MoveSpecBodies D K Kt letters decs PM Cat leg Dc Bc Lc c kind (shapedOp op) := by
  intro x r r' d hH hA hN hop
  rw [hH.shapedOp op d] at hop
  exact h x r r' d hH hA hN hop

end Move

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

/-- The bound on the letters of legs at the matrix of the datum. -/
abbrev concreteLegBound (X : RouteEntrance D DL DR C) : ℕ :=
  legBound (plusDataKit X (routeBlocks X) (routeBanks X)) (routeWlBound X) (routeWlBound X)

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature)

/-- **The entrance has its nodes checked**, read in every record that extends it, and the maps of its forms have the
shape, at the matrix of the datum. -/
theorem concreteEntrance_bodies (x : Input D) :
    Record.Through (Record.BodyOK (concreteCat X) leg (recordKit X Cp.tagPeriod) (concreteLegBound X + 2)
      (concreteLegBound X + 2) (concreteLegBound X)) (concreteEntrance X Cp x) ∧
      Record.FormShape (concreteCat X) (routeWlBound X) (concreteEntrance X Cp x) :=
  entranceWithForms_bodies _ x _ _ _ _ (by omega) (by unfold concreteLegBound legBound; omega) (by unfold concreteLegBound legBound; omega)
    (by unfold concreteLegBound legBound; omega) (by unfold concreteLegBound legBound; omega) (by unfold concreteLegBound legBound; omega) (by unfold concreteLegBound legBound; omega)

/-- **The first node of the entrance** is the completed map of a box, at the matrix of the datum. -/
theorem concreteEntrance_node0 (x : Input D) : Record.Node0 (concreteEntrance X Cp x) :=
  entranceWithForms_node0 _ x _ _ _ _ (recordKit_rotSrc X Cp.tagPeriod)

variable (W : RouteWireSystem X)

/-- **The five moves at the matrix of the datum check the constructions (C1).** -/
theorem concrete_moveSpecBodies :
    ∀ kind, MoveSpecBodies D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteCat X) leg (concreteLegBound X + 2) (concreteLegBound X + 2) (concreteLegBound X)
      (routeWlBound X) kind (concreteOp X W Cp.tagPeriod kind)
  | .contraction => m2_moveSpecBodies D _ _ (concreteFormOps X Cp.tagPeriod)
  | .shadedBigon => sbF_moveSpecBodies (concreteFormOps X Cp.tagPeriod) D _ _ (by unfold concreteLegBound legBound; omega)
      (by unfold concreteLegBound legBound; omega) (by unfold concreteLegBound legBound; omega)
  | .unshadedBigon => ubOp_moveSpecBodies_stages D (recordKit_detachedLocal X Cp.tagPeriod)
      (recordKit_bank_letters X Cp.tagPeriod) (concreteFormOps X Cp.tagPeriod) (kitLaws W (routeBlocks X))
      (concreteFormOps_rotInv X Cp.tagPeriod) ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩
      (recordKit_mapClosure X Cp.tagPeriod) (by unfold concreteLegBound legBound; omega) (by unfold concreteLegBound legBound; omega)
      (by unfold concreteLegBound legBound; omega) (concreteCat_wire_length_le X Cp.tagPeriod)
  | .shadedLeaf => shadedLeaf_moveSpecBodies (concreteFormOps X Cp.tagPeriod) D (by unfold concreteLegBound legBound; omega)
      (by unfold concreteLegBound legBound; omega) (by unfold concreteLegBound legBound; omega) (routeTest W) dispScalar
  | .unshadedLeaf => concrete_wlp_moveSpecBodies X Cp.tagPeriod leg W (by unfold concreteLegBound legBound; omega)
      (by unfold concreteLegBound legBound; omega) (by unfold concreteLegBound legBound; omega) (concreteCat_wire_length_le X Cp.tagPeriod)

/-- **The constructions (C1) of the discs of the nodes of every record of the run are bounded** (Lemma 14.43, 'A port
is bounded') at the construction of the matrix of the datum from its clauses, by the bounds `d = ℓ + 2`, `ℓ` and
`k = ℓ + 2` at `ℓ := concreteLegBound X`, which depend on the datum only and not on the legs, `ℓ` at least three more
than the letters of the string of every listed readout: every construction (C1) of the disc of a node of every record
of the run has at most `d` discs, `ℓ` letters of legs and `k` strings of legs. -/
theorem Section14ConcreteParts.bodiesBounded_legBound (H : Section14ConcreteParts X Cp W) :
    2 ≤ concreteLegBound X + 2 ∧
      (∀ s j, ((concreteCat X).wl ((concreteCat X).readoutWire s j)).length + 3 ≤ concreteLegBound X) ∧
      ∀ x, ∀ r ∈ (recordRun D (concreteEntrance X Cp) selectMove H.concrete.ops x).records,
        Record.BodiesBounded (concreteCat X) leg (recordKit X Cp.tagPeriod) r (concreteLegBound X + 2)
          (concreteLegBound X) (concreteLegBound X + 2) := by
  set S := H.concrete
  exact recordRun_bodiesBounded_legBound (c := routeWlBound X) (concreteCat_readout_length_le X) S.entrance_spec
    S.entranceCover S.entranceTgtShape S.moves' S.movesPlus'
    (fun k => moveSpecTgtShape_shapedOp _ _ _ _ _ _ k _ (S.movesTgtShape k)) (movesClose_of_moves S.moves')
    (fun k => moveSpecRotSides_shapedOp _ _ _ _ _ _ k _ (S.movesRotSides k))
    (fun k => moveSpecBodies_shapedOp D (concrete_moveSpecBodies leg W k))
    (fun x => (concreteEntrance_bodies leg x).1) (fun x => (concreteEntrance_bodies leg x).2)
    (fun x => concreteEntrance_node0 x)

/-- **The constructions (C1) of the discs of the nodes of every record of the run are bounded** (Lemma 14.43, 'A port
is bounded') at the construction of the matrix of the datum from its clauses: there are bounds `d ≥ 2`, `ℓ` and `k`,
which depend on the datum only, `ℓ` at least three more than the letters of the string of every listed readout, such
that every construction (C1) of the disc of a node of every record of the run has at most `d` discs, `ℓ` letters of
legs and `k` strings of legs. -/
theorem Section14ConcreteParts.bodiesBounded (H : Section14ConcreteParts X Cp W) :
    ∃ d ℓ k, 2 ≤ d ∧ (∀ s j, ((concreteCat X).wl ((concreteCat X).readoutWire s j)).length + 3 ≤ ℓ) ∧
      ∀ x, ∀ r ∈ (recordRun D (concreteEntrance X Cp) selectMove H.concrete.ops x).records,
        Record.BodiesBounded (concreteCat X) leg (recordKit X Cp.tagPeriod) r d ℓ k :=
  ⟨_, _, _, Section14ConcreteParts.bodiesBounded_legBound leg W H⟩

end Route

end SymPlGH.Paper.Section14Composite
