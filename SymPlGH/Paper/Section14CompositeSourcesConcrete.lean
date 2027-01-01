module

public import SymPlGH.Paper.Section14CompositeSourcesEntranceRun
public import SymPlGH.Paper.Section14CompositeSourcesMoveWB
public import SymPlGH.Paper.Section14CompositeSourcesMoveM2
public import SymPlGH.Paper.Section14RecordAssemblyConcrete

/-!
# The sources of the nodes with discs along the run at the matrix of the datum (Section 14.10, Lemma 14.43)

At the matrix of the datum the inverse transport of a string `Q` past a wire `w` goes from `w Q`, and the map `φ_ψ`
of a detached tree from the wire of its base vector (`recordKit_rotSrc`, `recordKit_detachedSrc`). A guarded move
checks the sources when the move does (`moveSpecSrc_shapedOp`). The entrance has its nodes checked
(`concreteEntrance_through`). So, when every move of the construction checks the sources, the sources of the nodes with
discs of every record of the run are bounded ports: at most four colour wires and four displacement wires
(`Section14Concrete.sourcesBounded`, Lemma 14.43, 'A port is bounded').
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Paper.Section14RecordKit
open SymPlGH.Decision.Even.Open (OpenKit)

theorem moveSpecSrc_shapedOp {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
    {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {kind : MoveKind} {op : Record → ℕ → Option Record}
    (h : MoveSpecSrc D K Kt letters decs PM kind op) : MoveSpecSrc D K Kt letters decs PM kind (shapedOp op) := by
  intro x r r' d hH hA hs h0 hop hs'
  rw [hH.shapedOp op d] at hop
  exact h x r r' d hH hA hs h0 hop hs'

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The inverse transport of a string past a wire goes from the wire and the string**, at the matrix of the datum. -/
theorem recordKit_rotSrc (r : ℕ) (Q : Word) (w : ℕ) :
    ((recordKit X r).transport Q w true).src = (recordKit X r).wire w :: Q := by
  rw [recordKit_transport_src]; rfl

/-- **The map `φ_ψ` of a detached tree goes from the wire of its base vector**, at the matrix of the datum. -/
theorem recordKit_detachedSrc (r : ℕ) (t : RTree) (ws : WordProgram) (w : ℕ) :
    ((recordKit X r).detached t ws w).src = [(recordKit X r).wire w] :=
  detachedMapR_src t ws w

variable {X} {period' : ℕ} (Cp : FramedCyclicPresentation D period')

/-- **The entrance has its nodes checked**, read in every record that extends it. -/
theorem concreteEntrance_through (S : Section14Concrete X Cp) (x : Input D) :
    Record.Through (Record.SrcOK (recordKit X Cp.tagPeriod)) (concreteEntrance X Cp x) := by
  have hI := (S.entrance_spec x).1.1
  exact entranceWithForms_through _ x _ _ _ _ (recordKit_rotSrc X _) (recordKit_detachedSrc X _)
    (recordKit_detachedLocal X _) hI.typed hI.backward hI.exprsBelow (concreteEntrance_rotSides X Cp x)

/-- **The first node of the entrance has its source**, read in every record that extends it. -/
theorem concreteEntrance_base0 (S : Section14Concrete X Cp) (x : Input D) :
    Record.Base0 (recordKit X Cp.tagPeriod) (concreteEntrance X Cp x) := by
  have hI := (S.entrance_spec x).1.1
  exact entranceWithForms_base0 _ x _ _ _ _ (recordKit_detachedLocal X _) hI.typed hI.backward hI.exprsBelow
    (recordKit_rotSrc X _)

/-- **The sources of the nodes with discs of every record of the run are bounded ports** (Lemma 14.43, 'A port is
bounded'), at the matrix of the datum, when every move of the construction checks the sources. -/
theorem Section14Concrete.sourcesBounded (S : Section14Concrete X Cp)
    (hs : ∀ kind, MoveSpecSrc D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) kind (S.op kind))
    (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature) (x : Input D) :
    ∀ r ∈ (recordRun D (concreteEntrance X Cp) selectMove S.ops x).records,
      Record.SourcesBounded (concreteCat X) leg (recordKit X Cp.tagPeriod) r :=
  recordRun_sourcesBounded S.entrance_spec S.entranceCover S.entranceTgtShape S.moves' S.movesPlus'
    (fun k => moveSpecTgtShape_shapedOp _ _ _ _ _ _ k _ (S.movesTgtShape k)) (movesClose_of_moves S.moves')
    (fun k => moveSpecRotSides_shapedOp _ _ _ _ _ _ k _ (S.movesRotSides k))
    (fun k => moveSpecSrc_shapedOp (hs k)) (recordKit_rotSrc X _) (recordKit_detachedSrc X _)
    (concreteEntrance_rotSides X Cp) (concreteEntrance_base0 Cp S) (concreteEntrance_through Cp S) leg x

end Route

end SymPlGH.Paper.Section14Composite
