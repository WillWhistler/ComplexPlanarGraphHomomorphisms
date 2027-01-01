module

public import SymPlGH.Paper.Section14CompositeDiscsConcreteRun
public import SymPlGH.Paper.Section14CompositeDiscsEntrance
public import SymPlGH.Paper.Section14CompositeDiscsMoveM2
public import SymPlGH.Paper.Section14CompositeDiscsMoveShaded
public import SymPlGH.Paper.Section14CompositeDiscsMoveLeaf
public import SymPlGH.Paper.Section14CompositeDiscsRotConcrete
public import SymPlGH.Paper.Section14CompositeDiscsWBConcrete
public import SymPlGH.Paper.Section14CompositeDiscsWLPConcrete
public import SymPlGH.Paper.Section14CompositeDetachedShapesRun
public import SymPlGH.Paper.Section14RecordShadedLeafRouteTestBoxes

/-!
# The discs along the run at the matrix of the datum (Section 14.10, Lemma 14.43, the existence of the discs)

At the matrix of the datum the five moves check the discs of their critical nodes (`concrete_moveSpecDisc`): the
contraction and the shaded bigon by their rotations and juxtapositions, the unshaded bigon and the unshaded doubled
leaf by their stages, and the shaded leaf by its boxes and regroupings; the sides of every rotation are read
(`concreteCat_rotReadSpec`). The entrance has its nodes checked and its stored forms banked with maps that are not
loose (`concreteEntrance_discs`). So in every record of the run every node that is not loose has its disc, the
content of every face in particular (`Section14ConcreteParts.discs`): this is the hypothesis `hΔ` of
`closedValue_eq_cplus_mul_disc`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

/-! ## Generic transfers -/

theorem moveSpecDisc_shapedOp {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
    {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Pd : PlusData} {Cat : PlusCatalogue Pd} {dimE : ℕ → ℕ}
    {wk : ℕ → Word} {m : ℕ} {leg : ℕ → ℕ → ℕ → Letter → CExpr Pd.R.signature} {bank : Bool → ℕ → Prop}
    {kind : MoveKind} {op : Record → ℕ → Option Record}
    (h : MoveSpecDisc D K Kt letters decs PM Cat dimE wk m leg bank kind op) :
    MoveSpecDisc D K Kt letters decs PM Cat dimE wk m leg bank kind (shapedOp op) := by
  intro x r r' d hH hA hF hop hH'
  rw [hH.shapedOp op d] at hop
  exact h x r r' d hH hA hF hop hH'

/-- The sides of the rotations are read for a structure of operations cast along an equality of the bank wires. -/
theorem rotReadSpec_of_cast {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {wk : ℕ → Word}
    {m : ℕ} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {Kt : OpenKit} {letters : List ℕ}
    {Gen : NVal → Prop} {b₁ b₂ : Bool → ℕ → Prop} (h : b₁ = b₂) (ops : KitFormOps K Kt letters b₁ Gen)
    (hR : RotReadSpec Cat dimE wk m leg (h ▸ ops)) : RotReadSpec Cat dimE wk m leg ops := by
  subst h; exact hR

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
  (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature)
  (dimE : ℕ → ℕ) (wk : ℕ → Word) (m : ℕ)

/-- **The shaded doubled leaf at the matrix of the datum checks the discs of its critical nodes.** -/
theorem concrete_sl_moveSpecDisc (W : RouteWireSystem X) :
    MoveSpecDisc D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteCat X) dimE wk m leg
      (fun s b => (recordKit X Cp.tagPeriod).bank s ((recordKit X Cp.tagPeriod).wire b)) .shadedLeaf
      (shadedLeafOp (concreteFormOps X Cp.tagPeriod) (routeTest W) dispScalar) :=
  shadedLeaf_moveSpecDisc D (concreteFormOps X Cp.tagPeriod) (concreteCat_rotReadSpec X Cp.tagPeriod dimE wk m leg)
    (recordKit_detachedLocal X Cp.tagPeriod) (kitLaws W (routeBlocks X)) (routeTest W) dispScalar
    (concrete_slBoxForm W Cp.tagPeriod (routeBlocks X).letters)

/-- **The five moves at the matrix of the datum check the discs of their critical nodes.** -/
theorem concrete_moveSpecDisc (W : RouteWireSystem X) :
    ∀ kind, MoveSpecDisc D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteCat X) dimE wk m leg
      (fun s b => (recordKit X Cp.tagPeriod).bank s ((recordKit X Cp.tagPeriod).wire b)) kind
      (concreteOp X W Cp.tagPeriod kind)
  | .contraction => m2_moveSpecDisc D (concreteFormOps X Cp.tagPeriod)
      (concreteCat_rotReadSpec X Cp.tagPeriod dimE wk m leg)
  | .shadedBigon => sbF_moveSpecDisc (concreteFormOps X Cp.tagPeriod)
      (concreteCat_rotReadSpec X Cp.tagPeriod dimE wk m leg) D
  | .unshadedBigon => concrete_ub_moveSpecDisc X Cp.tagPeriod leg dimE wk m W
  | .shadedLeaf => concrete_sl_moveSpecDisc leg dimE wk m W
  | .unshadedLeaf => concrete_wlp_moveSpecDisc X Cp.tagPeriod leg dimE wk m W

/-- **The entrance has its nodes checked, and its stored forms are banked with maps that are not loose**, at the
matrix of the datum. -/
theorem concreteEntrance_discs (S : Section14Concrete X Cp) (x : Input D) :
    Record.Through (Record.DiscOK (concreteCat X) dimE (recordKit X Cp.tagPeriod) wk m leg) (concreteEntrance X Cp x) ∧
      Record.FormsFirm (concreteCat X) dimE (recordKit X Cp.tagPeriod) wk m leg
        (fun s b => (recordKit X Cp.tagPeriod).bank s ((recordKit X Cp.tagPeriod).wire b)) (concreteEntrance X Cp x) := by
  have hH := (S.entrance_spec x).1
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, -, -, -, hon, -, -⟩ := hH
  have hR : RotReadSpec (concreteCat X) dimE wk m leg (routeFormOps X Cp.tagPeriod) :=
    rotReadSpec_of_cast (recordKit_bank_eq X Cp.tagPeriod).symm (routeFormOps X Cp.tagPeriod)
      (concreteCat_rotReadSpec X Cp.tagPeriod dimE wk m leg)
  obtain ⟨h1, h2⟩ := entranceWithForms_discs (routeCodes X Cp.tagPeriod) x (concreteWt X Cp x)
    (routeFormOps X Cp.tagPeriod) (concreteBoxes X Cp.tagPeriod)
    (entranceBanks (routeCodes X Cp.tagPeriod) x (concreteWt X Cp x) (routeFormOps X Cp.tagPeriod)
      (concreteBoxes X Cp.tagPeriod)) hR (concreteBoxes_forms X x Cp) hon
  exact ⟨h1, (recordKit_bank_eq X Cp.tagPeriod) ▸ h2⟩

/-- **The discs exist along the run at the matrix of the datum** (Lemma 14.43): in every record of the run, for every
reading of the legs of its program, the record has the properties of a final record, every node that is not loose
has its disc, and the content of every face has its disc. -/
theorem Section14ConcreteParts.discs {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
    (hφ : Section14RecordKit.DetachedReads X) (m : ℕ) (x : Input D) :
    ∀ r ∈ (recordRun D (concreteEntrance X Cp) selectMove H.concrete.ops x).records,
      ∀ leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature,
        LegsRead (concreteCat X) r.program leg →
        Record.DiscHyps (concreteCat X) (routeTable X (routeTyping X)).alphabet.dim (recordKit X Cp.tagPeriod)
          (routeBlocks X).wl m leg r ∧
        (∀ j, j < r.exprs.length → ¬ Record.Loose r j →
          (Record.discAt (concreteCat X) leg (recordKit X Cp.tagPeriod) r j).isSome) ∧
        ∀ f ∈ r.faces, ∃ Δ, Record.discAt (concreteCat X) leg (recordKit X Cp.tagPeriod) r f.2.2 = some Δ := by
  intro r hr leg hleg
  set S := H.concrete
  have hDH := Record.discHyps_run H hφ m (fun x' => Record.detachedShapes_run H x') x r hr leg hleg
  refine ⟨hDH, ?_⟩
  exact recordRun_discAt S.entrance_spec S.entranceCover S.entranceTgtShape S.moves' S.movesPlus'
    (fun kk => moveSpecTgtShape_shapedOp _ _ _ _ _ _ kk _ (S.movesTgtShape kk)) (movesClose_of_moves S.moves')
    (fun kk => moveSpecRotSides_shapedOp _ _ _ _ _ _ kk _ (S.movesRotSides kk))
    (fun kk => moveSpecDisc_shapedOp (concrete_moveSpecDisc leg _ _ m W kk))
    (fun x' => (concreteEntrance_discs leg _ _ m S x').2) (fun x' => (concreteEntrance_discs leg _ _ m S x').1)
    x r hr hDH

end Route

end SymPlGH.Paper.Section14Composite
