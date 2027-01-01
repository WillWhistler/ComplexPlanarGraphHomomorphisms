module

public import SymPlGH.Paper.Section14RecordAssembly
public import SymPlGH.Paper.Section14RecordKitFormOpsInst
public import SymPlGH.Paper.Section14RecordKitMachines
public import SymPlGH.Paper.Section14RecordKitCorrespondSeed
public import SymPlGH.Paper.Section14RecordKitPlane
public import SymPlGH.Paper.Section14RecordEntranceFormsBanks
public import SymPlGH.Paper.Section14RecordAssemblyConcreteBoxes
public import SymPlGH.Paper.Section14RecordAssemblyConcreteDetached
public import SymPlGH.Paper.Section14RecordAssemblyConcreteClose
public import SymPlGH.Paper.Section14RecordProgramSelect
public import SymPlGH.Paper.Section14RecordProgramOpsGuard
public import SymPlGH.Paper.Section14RecordProgramRunSize
public import SymPlGH.Paper.Section14RecordProgramRunSizeCover
public import SymPlGH.Paper.Section14RecordProgramEntranceSizeRoute
public import SymPlGH.Paper.WireSystemRoute
public import SymPlGH.Paper.Section14RecordRotSidesShaped
public import SymPlGH.Paper.Section14RecordRotSidesEntrance

/-!
# The pieces of Lemma 14.23 at the matrix of the datum

At an even datum with a framed cyclic presentation `Cp` of finite raw type and a conjugation with the roots of the
copy scales, the route has its entrance `X` and a wire system (`exists_routeWireSystem`). The construction of
Lemma 14.23 is made at the matrix of the datum:

* the kit of the record is `recordKit X Cp.tagPeriod` (Lemma 14.13), at the root order `Cp.tagPeriod` of the keys
  of the entrance; the kit of the open states is `kit (routeBlocks X)`, with its listed wire types, its listed
  readouts and its plane maps `plane (routeBlocks X)`;
* the catalogue of the expansion `D⁺` is `plusCatalogue X (routeBlocks X) (routeBanks X)`;
* the record of the entrance is the record of `D₀` with the base-vector forms of its contents (`entranceWithForms`,
  Lemma 14.21): named by the codes `routeCodes X Cp.tagPeriod`, weighted by `routeWt X Cp.tagPeriod`, written with
  the operations `routeFormOps X Cp.tagPeriod` and the bank wire types of the boxes `concreteBoxes X Cp.tagPeriod`,
  with one leaf for each bank wire of the contents (`entranceBanks`); it writes no detached tree.

`Section14Concrete X Cp` lists what the construction is made of at this datum: the entrance, the five moves, their
machines and the bounds of the run; the run makes the moves guarded by the shape of the dart code (`shapedOp`),
which on a record of the run are the moves. The last move closes the diagram (`movesClose_of_moves`: a record of
the run without darts is closed). The records of the run are of polynomial size and use the first few fixed scalars
(`Section14Concrete.size`, `Section14Concrete.scalars`). `Section14Concrete.pieces` gives the pieces of Lemma 14.23
(`Section14Pieces`), and `lemma14_17_of_concrete` and `lemma14_24Exponents_of_concrete` give Lemma 14.23 and the
first half of Lemma 14.38 from them at every even datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Record SymPlGH.Source

section Close

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The last move closes the diagram**: a move of the run leaves a record of the run, and a record of the run
without darts is closed. -/
theorem movesClose_of_moves {ops : MoveKind → Record → ℕ → Option Record}
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind)) : MovesClose D K Kt letters decs PM ops := by
  intro x r r' kind d hH hA hop h0
  have h := hm kind x r d hH hA
  rw [hop] at h
  exact Record.isClosed_of_holds D K Kt letters decs PM h.1 h0

/-- **The guarded move keeps the invariant of the expansion**: on a record of the run it is the move. -/
theorem moveSpecPlus_shapedOp {Pd : PlusData} {Cat : PlusCatalogue Pd} {kind : MoveKind}
    {op : Record → ℕ → Option Record} (h : MoveSpecPlus Cat K D Kt letters decs PM kind op) :
    MoveSpecPlus Cat K D Kt letters decs PM kind (shapedOp op) := by
  intro x r d hH hA hp hT r' hop
  rw [hH.shapedOp op d] at hop
  exact h x r d hH hA hp hT r' hop

/-- **The guarded move keeps the invariant of the expansion and the cover of the faces**: on a record of the run it is
the move. -/
theorem moveSpecPlusCover_shapedOp {Pd : PlusData} {Cat : PlusCatalogue Pd} {kind : MoveKind}
    {op : Record → ℕ → Option Record} (h : MoveSpecPlusCoverN Cat K D Kt letters decs PM kind op) :
    MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (shapedOp op) := by
  intro x r d hH hA hp hT hR r' hop
  rw [hH.shapedOp op d] at hop
  exact h x r d hH hA hp hT hR r' hop

/-- **The five moves keep the invariant of the expansion and the cover of the faces**, from each move separately. -/
theorem moveSpecPlusCover_kinds {Pd : PlusData} {Cat : PlusCatalogue Pd} {ops : MoveKind → Record → ℕ → Option Record}
    (h0 : MoveSpecPlusCoverN Cat K D Kt letters decs PM .contraction (ops .contraction))
    (h1 : MoveSpecPlusCoverN Cat K D Kt letters decs PM .shadedBigon (ops .shadedBigon))
    (h2 : MoveSpecPlusCoverN Cat K D Kt letters decs PM .unshadedBigon (ops .unshadedBigon))
    (h3 : MoveSpecPlusCoverN Cat K D Kt letters decs PM .shadedLeaf (ops .shadedLeaf))
    (h4 : MoveSpecPlusCoverN Cat K D Kt letters decs PM .unshadedLeaf (ops .unshadedLeaf)) :
    ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind)
  | .contraction => h0
  | .shadedBigon => h1
  | .unshadedBigon => h2
  | .shadedLeaf => h3
  | .unshadedLeaf => h4

theorem moveSpecSize_shapedOp {kind : MoveKind} {op : Record → ℕ → Option Record} {a : ℕ}
    (h : MoveSpecSize D K Kt letters decs PM kind op a) : MoveSpecSize D K Kt letters decs PM kind (shapedOp op) a := by
  intro x r r' d hH hA hop
  rw [hH.shapedOp op d] at hop
  exact h x r r' d hH hA hop

theorem moveSpecScalars_shapedOp {kind : MoveKind} {op : Record → ℕ → Option Record} {m : ℕ}
    (h : MoveSpecScalars D K Kt letters decs PM kind op m) :
    MoveSpecScalars D K Kt letters decs PM kind (shapedOp op) m := by
  intro x r r' d hH hA hop
  rw [hH.shapedOp op d] at hop
  exact h x r r' d hH hA hop

end Close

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

/-- The kit of the open states at the matrix of the datum. -/
abbrev concreteKt : OpenKit := kit (routeBlocks X)

/-- The plane maps of the kit at the matrix of the datum. -/
abbrev concretePM : SymPlGH.Decision.Even.PlaneMaps (concreteKt X).dim ℂ := plane (routeBlocks X)

/-- The catalogue of the expansion `D⁺` at the matrix of the datum. -/
abbrev concreteCat : PlusCatalogue (plusDataKit X (routeBlocks X) (routeBanks X)) :=
  plusCatalogue X (routeBlocks X) (routeBanks X)

/-- The weights of the vertices of an instance: the indices of their keys, at the root order `Cp.tagPeriod`. -/
abbrev concreteWt (x : Input D) : PublicExteriorSite (seedGraph x) → ℕ := routeWt X Cp.tagPeriod x

/-- **The record of the entrance at the matrix of the datum** (Lemma 14.21): the record of `D₀` with the base-vector
forms of its contents, with the bank wire types of its boxes (`concreteBoxes`), one leaf of the program for each
bank wire of the contents of its faces (`entranceBanks`). -/
def concreteEntrance (x : Input D) : Record :=
  entranceWithForms (routeCodes X Cp.tagPeriod) x (concreteWt X Cp x) (routeFormOps X Cp.tagPeriod)
    (concreteBoxes X Cp.tagPeriod)
    (entranceBanks (routeCodes X Cp.tagPeriod) x (concreteWt X Cp x) (routeFormOps X Cp.tagPeriod)
      (concreteBoxes X Cp.tagPeriod))

/-- **The detached trees of the entrance are small** (there are none). -/
theorem concreteEntrance_detachedSmall (x : Input D) : (concreteEntrance X Cp x).DetachedSmall (gsize D x) :=
  entranceWithForms_detachedSmall _ _ _ _ _ _ _

/-- **The maps of the rotations of the entrance read sides of rotations.** -/
theorem concreteEntrance_rotSides (x : Input D) : (concreteEntrance X Cp x).RotSides :=
  entranceWithForms_rotSides _ _ _ _ _ _ rfl

/-- **The entrance has width at least `|G|`.** -/
theorem concreteEntrance_width (x : Input D) : gsize D x ≤ (concreteEntrance X Cp x).width :=
  entranceWithForms_gsize_le_width _ _ _ _ _ _

/-- **The fixed scalars of the entrance lie below one bound**, whatever the instance. -/
theorem concreteEntrance_scalars : ∃ m, ∀ x, ∀ e ∈ (concreteEntrance X Cp x).exprs, ∀ c a,
    e = .scalar c a → c < m :=
  ⟨entranceScalarBound X Cp.tagPeriod, fun x => routeEntrance_scalars X Cp.tagPeriod x _ _ _⟩

/-- **The construction of Lemma 14.23 at the matrix of the datum**: the entrance of Lemma 14.21; the five moves, each
followed by the replacement of the detached trees (Lemmas 14.8 to 14.11 and 14.16), keeping the invariants of the
run and of the expansion, the cover of the faces and the detached trees small (the last one then closes the diagram,
`movesClose_of_moves`), the sides of the maps of the rotations and the shape of the expressions for their targets
(at the entrance and through the moves); the machines of the entrance and the moves (the selection is `selP`); the growth of the
records by each move and the fixed scalars each move writes. -/
structure Section14Concrete where
  entrance_spec : EntranceSpec D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
    (concretePM X) (concreteCat X) (concreteEntrance X Cp)
  entranceCover : EntranceCoverSpecN D (recordKit X Cp.tagPeriod) (concreteCat X) (concreteEntrance X Cp)
  op : MoveKind → Record → ℕ → Option Record
  moves : ∀ kind, MoveSpec D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
    (concretePM X) kind (op kind)
  movesPlus : ∀ kind, MoveSpecPlusCoverN (concreteCat X) (recordKit X Cp.tagPeriod) D (concreteKt X)
    (routeBlocks X).letters (routeBlocks X).decs (concretePM X) kind (op kind)
  movesDetached : ∀ kind, MoveSpecDetached D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
    (routeBlocks X).decs (concretePM X) kind (op kind)
  movesRotSides : ∀ kind, MoveSpecRotSides D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
    (routeBlocks X).decs (concretePM X) kind (op kind)
  entranceTgtShape : ∀ x, ExprsTgtShape (concreteEntrance X Cp x).exprs
  movesTgtShape : ∀ kind, MoveSpecTgtShape D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
    (routeBlocks X).decs (concretePM X) kind (op kind)
  entProgram : Program (Input D) Record (InputBits D) recordData
  entProgram_run : ∀ x, entProgram.run x = concreteEntrance X Cp x
  opP : MoveKind → Program (Record × ℕ) (Option Record) (prodBitEncoding recordData natBitEncoding)
    (optionBitEncoding recordData)
  opP_run : ∀ k r e, (opP k).run (r, e) = shapedOp (op k) r e
  movesSize : ∀ kind, ∃ a, MoveSpecSize D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
    (routeBlocks X).decs (concretePM X) kind (op kind) a
  movesScalars : ∀ kind, ∃ m, MoveSpecScalars D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters
    (routeBlocks X).decs (concretePM X) kind (op kind) m

variable {X Cp}

/-- The moves of the run, guarded by the shape of the dart code. -/
abbrev Section14Concrete.ops (S : Section14Concrete X Cp) : MoveKind → Record → ℕ → Option Record :=
  fun k => shapedOp (S.op k)

theorem Section14Concrete.moves' (S : Section14Concrete X Cp) (kind : MoveKind) :
    MoveSpec D (recordKit X Cp.tagPeriod) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) kind (S.ops kind) :=
  moveSpec_shapedOp _ _ _ _ _ _ kind _ (S.moves kind)

theorem Section14Concrete.movesPlus' (S : Section14Concrete X Cp) (kind : MoveKind) :
    MoveSpecPlusCoverN (concreteCat X) (recordKit X Cp.tagPeriod) D (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) kind (S.ops kind) :=
  moveSpecPlusCover_shapedOp (S.movesPlus kind)

/-- **The records of the run are of polynomial size** (proof of Lemma 14.23). -/
theorem Section14Concrete.size (S : Section14Concrete X Cp) :
    ∃ c e, ∀ x, ∀ r ∈ (recordRun D (concreteEntrance X Cp) selectMove S.ops x).records,
      recordData.size r ≤ c * ((InputBits D).size x + 1) ^ e :=
  recordRun_size_cover S.entrance_spec S.entranceCover S.entranceTgtShape S.moves' S.movesPlus'
    (fun k => moveSpecTgtShape_shapedOp _ _ _ _ _ _ k _ (S.movesTgtShape k)) (movesClose_of_moves S.moves')
    (fun k => moveSpecRotSides_shapedOp _ _ _ _ _ _ k _ (S.movesRotSides k))
    (fun kind => (S.movesSize kind).imp fun _ h => moveSpecSize_shapedOp h) S.entProgram S.entProgram_run (concreteEntrance_width X Cp)

/-- **The fixed scalars of the records of the run are among the first few.** -/
theorem Section14Concrete.scalars (S : Section14Concrete X Cp) :
    ∃ M, ∀ x, ∀ r ∈ (recordRun D (concreteEntrance X Cp) selectMove S.ops x).records, ∀ e ∈ r.exprs, ∀ c a,
      e = .scalar c a → c < M :=
  recordRun_scalars_cover S.entrance_spec S.entranceCover S.entranceTgtShape S.moves' S.movesPlus'
    (fun k => moveSpecTgtShape_shapedOp _ _ _ _ _ _ k _ (S.movesTgtShape k)) (movesClose_of_moves S.moves')
    (fun k => moveSpecRotSides_shapedOp _ _ _ _ _ _ k _ (S.movesRotSides k))
    (fun kind => (S.movesScalars kind).imp fun _ h => moveSpecScalars_shapedOp h)
    (concreteEntrance_scalars X Cp)

/-- **The pieces of Lemma 14.23 at the matrix of the datum.** -/
def Section14Concrete.pieces (S : Section14Concrete X Cp) : Section14Pieces D where
  K := recordKit X Cp.tagPeriod
  Kt := concreteKt X
  letters := (routeBlocks X).letters
  decs := (routeBlocks X).decs
  PM := concretePM X
  plusData := plusDataKit X (routeBlocks X) (routeBanks X)
  cat := concreteCat X
  entrance := concreteEntrance X Cp
  entrance_spec := S.entrance_spec
  entranceCover := S.entranceCover
  ops := S.ops
  moves := S.moves'
  movesPlus := S.movesPlus'
  close := movesClose_of_moves S.moves'
  entranceDetached := concreteEntrance_detachedSmall X Cp
  movesDetached k := moveSpecDetached_shapedOp _ _ _ _ _ _ k _ (S.movesDetached k)
  entranceRotSides := concreteEntrance_rotSides X Cp
  movesRotSides k := moveSpecRotSides_shapedOp _ _ _ _ _ _ k _ (S.movesRotSides k)
  entranceTgtShape := S.entranceTgtShape
  movesTgtShape k := moveSpecTgtShape_shapedOp _ _ _ _ _ _ k _ (S.movesTgtShape k)
  entProgram := S.entProgram
  entProgram_run := S.entProgram_run
  selP := selP
  selP_run := selP_run
  opP := S.opP
  opP_run := S.opP_run
  sizeCoefficient := S.size.choose
  sizeDegree := S.size.choose_spec.choose
  size := S.size.choose_spec.choose_spec
  scalars := S.scalars.choose
  scalarsBound := S.scalars.choose_spec

end Route

/-- **The construction at the matrix of every even datum**: at every even datum with a framed cyclic presentation of
finite raw type and a conjugation with the roots of the copy scales, for every entrance of the route with a wire
system, the construction of Lemma 14.23 at the matrix of the datum. -/
def ConcreteEvery : Prop :=
  ∀ {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {period : ℕ}
    (Cy : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
    Cy.HasFiniteRawType → D.ConjugationRoots → ∀ E : EvenRouteEntrance D Cy,
      letI := E.nonempty
      RouteWireSystem E.X → Nonempty (Section14Concrete E.X Cy)

/-- The pieces of Lemma 14.23 at every even datum, from the construction at the matrix of the datum. -/
theorem pieces_of_concrete (h : ConcreteEvery) :
    ∀ {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period),
      FramedCyclicPresentation.IsEvenDatum D period → C.HasFiniteRawType → D.ConjugationRoots →
        Nonempty (Section14Pieces D) := by
  intro n P R D period C hev hraw hroots
  obtain ⟨E, ⟨W⟩⟩ := exists_routeWireSystem C hev hraw hroots
  let _ := E.nonempty
  obtain ⟨S⟩ := h C hev hraw hroots E W
  exact ⟨S.pieces⟩

/-- **Lemma 14.23 from the construction at the matrix of the datum.** -/
theorem lemma14_17_of_concrete (h : ConcreteEvery) : Lemma14_17 :=
  lemma14_17_of_pieces (pieces_of_concrete h)

/-- **Lemma 14.38, first half, from the construction at the matrix of the datum.** -/
theorem lemma14_24Exponents_of_concrete (h : ConcreteEvery) : Lemma14_24Exponents :=
  lemma14_24Exponents_of_pieces (pieces_of_concrete h)

end SymPlGH.Paper.Section14Record
