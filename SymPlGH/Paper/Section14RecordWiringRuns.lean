module

public import SymPlGH.Paper.Section14RecordAssemblyPartsEvery
public import SymPlGH.Paper.Section14RecordTableLedgerRun
public import SymPlGH.Paper.Section14RecordPlusRunsSeries
public import SymPlGH.Paper.Section14RecordPlusRunsLinks
public import SymPlGH.Paper.Section14RecordPlusRunsChainRibbons
public import SymPlGH.Paper.Section14RecordPlusRunsChainFlatD
public import SymPlGH.Paper.Section14RecordPlusDatumFacts
public import SymPlGH.Paper.Section14RecordPlusPositionsBound
public import SymPlGH.Paper.Section14RecordKitValues

/-!
# Lemmas 14.39 and 14.40 along the run of Lemma 14.23 (Section 14.10.1)

The run of Lemma 14.23 (`Section14Pieces.run`) starts at the record of the entrance and makes the moves; every record
of the run keeps the runs of its diagram (`PlusRunInvW`) and the invariant of the expansion (`PlusInv`), and the record
at the end is closed, its diagram the expansion `D⁺` of the closed diagram.

* Lemma 14.39 (the wiring record), `Section14Pieces.wiringRecord`: after the entrance and after every move, (a) a leaf
  of the program is used for one wire only (`PlusRunInvW.leafWires`); (b) the program and the expressions are written
  backwards, each node used once (`RunInv`); (c) the legs of a content stand at the items of its reading
  (`Record.ContentItems`); the counts of Lemma 14.23 are those of the
  description (`Bounded`); and (d), an operation that acts on the runs in series (a subdivision, a removal, a
  regrouping or an addition, `Record.RunSeries`) or a row of the operations of the moves (`Record.RunLink`) joins no
  two runs, keeping the runs of the diagram.
* Lemma 14.40 (runs are arcs, and a node is one ribbon), `Section14Pieces.runsRibbons` on every record of the run (the
  induction of the proof) and at the closed record: (RB1) every run is an arc with two ends at legs
  (`Record.RunsArcs`); (RB2) the ribbon of every node of the program is one path of adjacent occurrences, through
  every occurrence once, made of its own occurrences and of the ribbons of its children seen through their slots
  (`Record.ChainSpec`); (RB3) any two occurrences of a node are joined by a chain of steps (`Record.RibbonsChain`), so
  the letters of each occurrence lie on one run (`Record.Ribbons`).
* At the matrix of every even datum, along the run of `lemma14_17` (`partsEvery`): `lemma14_39_concrete`,
  `lemma14_40_concrete`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

namespace Section14Pieces

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} (S : Section14Pieces D)

/-- **Every record of the run keeps the invariant of the expansion**: the runs of its diagram, the cover of its nodes
by the catalogue and the runs of its stored forms. -/
theorem plusInv_records (x : Input D) : ∀ r ∈ (S.run x).records, PlusInv S.cat S.K r := by
  have h := recordRun_lemma14_17_coverN (D := D) (K := S.K) (Kt := S.Kt) (letters := S.letters) (decs := S.decs)
    (PM := S.PM) (Cat := S.cat) S.entrance_spec S.entranceCover S.moves S.movesPlus S.movesTgtShape
    S.entranceTgtShape S.close S.movesRotSides
  intro r hr
  exact ((h.1 x).2.2 r hr).2.2.1

/-- **Every record of the run keeps the runs of its diagram.** -/
theorem plusRunInvW_records (x : Input D) : ∀ r ∈ (S.run x).records, PlusRunInvW S.cat S.K r :=
  fun r hr => (S.plusInv_records x r hr).runs

/-- **Every record of the run keeps the syntactic invariants of the run** (`RunInv`). -/
theorem runInv_records (x : Input D) : ∀ r ∈ (S.run x).records, RunInv S.K r := by
  intro r hr
  simp only [Section14Pieces.run, recordRun] at hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact (S.runState_entrance x).1.1.1
  · have hE : 4 * (edges D x / 2) = 2 * edges D x := by
      obtain ⟨h, hh⟩ := even_edges x; omega
    obtain ⟨j, -, hs⟩ := (runMoves_spec_coverN (selectMove_spec D S.K S.Kt S.letters S.decs S.PM) S.moves
      S.movesPlus S.movesTgtShape S.close S.movesRotSides x hE (edges D x / 2) 0 (S.entrance x) (by omega)
      (S.runState_entrance x)).1 r hr
    exact hs.1.1.1

/-- **Lemma 14.39 (Step 1: the wiring record), along the run of Lemma 14.23.** After the entrance and after every
move (every record of the run):
* (a) a leaf of the program that is not shared is used for one wire only: two letters of such leaves of the
  program whose occurrences lie on one run are the same letter of the same leaf;
* (b) the program refers backwards, every node of the program has a nonempty string, and every node of the
  expressions is used at most once as an argument and at most once as a map (a sub-expression occurs once);
* (c) the legs of the content of every face stand at the items of its reading, item by item, and its letters are the
  strings of these items;
* the counts of Lemma 14.23 are those of this description: fewer than `8|G|` tree nodes, at most `42|G|²` program
  nodes and at most `160|G|²` expression nodes;
and (d): an operation that acts on the runs in one of the four ways (a subdivision, a removal, a regrouping, an
addition: `Record.RunSeries`), and a row of the operations of the moves (`Record.RunLink`), joins no two runs, nor the
two ends of one run, and copies no wire: the runs of the diagram are kept. -/
theorem wiringRecord :
    (∀ x, ∀ r ∈ (S.run x).records,
      (∀ q < r.program.length, ∀ q' < r.program.length,
        (∃ c o, r.program.getD q .empty = .letter c o) → (∃ c o, r.program.getD q' .empty = .letter c o) →
        ¬ Record.SharedLeaf S.K r q → ¬ Record.SharedLeaf S.K r q' →
        ∀ p p' a b, Record.WOcc S.cat S.K r q p a → Record.WOcc S.cat S.K r q' p' b →
          Record.WLinked S.cat S.K r a b → q = q' ∧ p = p') ∧
      (Backward r.program ∧ (∀ p < r.program.length, r.program.word p ≠ []) ∧ r.ExprsLinear) ∧
      (r.ContentItems S.K ∧ ∀ f ∈ r.faces, (nodeValue S.K r f.2.2).tgt = (Record.faceReading f).flatMap r.itemWord) ∧
      Bounded (gsize D x) r) ∧
    (∀ r r', PlusRunInvW S.cat S.K r → Record.RunSeries S.cat S.K r r' → PlusRunInvW S.cat S.K r') ∧
    (∀ r rs, PlusRunInvW S.cat S.K r → List.IsChain (Record.RunLink S.cat S.K) (r :: rs) →
      PlusRunInvW S.cat S.K (rs.getLastD r)) := by
  obtain ⟨h1, -⟩ := S.run_spec
  refine ⟨fun x r hr => ⟨(S.plusRunInvW_records x r hr).leafWires,
      ⟨(S.runInv_records x r hr).backward, (S.runInv_records x r hr).wordsNonempty,
        (S.runInv_records x r hr).exprLinear⟩,
      ⟨(S.runInv_records x r hr).contentItems, (S.runInv_records x r hr).contentWord⟩, ((h1 x).2.2 r hr).2⟩,
    fun r r' h hs => plusRunInvW_of_series S.cat S.K h hs, fun r rs h hc => plusRunInvW_of_links h hc⟩

/-- **The runs of the diagram of every record of the run** (the induction of the proof of Lemma 14.40): every letter
lies on a run with exactly two ends (an arc), a run with an auxiliary end starts at exactly one leg, a shared leaf
does not occur, any two occurrences of a node are joined by a chain of steps, the letters of the occurrences of a node
lie on one run letter by letter, and a run carries one letter of one leaf. -/
theorem runsRibbons_records (x : Input D) : ∀ r ∈ (S.run x).records,
    (∀ a, Record.WLetter S.cat S.K r a → Record.TwoEnds S.cat S.K r a) ∧ Record.WRibbonsChain S.cat S.K r ∧
    (∀ q < r.program.length, ¬ Record.SharedLeaf S.K r q → ∀ p a b, Record.WOcc S.cat S.K r q p a →
      Record.WOcc S.cat S.K r q p b → Record.WLinked S.cat S.K r a b) :=
  fun r hr => let h := S.plusRunInvW_records x r hr; ⟨h.arcs, h.chains, h.ribbons⟩

/-- **(RB1) and (RB3) at the closed record of the run**: on `D⁺` no leg carries two markers, every run is an arc
whose two ends are legs and a run with an auxiliary end starts once; a shared leaf does not occur; any two occurrences
of a node of the program are joined by a chain of steps (two sides of a crossing, two legs of a bend, two ends of a
band); the letters of the occurrences of a node lie on one run; a run carries one letter of one leaf. -/
theorem runsRibbons_closed {x : Input D} {r : Record} {root : ℕ} (h : (S.run x).outcome = some (r, root)) :
    Record.RunsArcs S.cat S.K r ∧ Record.RibbonsChain S.cat S.K r ∧ Record.Ribbons S.cat S.K r ∧
      Record.LeafWires S.cat S.K r ∧ Record.LegWiresC S.cat S.K r := by
  obtain ⟨hcl, -, -, -, -, hplus, -⟩ := S.outcome_spec h
  obtain ⟨h1, h2, h3⟩ := plusRunInvW_closed hcl hplus.runs
  exact ⟨h1, ribbonsChain_closed hcl hplus.runs, h2, h3, legWiresC_closed hcl hplus.runs⟩

/-- **(RB1): the runs of `D⁺` are polynomially many** at the closed record of the run: with every wire spelled in at
most `W` letters, the starts of the runs of the expansion `D⁺` and its local tensors times the numbers of the family
are at most `(2880 (arity + numbers + 1) + 51200 W (k + 20)) (|G| + 1)⁵`, `k` the arity of the kit. -/
theorem runsPoly_closed {W : ℕ} (hW1 : 1 ≤ W) (hW : ∀ a, (S.cat.wl a).length ≤ W) {x : Input D} {r : Record}
    {root : ℕ} (h : (S.run x).outcome = some (r, root)) :
    S.plusData.runs (Record.plus S.plusData S.cat S.K r).2 +
        S.plusData.leaves (Record.plus S.plusData S.cat S.K r).2 * S.plusData.numbers ≤
      (2880 * (S.plusData.arity + S.plusData.numbers + 1) + 51200 * W * (S.K.arity + 20)) * (gsize D x + 1) ^ 5 := by
  obtain ⟨hcl, -, hb, hds, hinv, hplus, -, hroot, -⟩ := S.outcome_spec h
  subst hroot
  exact Record.plusWith_positions_le S.cat S.K r _ (gsize D x) W hb hds (by
      have h := hinv.belowSep.1
      rw [hcl.2.2.2] at h
      simpa only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] using h)
    hinv hplus.covered hW1 hW

end Section14Pieces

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

/-- **(RB2) at the closed record of the run at the matrix of the datum**: for every node `q` of the program whose
string is not empty, `q` has a ribbon exactly when it occurs in `D⁺`, and its ribbon is one path of adjacent
occurrences, from its first end to its second, through every occurrence of `q` once: its pieces are occurrences of
`q` itself or the ribbons of the children of `q` seen through their slots, each piece has its ends at the ends of its
path, and the second end of a piece and the first end of the next are the two ends of one step. -/
theorem Section14Concrete.ribbonPaths_closed (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) :
    ∀ q < r.program.length, 0 < Record.flen (concreteCat X) (recordKit X Cp.tagPeriod) r
        (PlusCatalogue.flatAddr (concreteCat X) r.program q) →
      ((∃ B, OccAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
          (Record.plusTagged (concreteCat X) (recordKit X Cp.tagPeriod) r).2
          (PlusCatalogue.flatAddr (concreteCat X) r.program q) B) ↔
        (Record.chainEnds (concreteCat X) (recordKit X Cp.tagPeriod) r q).isSome) ∧
      ∀ Ch, Record.chainOfF (concreteCat X) (recordKit X Cp.tagPeriod) r
          (PlusCatalogue.flatAddr (concreteCat X) r.program q) = some Ch →
        Record.ChainSpec (concreteCat X) (recordKit X Cp.tagPeriod) r
          (PlusCatalogue.flatAddr (concreteCat X) r.program q) Ch := by
  obtain ⟨hcl, -, -, -, -, hplus, -⟩ := S.pieces.outcome_spec h
  have hf : ∀ ws, (concreteCat X).flat ws = flatD (routeBlocks X).wl ws := fun ws => rfl
  have ha : ∀ ws, (concreteCat X).flatAddr ws = flatAddrD (routeBlocks X).wl ws := fun ws => rfl
  intro q hq hL
  exact Record.chainEnds_spec (plusCatalogue_transColour X (routeBlocks X) (routeBanks X)) hplus.covered hcl
    hplus.runs (flatTops_flatD (concreteCat X) (routeBlocks X).wl hf ha r.program) hq hL

end Route

/-! ## Along the run of `lemma14_17` -/

/-- **Lemma 14.39 at every even datum, along the run of Lemma 14.23** (the run of `lemma14_17`, made by the clauses
`partsEvery` at every entrance of the route with a wire system): after the entrance and after every move a leaf of
the program is used for one wire only, the program and the expressions are written once and backwards, the legs of a
content stand at the items of its reading, the counts of Lemma 14.23 are those of the description, and an operation in
series with the runs, or a row of the operations of the moves, keeps the runs of the diagram. -/
theorem lemma14_39_concrete {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀}
    {period : ℕ} (Cy : FramedCyclicPresentation D period) (hev : FramedCyclicPresentation.IsEvenDatum D period)
    (hraw : Cy.HasFiniteRawType) (hroots : D.ConjugationRoots) (E : EvenRouteEntrance D Cy) :
    letI := E.nonempty
    ∀ W : RouteWireSystem E.X,
      let S := (partsEvery Cy hev hraw hroots E W).concrete.pieces
      (∀ x, ∀ r ∈ (S.run x).records,
        (∀ q < r.program.length, ∀ q' < r.program.length,
          (∃ c o, r.program.getD q .empty = .letter c o) → (∃ c o, r.program.getD q' .empty = .letter c o) →
          ¬ Record.SharedLeaf S.K r q → ¬ Record.SharedLeaf S.K r q' →
          ∀ p p' a b, Record.WOcc S.cat S.K r q p a → Record.WOcc S.cat S.K r q' p' b →
            Record.WLinked S.cat S.K r a b → q = q' ∧ p = p') ∧
        (Backward r.program ∧ (∀ p < r.program.length, r.program.word p ≠ []) ∧ r.ExprsLinear) ∧
        (r.ContentItems S.K ∧ ∀ f ∈ r.faces, (nodeValue S.K r f.2.2).tgt = (Record.faceReading f).flatMap r.itemWord) ∧
        Bounded (gsize D x) r) ∧
      (∀ r r', PlusRunInvW S.cat S.K r → Record.RunSeries S.cat S.K r r' → PlusRunInvW S.cat S.K r') ∧
      (∀ r rs, PlusRunInvW S.cat S.K r → List.IsChain (Record.RunLink S.cat S.K) (r :: rs) →
        PlusRunInvW S.cat S.K (rs.getLastD r)) := by
  letI := E.nonempty
  intro W
  exact (partsEvery Cy hev hraw hroots E W).concrete.pieces.wiringRecord

/-- **Lemma 14.40 at every even datum, along the run of Lemma 14.23**: every record of the run keeps the runs of its
diagram (the induction), and at the closed record, on `D⁺`: (RB1) every run is an arc with two ends at legs, and the
starts of the runs and the local tensors are polynomially many, (RB2) the
ribbon of every node of the program is one path of adjacent occurrences through every occurrence once, made of its
own occurrences and the ribbons of its children, (RB3) any two occurrences of a node are joined by a chain of steps;
the letters of a node lie on one run, a run carries one letter of one leaf, a shared leaf does not occur. -/
theorem lemma14_40_concrete {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀}
    {period : ℕ} (Cy : FramedCyclicPresentation D period) (hev : FramedCyclicPresentation.IsEvenDatum D period)
    (hraw : Cy.HasFiniteRawType) (hroots : D.ConjugationRoots) (E : EvenRouteEntrance D Cy) :
    letI := E.nonempty
    ∀ W : RouteWireSystem E.X,
      let S := (partsEvery Cy hev hraw hroots E W).concrete
      (∀ x, ∀ r ∈ (S.pieces.run x).records, PlusRunInvW S.pieces.cat S.pieces.K r) ∧
      (∃ c, ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        S.pieces.plusData.runs (Record.plus S.pieces.plusData S.pieces.cat S.pieces.K r).2 +
          S.pieces.plusData.leaves (Record.plus S.pieces.plusData S.pieces.cat S.pieces.K r).2 *
            S.pieces.plusData.numbers ≤ c * (gsize D x + 1) ^ 5) ∧
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        (Record.RunsArcs S.pieces.cat S.pieces.K r ∧ Record.RibbonsChain S.pieces.cat S.pieces.K r ∧
          Record.Ribbons S.pieces.cat S.pieces.K r ∧ Record.LeafWires S.pieces.cat S.pieces.K r ∧
          Record.LegWiresC S.pieces.cat S.pieces.K r) ∧
        ∀ q < r.program.length, 0 < Record.flen (concreteCat E.X) (recordKit E.X Cy.tagPeriod) r
            (PlusCatalogue.flatAddr (concreteCat E.X) r.program q) →
          ((∃ B, OccAt (Record.tws (concreteCat E.X) (recordKit E.X Cy.tagPeriod) r)
              (Record.plusTagged (concreteCat E.X) (recordKit E.X Cy.tagPeriod) r).2
              (PlusCatalogue.flatAddr (concreteCat E.X) r.program q) B) ↔
            (Record.chainEnds (concreteCat E.X) (recordKit E.X Cy.tagPeriod) r q).isSome) ∧
          ∀ Ch, Record.chainOfF (concreteCat E.X) (recordKit E.X Cy.tagPeriod) r
              (PlusCatalogue.flatAddr (concreteCat E.X) r.program q) = some Ch →
            Record.ChainSpec (concreteCat E.X) (recordKit E.X Cy.tagPeriod) r
              (PlusCatalogue.flatAddr (concreteCat E.X) r.program q) Ch := by
  letI := E.nonempty
  intro W
  let S := (partsEvery Cy hev hraw hroots E W).concrete
  obtain ⟨Wb, hW1, hW⟩ := plusCatalogue_wl_bound E.X
  exact ⟨S.pieces.plusRunInvW_records, ⟨_, fun x r root h => S.pieces.runsPoly_closed hW1 hW h⟩, fun x r root h =>
    ⟨S.pieces.runsRibbons_closed h, S.ribbonPaths_closed h⟩⟩

end SymPlGH.Paper.Section14Record
