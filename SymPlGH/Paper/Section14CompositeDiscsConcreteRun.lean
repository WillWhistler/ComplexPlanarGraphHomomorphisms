module

public import SymPlGH.Paper.Section14CompositeDiscsRun
public import SymPlGH.Paper.Section14CompositeRegroupGuard
public import SymPlGH.Paper.Section14RecordRunFoldCoverNodeShape
public import SymPlGH.Paper.Section14RecordAssemblyConcreteBoxForms
public import SymPlGH.Paper.Section14RecordTableLedgerSpellsKit
public import SymPlGH.Paper.Section14RecordPlusDatumCatalogue
public import SymPlGH.Paper.Section14RecordRotSidesPieces
public import SymPlGH.Paper.Section14RecordAssemblyFinalConcrete

/-!
# The properties of a final record along the run at the matrix of the datum (Section 14.10, Lemma 14.43)

* no letter of the items of a node is a colour letter, when the letters of the wire types are old letters and the
  colour letters are not (`noColourLegs_of`);
* every record of the run has the invariants of the run with the cover of the faces (`recordRun_runStateCover`);
* at the matrix of the datum every record of the run has the properties of a final record in which the discs are read
  (`Record.discHyps_run`), for every reading of the legs of its program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)
open SymPlGH.Decision.Even.Exist SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

/-! ## No colour letter among the letters of the items -/

/-- **No letter of the items of a node is a colour letter**, when the letters of the wire types are old letters and
the colour letters are not. -/
theorem noColourLegs_of {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {wk : ℕ → Word}
    {r : Record} (h : PieceHyps Cat r.program dimE) (hwl : ∀ a, Cat.wl a = wholeWord wk a)
    (hcol : ∀ s, (Cat.colour s).1 ∉ Cat.oldNames) (hT : r.WellTyped K) : NoColourLegs Cat K r := by
  intro i src tgt hl a ha hc
  have hi : i < r.exprs.length := Record.exprLegs_lt hl
  obtain ⟨S, T, hl', -, -, hin⟩ := hT i hi
  rw [hl] at hl'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hl')
  unfold discLetters at ha
  rw [pws_ports h hwl _ hin] at ha
  unfold PlusCatalogue.flatW at ha
  obtain ⟨b, -, hb⟩ := List.mem_flatMap.mp ha
  have hold := h.old b a hb
  obtain ⟨s, c, rfl⟩ := hc
  unfold PlusCatalogue.colourLetter at hold
  split_ifs at hold <;> exact hcol s hold

/-! ## The records of the run -/

section Run

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Pd : PlusData} {Cat : PlusCatalogue Pd}
  {ops : MoveKind → Record → ℕ → Option Record}

/-- **Every record of the run has the invariants of the run with the cover of the faces.** -/
theorem recordRun_runStateCover {entrance : Input D → Record}
    (hent : EntranceSpec D K Kt letters decs PM Cat entrance) (hentc : EntranceCoverSpecN D K Cat entrance)
    (hentT : ∀ x, ExprsTgtShape (entrance x).exprs)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hTg : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind))
    (hc : MovesClose D K Kt letters decs PM ops)
    (hmr : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind)) (x : Input D) :
    ∀ r ∈ (recordRun D entrance selectMove ops x).records, ∃ j, RunStateCoverN D K Kt letters decs PM Cat x j r := by
  have hE : 4 * (edges D x / 2) = 2 * edges D x := by obtain ⟨h, hh⟩ := even_edges x; omega
  have spec := runMoves_spec_coverN (selectMove_spec D K Kt letters decs PM) hm hmp hTg hc hmr x hE (edges D x / 2) 0
    (entrance x) (by omega) (runStateCover_of_entranceSpec hent hentc hentT x)
  intro r hr
  simp only [recordRun] at hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact ⟨0, runStateCover_of_entranceSpec hent hentc hentT x⟩
  · obtain ⟨j, -, hs⟩ := spec.1 r hr
    exact ⟨j, hs⟩

end Run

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

/-- **Every record of the run has the properties of a final record in which the discs are read** (Lemma 14.43), at
the matrix of the datum, for every reading of the legs of its program which reads every leg as the identity: the
invariants of the run, covered, the shape of the expressions, the hypotheses of the values, no colour letter among
the letters of the items, and the readout leaves of the detached trees split. -/
theorem Record.discHyps_run {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
    (hφ : Section14RecordKit.DetachedReads X) (m : ℕ)
    (hsh : ∀ x, ∀ r ∈ (recordRun D (concreteEntrance X Cp) selectMove H.concrete.ops x).records,
      Record.DetachedShapes r) (x : Input D) :
    ∀ r ∈ (recordRun D (concreteEntrance X Cp) selectMove H.concrete.ops x).records,
      ∀ leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature,
        LegsRead (concreteCat X) r.program leg →
        Record.DiscHyps (concreteCat X) (routeTable X (routeTyping X)).alphabet.dim (recordKit X Cp.tagPeriod)
          (routeBlocks X).wl m leg r := by
  intro r hr leg hleg
  set S := H.concrete
  obtain ⟨j, hs⟩ := recordRun_runStateCover S.entrance_spec S.entranceCover S.entranceTgtShape S.moves' S.movesPlus'
    (fun kk => moveSpecTgtShape_shapedOp _ _ _ _ _ _ kk _ (S.movesTgtShape kk)) (movesClose_of_moves S.moves')
    (fun kk => moveSpecRotSides_shapedOp _ _ _ _ _ _ kk _ (S.movesRotSides kk)) x r hr
  have hH := hs.1.1
  have hI := hH.1
  have hplus := hs.1.2.2.2.2.2.2.1
  have hshape := hs.1.2.2.2.2.2.2.2
  have hkit := kit_tableValueHyps X hφ Cp.tagPeriod m
  have hrot : r.RotSides := S.pieces.rotSides_records x r hr
  have hV : ValueHyps (concreteCat X) (routeTable X (routeTyping X)).alphabet.dim (recordKit X Cp.tagPeriod)
      (routeBlocks X).wl m leg r := by
    refine ⟨hkit.1, hkit.2.1 r.program, hleg, hI.backward, hI.exprsBelow, hI.typed, hI.exprTyped,
      fun e he t w hE => ?_, hrot⟩
    rw [hkit.2.2 w]
    exact kit_detachedSpells X hφ Cp.tagPeriod hplus.covered e he t w hE
  exact ⟨hI, hplus.covered, hshape, hV,
    noColourLegs_of (hkit.2.1 r.program) hkit.1.dims.wl (fun s => (routeStrand_names X (routeTyping X) s).2)
      hI.typed,
    hsh x r hr⟩

end Route

end SymPlGH.Paper.Section14Composite
