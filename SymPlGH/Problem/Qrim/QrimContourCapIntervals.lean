module

public import SymPlGH.Problem.Qrim.QrimNumberedGaps
public import SymPlGH.Problem.ReadExposedBodyCap
public import SymPlGH.Problem.BasedRimArc

/-!
# Read the full original caps on the same measured Q rim

The numbered contour visits the middle of each exposed cap.
Use those same visits to read both original tips and the whole
interval of each cap in the actual based perimeter.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open Set unitInterval Kasteleyn PlaneOrientation
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {A : ExactRibbonAtlas D} {returns : Finset E} {c : G.Components returns}

private theorem originalCaps_pairwise (A : ExactRibbonAtlas D) :
    Pairwise (fun d e : Dart E =>
      Disjoint (range ((A.strip d.1).capArc d.2)) (range ((A.strip e.1).capArc e.2))) := by
  rintro ⟨e,b⟩ ⟨f,c⟩ different
  apply disjoint_left.mpr
  rintro p ⟨t,rfl⟩ ⟨s,same⟩
  rcases eq_or_ne e f with rfl | distinct
  · have clocks : ExactDrawingEdgeStrip.capPosition c = ExactDrawingEdgeStrip.capPosition b :=
      congrArg Prod.fst ((A.strip e).chart.injective same)
    have bc : b = c := by
      cases b <;> cases c <;> simp_all [ExactDrawingEdgeStrip.capPosition]
    exact different (Prod.ext rfl bc)
  · exact disjoint_left.mp (A.strips distinct)
      (ExactDrawingEdgeStrip.capArc_mem_closedStrip (C := fun v => (A.vertex v).rayAligned)
        (R := fun _ => univ) (A.strip e) b t)
      (same ▸ ExactDrawingEdgeStrip.capArc_mem_closedStrip (C := fun v => (A.vertex v).rayAligned)
        (R := fun _ => univ) (A.strip f) c s)

variable (row : QrimComponentContour A returns c) {base : Plane}

/-- The original cap intervals in the order of the emitted
middle-sample word, with the actual two transverse tips. -/
structure QrimContourCapIntervals
    (W : BasedRimWord (originalDartCutPoint (fun v => (A.vertex v).rayAligned)) D.support
      (frontier (homeomorphicClosedDisk row.chart)) base row.word) where
  first : Fin row.word.length → I
  last : Fin row.word.length → I
  firstInside : ∀ i, 0 < first i
  lastInside : ∀ i, last i < 1
  middle : ∀ i, first i < W.time i ∧ W.time i < last i
  separated : ∀ {i j}, i < j → last i < first j
  capRange : ∀ i, let d := row.word.get i
    range ((A.strip d.1).capArc d.2) = W.path '' Icc (first i) (last i)
  firstTip : ∀ i, let d := row.word.get i
    W.path (first i) = (A.strip d.1).stripTip d.2 (!d.2)
  lastTip : ∀ i, let d := row.word.get i
    W.path (last i) = (A.strip d.1).stripTip d.2 d.2

/-- Read the full interval of every exposed cap on that exact
based word, using the same root gap retained by the forest run. -/
theorem exists_qrimContourCapIntervals [Finite V] [Finite E]
    (W : BasedRimWord (originalDartCutPoint (fun v => (A.vertex v).rayAligned)) D.support
      (frontier (homeomorphicClosedDisk row.chart)) base row.word)
    (positive : W.HasWinding 1)
    (baseClear : ∀ d : Dart E, base ∉ range ((A.strip d.1).capArc d.2)) :
    Nonempty (QrimContourCapIntervals row W) := by
  let current (i : Fin row.word.length) := row.word.get i
  let cap (d : Dart E) := (A.strip d.1).capArc d.2
  let plate (v : V) := (A.vertex v).rayAligned
  have separate : Pairwise fun v w => Disjoint (plate v).disk (plate w).disk := by
    simpa only [plate,ExactDrawingVertexDisk.rayAligned_disk] using A.disks
  have read (i : Fin row.word.length) :
      ∃ u v : I, (0 : I) < u ∧ v < 1 ∧ u < W.time i ∧ W.time i < v ∧
        range (cap (current i)) = W.path '' Icc u v ∧
        W.path u = (A.strip (current i).1).stripTip (current i).2 (!(current i).2) ∧
        W.path v = (A.strip (current i).1).stripTip (current i).2 (current i).2 := by
    let d := current i
    obtain ⟨tail,unused⟩ := (row.wordRead d).mp (List.get_mem _ _)
    have onFrontier (t : I) : cap d t ∈ frontier (homeomorphicClosedDisk row.chart) :=
      selectedRibbon_exposedCap_onFrontier plate A.strip separate A.strips row.tree
        d tail unused row.chart row.diskRead t
    obtain ⟨u,v,uLive,ordered,vLive,interval,inside⟩ :=
      W.exists_arc_interval (cap d) ((A.strip d.1).capArc_injective d.2)
        (range_subset_iff.mpr onFrontier) (baseClear d)
    obtain ⟨m,locate,centre⟩ := inside PlaneDrawing.half half_inside
    have onCentre := centre.trans ((A.strip d.1).capArc_half d.2)
    have clock : m = W.time i := W.eq_time_of_port i onCentre
    have signed : W.HasWinding (planeSign (plate (G.dartPair d).1).chart) :=
      (A.vertexPositive _).symm ▸ positive
    have tips : W.path u = (A.strip d.1).stripTip d.2 (!d.2) ∧
        W.path v = (A.strip d.1).stripTip d.2 d.2 := by
      have atCap := read_selectedRibbon_exposedCapTips plate A.strip separate A.strips row.tree
        d.1 d.2 tail unused row.chart row.diskRead W (A.row (G.dartPair d).1) signed
        uLive ordered vLive interval inside
      dsimp only at atCap
      rw [A.reverseCap_of_dart,Bool.not_not] at atCap
      exact atCap
    exact ⟨u,v,uLive,vLive,clock ▸ locate.1,clock ▸ locate.2,interval,tips⟩
  choose start finish fields using read
  have order {i j : Fin row.word.length} (before : i < j) : finish i < start j := by
    by_contra! overlap
    have sameTime : W.time i < W.time j := W.order before
    let p := max (W.time i) (start j)
    have onI : p ∈ Icc (start i) (finish i) :=
      ⟨(fields i).2.2.1.le.trans (le_max_left _ _),
        max_le (fields i).2.2.2.1.le overlap⟩
    have onJ : p ∈ Icc (start j) (finish j) :=
      ⟨le_max_right _ _,max_le (sameTime.le.trans (fields j).2.2.2.1.le)
        ((fields j).2.2.1.le.trans (fields j).2.2.2.1.le)⟩
    have different : current i ≠ current j := (List.nodup_iff_injective_get.mp row.word_nodup).ne before.ne
    have hit (k : Fin row.word.length) (there : p ∈ Icc (start k) (finish k)) :
        W.path p ∈ range (cap (current k)) :=
      (fields k).2.2.2.2.1.symm.subset (mem_image_of_mem W.path there)
    exact disjoint_left.mp (originalCaps_pairwise A different) (hit i onI) (hit j onJ)
  exact ⟨⟨start,finish,fun i => (fields i).1,fun i => (fields i).2.1,
    fun i => ⟨(fields i).2.2.1,(fields i).2.2.2.1⟩,order,
    fun i => (fields i).2.2.2.2.1,fun i => (fields i).2.2.2.2.2.1,
    fun i => (fields i).2.2.2.2.2.2⟩⟩

end SymPlGH.TwoSorted
