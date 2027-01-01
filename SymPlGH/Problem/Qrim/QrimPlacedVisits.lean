module

public import SymPlGH.Problem.Qrim.QrimContourGapSeparation
public import SymPlGH.Problem.Qrim.QrimLaneClearance
public import SymPlGH.Problem.Qrim.QrimPaidReturnBody

/-!
# The original visits of one simultaneous paid rim

There is one measured contour per row component. Every visit reads
one old dart, and the return visit census agrees in both directed
positions with the actual cut of the old return drawing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open Set Kasteleyn
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}

/-- Only row components carry a rim. A column, even if shared
by several of those rims, has no new row collar of its own. -/
abbrev QrimRowComponent (G : MultiGraph V E) (returns : Finset E) (column : V → Bool) :=
  {c : G.Components returns // ∃ v, column v = false ∧ Quotient.mk (G.componentSetoid returns) v = c}

/-- The placed rim row of one component: its contour, base point and based rim word over the
    original darts. -/
structure QrimPlacedRow (A : ExactRibbonAtlas D) (returns : Finset E) (c : G.Components returns) where
  contour : QrimComponentContour A returns c
  base : Plane
  word : BasedRimWord (originalDartCutPoint (fun v => (A.vertex v).rayAligned)) D.support
    (frontier (homeomorphicClosedDisk contour.chart)) base contour.word
  caps : QrimContourCapIntervals contour word

/-- The complete cap table uses the exact same numbered contour as the
original tree scan. Its base is the actual retained original gap. -/
theorem exists_numberedQrimPlacedRow [Finite V] [Finite E] [DecidableEq V] [DecidableEq E]
    (A : ExactRibbonAtlas D) (returns : Finset E) (c : G.Components returns) (root : V)
    (rootAt : Quotient.mk (G.componentSetoid returns) root = c)
    (site : V ↪ ℕ) (number : E ↪ ℕ) (vertices : List V) (unique : vertices.Nodup)
    (sites : ∀ v, v ∈ vertices) (edges : List E) (allEdges : ∀ e, e ∈ edges)
    (edgeIDs : ∀ i : Fin edges.length, number (edges.get i) = i.val)
    (original : PlanarityLRRealization.RotationRows G)
    (orientation : ∀ v, original.row v ~r List.ofFn (fun i => ((A.row v).label i).val)) :
    let input := (((qrimReturnComponent returns c).numberedBodyTreeIncidence site edges,site root),
      numberedBodyRotations number original vertices,(original.row root).map (bodyPortNumber number))
    ∃ row : QrimPlacedRow A returns c,
      (numberedQrimContourProgram.run input).1 = row.contour.word.map (bodyPortNumber number) := by
  obtain ⟨row,read,base,word,positive,clear⟩ :=
    exists_numberedQrimContour_withClearBase A returns c root rootAt site number vertices unique sites
      edges allEdges edgeIDs original orientation
  obtain ⟨caps⟩ := exists_qrimContourCapIntervals row word positive clear
  exact ⟨⟨row,base,word,caps⟩,read⟩

/-- One measured row choice per old component, all in the same
original drawing. The two edge cases are the original typed labels. -/
structure QrimPlacedRows (A : ExactRibbonAtlas D) (returns : Finset E) (column : V → Bool) where
  row : ∀ c : QrimRowComponent G returns column, QrimPlacedRow A returns c.val
  rowEdge : ∀ e ∈ returns, column (G.src e) = false ∧ column (G.dst e) = false
  crossEdge : ∀ e ∉ returns,
    (column (G.src e) = false ∧ column (G.dst e) = true) ∨
      (column (G.src e) = true ∧ column (G.dst e) = false)

namespace QrimPlacedRows

variable {A : ExactRibbonAtlas D} {returns : Finset E} {column : V → Bool}
  (C : QrimPlacedRows A returns column)

/-- The visits of the rim: a row component and a position in its contour word. -/
abbrev Visit :=
  Σ c : QrimRowComponent G returns column, Fin (C.row c).contour.word.length

/-- The dart visited at a rim visit. -/
def dart (u : C.Visit) : Dart E := (C.row u.1).contour.word.get u.2

/-- The next visit on the same component, cyclically. -/
def next (u : C.Visit) : C.Visit := ⟨u.1,qrimNextCap u.2⟩

/-- The tail of a visit dart lies in the visit's component. -/
theorem tail_component (u : C.Visit) :
    Quotient.mk (G.componentSetoid returns) (G.dartPair (C.dart u)).1 = u.1.val :=
  ((C.row u.1).contour.vertexRead _).mp
    (((C.row u.1).contour.wordRead _).mp (List.get_mem _ _)).1

/-- The visit dart map is injective. -/
theorem dart_injective : Function.Injective C.dart := by
  intro ⟨c,i⟩ ⟨d,j⟩ same
  have roots : c = d := Subtype.ext ((C.tail_component ⟨c,i⟩).symm.trans
    ((congrArg (fun x => Quotient.mk (G.componentSetoid returns) (G.dartPair x).1) same).trans
      (C.tail_component ⟨d,j⟩)))
  subst d
  have pos : i = j := by
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff (C.row c).word.nodup).mp same
  exact congrArg (fun k => (⟨c,k⟩ : C.Visit)) pos

/-- Column vertices are not in any row contour tree. -/
theorem column_off_tree (c : QrimRowComponent G returns column) (v : V)
    (atColumn : column v = true) : v ∉ (C.row c).contour.tree.vertices := by
  rintro here
  obtain ⟨root,side,rootRead⟩ := c.property
  have same := Quotient.exact (((C.row c).contour.vertexRead v).mp here |>.trans rootRead.symm)
  have constant : G.EdgeConstant returns column := fun e used => (C.rowEdge e used).1.trans (C.rowEdge e used).2.symm
  exact Bool.false_ne_true (side.symm.trans ((G.edgeConstant_respects returns column constant same).symm.trans atColumn))

/-- The tail of a visit dart is a row vertex. -/
theorem tail_row (u : C.Visit) : column (G.dartPair (C.dart u)).1 = false := by
  by_contra notRow
  have side : column (G.dartPair (C.dart u)).1 = true := Bool.eq_true_of_not_eq_false notRow
  apply C.column_off_tree u.1 _ side
  exact ((C.row u.1).contour.vertexRead _).mpr (C.tail_component u)

/-- The head of a visit dart is a column vertex exactly when its edge is not a return. -/
theorem head_column_iff (u : C.Visit) :
    column (G.dartPair (C.dart u)).2 = true ↔ (C.dart u).1 ∉ returns := by
  rcases name : C.dart u with ⟨e,side⟩
  have tail := C.tail_row u
  rw [name] at tail
  constructor
  · intro head used
    rcases C.rowEdge e used with ⟨source,target⟩
    cases side <;> simp [MultiGraph.dartPair,source,target] at head
  · intro cross
    rcases C.crossEdge e cross with apart | apart <;>
      cases side <;> simp [MultiGraph.dartPair,apart.1,apart.2] at tail ⊢

/-- Omit exactly those bearing returns used in their old component tree. -/
def activeReturns : Finset E :=
  returns.filter fun e => ∀ c : QrimRowComponent G returns column, e ∉ (C.row c).contour.tree.edges

/-- No visit dart edge lies in a row contour tree. -/
theorem tree_omits (u : C.Visit) (c : QrimRowComponent G returns column) :
    (C.dart u).1 ∉ (C.row c).contour.tree.edges := by
  intro captured
  have there : (G.dartPair (C.dart u)).1 ∈ (C.row c).contour.tree.vertices := by
    rcases name : C.dart u with ⟨e,b⟩
    rw [name] at captured
    cases b
    · exact (C.row c).contour.tree.target_mem e captured
    · exact (C.row c).contour.tree.source_mem e captured
  have places := ((C.row c).contour.vertexRead _).mp there
  have same : c = u.1 := Subtype.ext (places.symm.trans (C.tail_component u))
  subst c
  exact (((C.row u.1).contour.wordRead _).mp (List.get_mem _ _)).2 captured

/-- A visit dart whose head is a row vertex lies on an active return. -/
theorem dart_is_active (u : C.Visit) (atRow : column (G.dartPair (C.dart u)).2 = false) :
    (C.dart u).1 ∈ C.activeReturns := by
  refine Finset.mem_filter.mpr ⟨?_,C.tree_omits u⟩
  by_contra unused
  exact Bool.false_ne_true (atRow.symm.trans ((C.head_column_iff u).mpr unused))

/-- Every retained return contributes both distinct original visits. -/
theorem exists_visit_at_return (d : QrimReturnDart C.activeReturns) :
    ∃ u : C.Visit, C.dart u = d.val := by
  obtain ⟨inReturns,omits⟩ := Finset.mem_filter.mp d.property
  let v := (G.dartPair d.val).1
  have rowSide : column v = false := by
    rcases d with ⟨⟨e,b⟩,live⟩
    cases b
    · exact (C.rowEdge _ inReturns).2
    · exact (C.rowEdge _ inReturns).1
  let c : QrimRowComponent G returns column := ⟨Quotient.mk _ v,v,rowSide,rfl⟩
  have inWord : d.val ∈ (C.row c).contour.word :=
    ((C.row c).contour.wordRead _).mpr ⟨((C.row c).contour.vertexRead v).mpr rfl,omits c⟩
  obtain ⟨i,entry⟩ := List.mem_iff_get.mp inWord
  exact ⟨⟨c,i⟩,entry⟩

end QrimPlacedRows

end SymPlGH.TwoSorted
