module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardRootOccurrences
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardRootMarks
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardBodyChart

/-!
# The numbered rooted site is the actual marked operator

The occurrence chart reads the original palette diagram at every
encoder address. Its complete exterior and tensor agree with the
actual rooted split, head and tail circuit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator NativeRailPiece NativeRailPlacement
open SymPlGH.TwoSorted.NativeSeamRosterNames PlanarHom.MultiGraph

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf) (n : ℕ)

abbrev A_nativeCheckerboardNumberedSite := siteNative D n
abbrev NativeCheckerboardNumberedSite.site := actualRootedSite D n
open NativeCheckerboardNumberedSite
abbrev C_nativeCheckerboardNumberedSite := bodyChart D n
abbrev roster_nativeCheckerboardNumberedSite := names D n

/-- The occurrence chart of the numbered site. -/
def siteChart :
    FieldedOccurrenceChart (site D n).gadget.input (A_nativeCheckerboardNumberedSite D n).graph (A_nativeCheckerboardNumberedSite D n).vertexSide
      (roster_nativeCheckerboardNumberedSite D n).leftMarkWord (roster_nativeCheckerboardNumberedSite D n).rightMarkWord :=
  (D.rootAt n).seriesOccurrenceChart (a := 1) (b := 2) (c := checkerboardSiteArity n)
    (actualBody D n) (A_nativeCheckerboardNumberedSite D n).graph (placedRoot D (C_nativeCheckerboardNumberedSite D n)) (placedRootEdges D (C_nativeCheckerboardNumberedSite D n))
    (placedRootEdges_src D (C_nativeCheckerboardNumberedSite D n)) (placedRootEdges_dst D (C_nativeCheckerboardNumberedSite D n))
    (A_nativeCheckerboardNumberedSite D n).vertexSide (placedRoot_tag_left D (C_nativeCheckerboardNumberedSite D n)) (placedRoot_tag_right D (C_nativeCheckerboardNumberedSite D n))
    (roster_nativeCheckerboardNumberedSite D n).leftMarkWord (roster_nativeCheckerboardNumberedSite D n).rightMarkWord
    (placedRoot_marks D (C_nativeCheckerboardNumberedSite D n) false) (placedRoot_marks D (C_nativeCheckerboardNumberedSite D n) true)

set_option maxHeartbeats 300000 in
/-- The site chart sends each port to its exterior wire. -/
theorem siteChart_port (i : Fin (1+checkerboardSiteArity n)) :
    (siteChart D n).incidence.vertex ((site D n).gadget.ports i) = .inl (exteriorWire n i) :=
  ((D.rootAt n).seriesOccurrenceChart_port (a := 1) (b := 2) (c := checkerboardSiteArity n)
    (actualBody D n) (A_nativeCheckerboardNumberedSite D n).graph (placedRoot D (C_nativeCheckerboardNumberedSite D n)) (placedRootEdges D (C_nativeCheckerboardNumberedSite D n))
    (placedRootEdges_src D (C_nativeCheckerboardNumberedSite D n)) (placedRootEdges_dst D (C_nativeCheckerboardNumberedSite D n))
    (A_nativeCheckerboardNumberedSite D n).vertexSide (placedRoot_tag_left D (C_nativeCheckerboardNumberedSite D n)) (placedRoot_tag_right D (C_nativeCheckerboardNumberedSite D n))
    (roster_nativeCheckerboardNumberedSite D n).leftMarkWord (roster_nativeCheckerboardNumberedSite D n).rightMarkWord
    (placedRoot_marks D (C_nativeCheckerboardNumberedSite D n) false) (placedRoot_marks D (C_nativeCheckerboardNumberedSite D n) true) i).trans
      (placedRoot_exterior D (C_nativeCheckerboardNumberedSite D n) i)

theorem site_plane : (A_nativeCheckerboardNumberedSite D n).graph.Planar := by
  obtain ⟨drawing,_⟩ := (site D n).gadget.ordered
  exact (siteChart D n).incidence.planar_iff.mp ⟨drawing⟩

/-- The fielded layout of the numbered site. -/
def numberedSiteLayout : FieldedLayout P := (roster_nativeCheckerboardNumberedSite D n).layoutFielded (site_plane D n)

/-- The numbered site layout is the output of the local site layout program. -/
theorem numberedSiteLayout_run :
    (numberedSiteLayout D n).val = (checkerboardLocalSiteLayoutProgram D).run n :=
  layout_exact D n

theorem numbered_site_tag (v : (A_nativeCheckerboardNumberedSite D n).Vertex) :
    shoreSide ((roster_nativeCheckerboardNumberedSite D n).layoutIncidence.vertex v) = (A_nativeCheckerboardNumberedSite D n).vertexSide v := by
  cases tag : (A_nativeCheckerboardNumberedSite D n).vertexSide v
  · exact congrArg shoreSide ((roster_nativeCheckerboardNumberedSite D n).vertexNumber_left ⟨v,tag⟩)
  · exact congrArg shoreSide ((roster_nativeCheckerboardNumberedSite D n).vertexNumber_right ⟨v,tag⟩)

/-- The incidence equivalence of the numbered site. -/
def numberedSiteIncidence :
    FieldedIncidenceEquiv (site D n).gadget.input (fielded P (numberedSiteLayout D n)) where
  incidence := (siteChart D n).incidence.trans (roster_nativeCheckerboardNumberedSite D n).layoutIncidence
  shore v := (numbered_site_tag D n _).trans ((siteChart D n).tag v)
  leftWord v := by
    let o := (siteChart D n).incidence.vertex v
    change leftFieldWord (site D n).gadget.input v = leftFieldWord (fielded P (numberedSiteLayout D n))
      ((roster_nativeCheckerboardNumberedSite D n).layoutIncidence.vertex o)
    cases v with
    | inl i =>
      let q : {x : (A_nativeCheckerboardNumberedSite D n).Vertex // (A_nativeCheckerboardNumberedSite D n).vertexSide x = false} := ⟨o,(siteChart D n).tag (.inl i)⟩
      have read : (roster_nativeCheckerboardNumberedSite D n).layoutIncidence.vertex o = .inl ((roster_nativeCheckerboardNumberedSite D n).leftNumber q) :=
        (roster_nativeCheckerboardNumberedSite D n).vertexNumber_left q
      rw [read]
      exact ((siteChart D n).leftWord (.inl i)).trans
        ((roster_nativeCheckerboardNumberedSite D n).layoutFielded_leftMarkWord (site_plane D n) q).symm
    | inr i =>
      let q : {x : (A_nativeCheckerboardNumberedSite D n).Vertex // (A_nativeCheckerboardNumberedSite D n).vertexSide x = true} := ⟨o,(siteChart D n).tag (.inr i)⟩
      have read : (roster_nativeCheckerboardNumberedSite D n).layoutIncidence.vertex o = .inr ((roster_nativeCheckerboardNumberedSite D n).rightNumber q) :=
        (roster_nativeCheckerboardNumberedSite D n).vertexNumber_right q
      rw [read]
      rfl
  rightWord v := by
    let o := (siteChart D n).incidence.vertex v
    change rightFieldWord (site D n).gadget.input v = rightFieldWord (fielded P (numberedSiteLayout D n))
      ((roster_nativeCheckerboardNumberedSite D n).layoutIncidence.vertex o)
    cases v with
    | inl i =>
      let q : {x : (A_nativeCheckerboardNumberedSite D n).Vertex // (A_nativeCheckerboardNumberedSite D n).vertexSide x = false} := ⟨o,(siteChart D n).tag (.inl i)⟩
      have read : (roster_nativeCheckerboardNumberedSite D n).layoutIncidence.vertex o = .inl ((roster_nativeCheckerboardNumberedSite D n).leftNumber q) :=
        (roster_nativeCheckerboardNumberedSite D n).vertexNumber_left q
      rw [read]
      rfl
    | inr i =>
      let q : {x : (A_nativeCheckerboardNumberedSite D n).Vertex // (A_nativeCheckerboardNumberedSite D n).vertexSide x = true} := ⟨o,(siteChart D n).tag (.inr i)⟩
      have read : (roster_nativeCheckerboardNumberedSite D n).layoutIncidence.vertex o = .inr ((roster_nativeCheckerboardNumberedSite D n).rightNumber q) :=
        (roster_nativeCheckerboardNumberedSite D n).vertexNumber_right q
      rw [read]
      exact ((siteChart D n).rightWord (.inr i)).trans
        ((roster_nativeCheckerboardNumberedSite D n).layoutFielded_rightMarkWord (site_plane D n) q).symm

/-- The actual rooted operator, in the deterministic writer's numbering. -/
def numberedSite :
    MarkedRectangularOperator R (fun _ : Fin 1 => side) (checkerboardSiteShore side false n)
      (fun _ : Fin 1 => checkerboardWorkCurrent grade n) (checkerboardSiteCurrent grade leaf n) where
  gadget := FieldedIncidenceEquiv.boundary (site D n).gadget (numberedSiteIncidence D n)
  entry i := by
    rw [FieldedIncidenceEquiv.boundary_current]
    exact (site D n).entry i
  exit i := by
    rw [FieldedIncidenceEquiv.boundary_current]
    exact (site D n).exit i

/-- The input of the numbered site gadget is the fielded program run on its layout. -/
theorem numberedSite_input :
    (numberedSite D n).gadget.input = (fieldedProgram P).run (numberedSiteLayout D n) :=
  (fieldedProgram_run P (numberedSiteLayout D n)).symm

/-- The numbered site has the same table as the site. -/
theorem numberedSite_table : (numberedSite D n).table = (site D n).table := by
  ext y x
  exact FieldedIncidenceEquiv.boundary_tensor (site D n).gadget (numberedSiteIncidence D n) (operatorContour x y)

/-- The `i`-th port of the numbered site gadget is the `i`-th exterior vertex of the layout. -/
theorem numberedSite_port (i : Fin (1+checkerboardSiteArity n)) :
    (numberedSite D n).gadget.ports i = layoutExterior D n i := by
  change (roster_nativeCheckerboardNumberedSite D n).layoutIncidence.vertex ((siteChart D n).incidence.vertex ((site D n).gadget.ports i)) = _
  rw [siteChart_port]
  rfl

end SymPlGH.Record.CheckerboardSiteCoupon
