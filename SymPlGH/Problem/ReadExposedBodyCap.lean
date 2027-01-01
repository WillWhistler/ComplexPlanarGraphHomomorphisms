module

public import SymPlGH.Problem.BasedBodyOrientation
public import SymPlGH.Problem.Selected.SelectedExposedCapWindow
public import SymPlGH.Problem.Measured.MeasuredCapReversalSign
public import SymPlGH.Problem.Original.OriginalStripRailGeometry

/-!
# Read an exposed body cap in its actual old direction

The old based rim represents its full contour orientation.
Locally the rim has the same owner-side model as the original
port. Its measured cap clock therefore has the same transverse
direction as that owner's existing row.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.BasedRimWord

open Set unitInterval PlaneDrawing

variable {A : Type} {point : A → Plane} {common rim : Set Plane}
variable {base : Plane} {word : List A}
variable (W : BasedRimWord point common rim base word)

/-- The two ends of a known measured cap interval are read in
one of the two original transverse directions. -/
theorem exists_orientedCapTipClock (cap : C(I,Plane))
    {u v : I} (uv : u < v) (short : v < 1)
    (rangeRead : range cap = W.path '' Icc u v)
    (insideRead : ∀ t : I, Inside t → ∃ s ∈ Ioo u v, W.path s = cap t) :
    ∃ reverse : Bool,
      cap (orientedTime reverse 0) = W.path u ∧ cap (orientedTime reverse 1) = W.path v := by
  have endpoint (a : I) (located : a = u ∨ a = v) :
      cap 0 = W.path a ∨ cap 1 = W.path a := by
    have there : a ∈ Icc u v := by
      rcases located with rfl | rfl
      · exact ⟨le_rfl,uv.le⟩
      · exact ⟨uv.le,le_rfl⟩
    obtain ⟨t,equal⟩ := rangeRead.symm.subset ⟨a,there,rfl⟩
    by_cases atZero : t = 0
    · exact Or.inl (atZero ▸ equal)
    by_cases atOne : t = 1
    · exact Or.inr (atOne ▸ equal)
    obtain ⟨s,proper,read⟩ := insideRead t (inside_of_ne_endpoints atZero atOne)
    have same : s = a := W.simple (proper.2.trans short) (there.2.trans_lt short) (read.trans equal)
    rcases located with isLeft | isRight
    · exact (proper.1.ne' (same.trans isLeft)).elim
    · exact (proper.2.ne (same.trans isRight)).elim
  have different : W.path u ≠ W.path v := fun same => uv.ne (W.simple (uv.trans short) short same)
  rcases endpoint u (Or.inl rfl) with forward | backward
  · rcases endpoint v (Or.inr rfl) with clash | finish
    · exact (different (forward.symm.trans clash)).elim
    · exact ⟨false,forward,finish⟩
  · rcases endpoint v (Or.inr rfl) with finish | clash
    · refine ⟨true,?_,?_⟩
      · rw [show orientedTime true 0 = 1 from Subtype.ext (by norm_num [orientedTime,reverseTime])]
        exact backward
      · rw [show orientedTime true 1 = 0 from Subtype.ext (by norm_num [orientedTime,reverseTime])]
        exact finish
    · exact (different (backward.symm.trans clash)).elim

end PlanarHom.MultiGraph.BasedRimWord

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn PlaneOrientation

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {R : E → Set Plane}
variable (C : ∀ v, ExactDrawingVertexDisk D v (U v))
variable (S : ∀ e, ExactDrawingEdgeStrip C e (R e))

/-- The actual old body contour traverses its exposed original cap
in the original tail owner's measured direction. -/
theorem read_selectedRibbon_exposedCapTips [Finite V] [Finite E]
    (verticesApart : Pairwise fun v w => Disjoint (C v).disk (C w).disk)
    (stripsApart : Pairwise fun e f => Disjoint (S e).closedStrip (S f).closedStrip)
    (F : SelectedSubgraph G) (e : E) (side : Bool)
    (tail : (G.dartPair (e,side)).1 ∈ F.vertices) (unused : e ∉ F.edges)
    (H : Plane ≃ₜ Plane) (body : homeomorphicClosedDisk H = selectedRibbon C S F)
    {A : Type} {point : A → Plane} {common : Set Plane} {base : Plane} {word : List A}
    (W : BasedRimWord point common (frontier (homeomorphicClosedDisk H)) base word)
    (row : NumberedRimCapMeasure (C (G.dartPair (e,side)).1).chart (outgoingRibbonCap S (G.dartPair (e,side)).1))
    (signed : W.HasWinding (planeSign (C (G.dartPair (e,side)).1).chart))
    {u v : I} (uPos : 0 < u) (uv : u < v) (vShort : v < 1)
    (capRange : range ((S e).capArc side) = W.path '' Icc u v)
    (capInside : ∀ t : I, Inside t → ∃ s ∈ Ioo u v, W.path s = (S e).capArc side t) :
    let bit := row.reverseCap ⟨(e,side),rfl⟩
    W.path u = (S e).stripTip side bit ∧ W.path v = (S e).stripTip side (!bit) := by
  intro bit
  let cap := (S e).capArc side
  obtain ⟨K,region,walk⟩ := W.exists_roundChart
  have sign : planeSign K = planeSign (C (G.dartPair (e,side)).1).chart :=
    W.planeSign_eq_of_traversal K 1 region walk signed
  obtain ⟨rev,first,last⟩ := W.exists_orientedCapTipClock cap uv vShort capRange capInside
  obtain ⟨mid,location,atMid⟩ := capInside half half_inside
  have num : Nat.card Unit = 1 := Nat.card_unique
  let measure : NumberedRimCapMeasure K (fun _ : Unit => cap) :=
    { base := 1
      label := (finCongr num).trans finOneEquiv
      reverseCap := fun _ => rev
      first := fun _ => u
      last := fun _ => v
      centre := fun _ => mid
      firstInside := fun _ => ⟨uPos,uv.trans vShort⟩
      lastInside := fun _ => ⟨uPos.trans uv,vShort⟩
      separated := by
        intro i j less
        have jSmall : j.val < 1 := num ▸ j.isLt
        have ij : i.val < j.val := less
        omega
      centreBetween := fun _ => location
      firstRead := fun _ => first.trans (walk u).symm
      lastRead := fun _ => last.trans (walk v).symm
      centreRead := fun _ => atMid.symm.trans (walk mid).symm
      rangeRead := by
        intro _ p onCap
        obtain ⟨t,inside,read⟩ := capRange.subset onCap
        exact ⟨t,inside,(walk t).trans read⟩ }
  have capOn (t : I) : cap t ∈ frontier (homeomorphicClosedDisk K) := by
    obtain ⟨s,_,read⟩ := capRange.subset (mem_range_self t)
    rw [← read,← walk]
    exact roundRimTraversal_on_frontier K 1 s
  have capModel := exists_selectedRibbon_capModelSides C S verticesApart stripsApart F e side tail unused K
    (region.trans body)
  have newSign := ExactDrawingEdgeStrip.measuredCap_sign_of_modelSides S (e := e) side measure () rfl capOn capModel
  have oldSign := ExactDrawingEdgeStrip.measuredCap_sign S (e := e) side row
  rw [planeSign_roundDiskChart,sign] at newSign
  dsimp only at oldSign
  rw [planeSign_roundDiskChart] at oldSign
  have equal : coordinateSign (!side) * coordinateSign rev = coordinateSign (!side) * coordinateSign bit :=
    newSign.symm.trans oldSign
  have cancel : ∀ s a b : Bool, coordinateSign s * coordinateSign a = coordinateSign s * coordinateSign b →
    a = b := by decide
  have revEq := cancel (!side) rev bit equal
  rw [revEq] at first last
  exact ⟨first.symm.trans ((S e).originalCapPath side bit).source,
    last.symm.trans ((S e).originalCapPath side bit).target⟩

end PlanarHom.MultiGraph.PlaneDrawing
