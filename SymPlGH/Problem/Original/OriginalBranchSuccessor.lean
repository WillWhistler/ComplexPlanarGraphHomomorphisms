module

public import SymPlGH.Problem.Original.OriginalChildContour
public import SymPlGH.Problem.Original.OriginalArcOrder
public import SymPlGH.Problem.Original.OriginalOrderedHeadArc
public import SymPlGH.Problem.Original.OriginalStripCapOpposition
public import SymPlGH.Problem.HeadComplementOrder

/-!
# The exact successor at an original strip and head seam

The tail orientation fixes the two contacts. The opposite cap
orientation on the same strip makes the inserted row the original
head row recut after the consumed mate.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn PlanarityLRRealization PlaneOrientation

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {R : E → Set Plane}
variable (C : ∀ v, ExactDrawingVertexDisk D v (U v))
variable (S : ∀ e, ExactDrawingEdgeStrip C e (R e))

private abbrev Outgoing (v : V) := {a : Dart E // (G.dartPair a).1 = v}

private theorem dartMate_at_head (e : E) (side : Bool) :
    (G.dartPair (e,!side)).1 = (G.dartPair (e,side)).2 := by
  cases side <;> rfl

private theorem portFrontier_eq_originalCuts (v : V) :
    frontier (C v).disk ∩ D.support = range (fun a : Outgoing (G := G) v => originalDartCutPoint C a.val) := by
  rw [inter_comm,(C v).frontier_exact]
  apply congrArg Set.range
  funext a
  obtain ⟨a,owned⟩ := a
  subst v
  rfl

private theorem same_complementRange {a b : Plane} (L R : Path a b) {rim cap : Set Plane}
    (first : rim = range L ∪ cap) (second : rim = range R ∪ cap)
    (firstTouch : range L ∩ cap ⊆ {a,b}) (secondTouch : range R ∩ cap ⊆ {a,b}) :
    range L = range R := by
  have endpoints (P : Path a b) : ({a,b} : Set Plane) ⊆ range P := by
    rintro x (rfl | rfl)
    · exact P.source_mem_range
    · exact P.target_mem_range
  refine Subset.antisymm ?_ ?_
  · intro x inLeft
    have touch : x ∈ range R ∪ cap := second ▸ first.symm.subset (Or.inl inLeft)
    exact touch.elim id (fun hit => endpoints R (firstTouch ⟨inLeft,hit⟩))
  · intro x inRight
    have touch : x ∈ range L ∪ cap := first ▸ second.symm.subset (Or.inl inRight)
    exact touch.elim id (fun hit => endpoints L (secondTouch ⟨inRight,hit⟩))

private theorem tip_read {e : E} (side high : Bool) :
    (S e).capArc side (orientedTime high 0) = (S e).stripTip side high ∧
    (S e).capArc side (orientedTime high 1) = (S e).stripTip side (!high) := by
  exact ⟨(S e).originalCapPath side high |>.source,(S e).originalCapPath side high |>.target⟩

private theorem ofFnHead_zero {J : Type*} {n : ℕ} (f : Fin n → J) (atZero : Fin n) (read : atZero.val = 0) :
    (List.ofFn f).head? = some (f atZero) := by
  have pos : 0 < n := Nat.zero_lt_of_lt atZero.isLt
  simp only [List.head?_eq_getElem?,List.getElem?_ofFn,dite_eq_left pos]
  exact congrArg (some ∘ f) (Fin.ext read.symm)

/-- If the parent path enters the original tail cap in its
measured direction, the actual oriented branch has precisely the
printed successor of the head, cut immediately after the mate. -/
theorem OriginalRibbonBranch.child_successor_at_measuredTail
    [DecidableEq E] [Finite E] (original : RotationRows G)
    (rows : ∀ v, NumberedRimCapMeasure (C v).chart (outgoingRibbonCap S v))
    (e : E) (side : Bool) (child : List (Dart E))
    (sameSign : planeSign (C (G.dartPair (e,!side)).1).chart =
      planeSign (C (G.dartPair (e,side)).1).chart)
    (headOrder : original.row (G.dartPair (e,!side)).1 ~r
      List.ofFn (fun i => ((rows (G.dartPair (e,!side)).1).label i).val))
    (nonloop : G.src e ≠ G.dst e)
    (trace : D.support ∩ (S e).closedStrip = range (edgeCorePath C e))
    (B : OriginalRibbonBranch C S (e,side) child)
    (startRead : B.start = (S e).stripTip side ((rows (G.dartPair (e,side)).1).reverseCap ⟨(e,side),rfl⟩))
    (finishRead : B.finish = (S e).stripTip side (!((rows (G.dartPair (e,side)).1).reverseCap ⟨(e,side),rfl⟩))) :
    ((e,!side) :: child).formPerm = (original.row (G.dartPair (e,side)).2).formPerm := by
  let w := (G.dartPair (e,!side)).1
  let back : Outgoing (G := G) w := ⟨(e,!side),rfl⟩
  let upper := (rows (G.dartPair (e,side)).1).reverseCap ⟨(e,side),rfl⟩
  let point (a : Outgoing (G := G) w) := originalDartCutPoint C a.val
  let _ : Nonempty (Outgoing (G := G) w) := ⟨back⟩
  obtain ⟨head,atStart,bits,roll⟩ := (rows w).exists_recut_first_ordered back
  let first : Fin (Nat.card (Outgoing (G := G) w)) := ⟨0,Nat.card_pos⟩
  have firstName : head.label first = back := Option.some.inj ((ofFnHead_zero head.label first rfl).symm.trans atStart)
  have readPoint (a : Outgoing (G := G) w) : outgoingRibbonCap S w a half = point a :=
    (S a.val.1).capArc_half a.val.2
  have readCap : outgoingRibbonCap S w (head.label first) = (S e).capArc (!side) := by
    rw [firstName]
    rfl
  have capSimple : Function.Injective (outgoingRibbonCap S w (head.label first)) :=
    readCap.symm ▸ (S e).capArc_injective (!side)
  obtain ⟨other,A,headRead,pathRead⟩ := head.exists_orderedRestAtFirst first rfl point D.support readPoint
    (portFrontier_eq_originalCuts C w) capSimple
  have headBit : head.reverseCap (head.label first) = !upper := by
    rw [firstName,bits]
    exact measuredCap_reverses_at_mate_of_sameSign S rows e side sameSign
  have firstTip : outgoingRibbonCap S w (head.label first) (orientedTime (head.reverseCap (head.label first)) 1) =
      (S e).stripTip (!side) upper := by
    rw [readCap,headBit,(tip_read C S (!side) (!upper)).2,Bool.not_not]
  have lastTip : outgoingRibbonCap S w (head.label first) (orientedTime (head.reverseCap (head.label first)) 0) =
      (S e).stripTip (!side) (!upper) := by
    rw [readCap,headBit,(tip_read C S (!side) (!upper)).1]
  let bodyArc : OrderedRedexBoundaryArc D.support (point ∘ other.get)
      ((S e).stripTip (!side) upper) ((S e).stripTip (!side) (!upper)) :=
    ⟨A.path.cast firstTip.symm lastTip.symm,A.simple,A.time,A.inside,A.order,A.atPort,A.exactPorts⟩
  have cutRange : range (head.splitAtCap first).first = range ((S e).capArc (!side)) :=
    (head.splitAtCap_first_range first capSimple).trans (congrArg (fun f : C(I,Plane) => range f) readCap)
  have rimAtHead : frontier (C w).disk = range bodyArc.path ∪ range ((S e).capArc (!side)) := by
    change frontier (C w).disk = range A.path ∪ _
    rw [pathRead,← cutRange]
    exact (head.splitAtCap first).rim
  have headSeam : range bodyArc.path ∩ range ((S e).capArc (!side)) ⊆
      {(S e).stripTip (!side) upper,(S e).stripTip (!side) (!upper)} := by
    change range A.path ∩ range ((S e).capArc (!side)) ⊆ _
    rw [pathRead,← cutRange,← firstTip,← lastTip]
    exact (head.splitAtCap first).meets.trans (by rw [Set.pair_comm])
  have shape : homeomorphicClosedDisk B.chart = (S e).closedStrip ∪ (C w).disk := by
    change homeomorphicClosedDisk B.chart = (S e).closedStrip ∪ (C (G.dartPair (e,!side)).1).disk
    rw [dartMate_at_head (G := G) e side]
    exact B.region
  obtain ⟨A',rimNew,contactsNew⟩ := (S e).exists_originalOrderedHeadArc side upper nonloop bodyArc
    rimAtHead headSeam trace B.chart shape
  let expect := other.map Subtype.val
  have sameLength : expect.length = other.length := List.length_map Subtype.val
  let age (i : Fin expect.length) : Fin other.length := i.cast sameLength
  have readName (i : Fin expect.length) : originalDartCutPoint C (expect.get i) = point (other.get (age i)) := by
    change originalDartCutPoint C ((other.map Subtype.val)[i.val]) = _
    rw [List.getElem_map]
    rfl
  have ageStrict : StrictMono age := fun _ _ h => h
  have ageSurj : Function.Surjective age := (finCongr sameLength).surjective
  let compared : OrderedRedexBoundaryArc D.support (originalDartCutPoint C ∘ expect.get) B.start B.finish :=
    ⟨A'.path.cast startRead finishRead,A'.simple,A'.time ∘ age,fun i => A'.inside (age i),A'.order.comp ageStrict,
      fun i => (A'.atPort (age i)).trans (readName i).symm,by
        change range A'.path ∩ D.support = range (originalDartCutPoint C ∘ expect.get)
        rw [A'.exactPorts,← show (point ∘ other.get) ∘ age = originalDartCutPoint C ∘ expect.get from
          funext fun i => (readName i).symm]
        exact (Function.Surjective.range_comp ageSurj (point ∘ other.get)).symm⟩
  have orderedRim : frontier (homeomorphicClosedDisk B.chart) = range compared.path ∪ range ((S e).capArc side) :=
    rimNew
  have orderedSeam : range compared.path ∩ range ((S e).capArc side) ⊆ {B.start,B.finish} := by
    change range A'.path ∩ range ((S e).capArc side) ⊆ {B.start,B.finish}
    rw [startRead,finishRead]
    exact contactsNew
  have sameArc := same_complementRange B.arc.path compared.path B.rim orderedRim B.contacts.subset orderedSeam
  have equal : child = expect := OrderedRedexBoundaryArc.sameRange_names_eq
    (name := ⟨originalDartCutPoint C,originalDartCutPoint_injective C⟩) B.arc compared sameArc
  have turned : List.ofFn (rows w).label ~r List.ofFn head.label := ⟨_,roll.symm⟩
  have printed : original.row w ~r (e,!side) :: child := by
    have transported := turned.map Subtype.val
    rw [headRead,List.map_cons,firstName] at transported
    change ((List.ofFn (rows w).label).map Subtype.val) ~r (e,!side) :: expect at transported
    rw [← equal] at transported
    exact headOrder.trans (by simpa only [List.map_ofFn,Function.comp_def] using transported)
  rw [← dartMate_at_head (G := G) e side]
  exact (List.formPerm_eq_of_isRotated (original.nodup w) printed).symm

end PlanarHom.MultiGraph.PlaneDrawing
