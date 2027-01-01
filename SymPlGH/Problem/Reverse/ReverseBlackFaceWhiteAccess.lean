module

public import SymPlGH.Problem.DisplacedFaceExteriorDiscs
public import SymPlGH.Problem.Reverse.ReverseBlackFaceDrawing

/-!
# The original white corners on the placed reverse face graph

The paid black fans and their equality sleeves leave the chosen
white disk and the positive parts of its original leads accessible.
The cyclic marks come from the same face clock used to place the fans.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing

open SymPlGH.ProjectingSpider PlanarHom MultiGraph Kasteleyn PlanarityLRRealization
open Set unitInterval Function Equiv.Perm
open scoped Classical

set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
    [DecidableEq (Dart E)] {R : RotationRows G}

local notation "face" => R.rotation * reversePerm E
local notation "steps" => alternatingBoundaryStep face

omit [Fintype V] [Fintype E] in
private theorem face_iterateColour (black : Dart E → Bool) (stable : ∀ a, black (face a) = black a)
    (a : Dart E) (i : ℕ) : black ((face^[i]) a) = black a := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply',stable,ih]

omit [Fintype V] in
private theorem same_displacedFace_colour (black : Dart E → Bool) (stable : ∀ a, black (face a) = black a)
    {a b : Dart E} (same : (Quotient.mk (SameCycle.setoid steps) (a,true) : PermutationOrbit steps) =
      Quotient.mk _ (b,true)) : black a = black b := by
  have orbit := (sameCycle_displacedCorner_iff face a b).mp (Quotient.exact same)
  obtain ⟨i,atB⟩ := orbit.exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow] at atB
  exact (face_iterateColour black stable a i).symm.trans (congrArg black atB)

variable (M : MeasuredPlaneDrawing R) (black : Dart E → Bool)
    [DisplacedBlackOrbitRoots (R.rotation * reversePerm E) black]
    (stable : ∀ a, black ((R.rotation * reversePerm E) a) = black a)

/-- On the actual compiled face graph, a single closed disk and its
ordered radial accesses retain the nominated white orbit. -/
theorem exists_reverseBlackFaceDrawing_withWhiteAccess
    (d : PolygonalDrawing G) (same : d.drawing = M.drawing) (forward : ∀ v, (M.row v).Forward)
    (connected : IsPreconnected M.drawing.support) (root : Dart E) (white : black root = false) :
    let k := displacedBlackVisitTail face black
    let arrive := reverseBlackFaceArrival (R := R) black stable
    let vertex (i : Fin (minimalPeriod face root)) := (G.dartPair (reversePerm E ((face^[i.val]) root))).1
    ∃ (out : PlaneDrawing (reverseFaceAssemblyGraph k arrive))
      (W : Plane ≃ₜ Plane) (f : ℝ → Plane) (time : Fin (minimalPeriod face root) → ℝ),
      Disjoint (homeomorphicClosedDisk W) out.support ∧
      ContinuousOn f unitInterval ∧ f 0 = f 1 ∧ InjOn f (Ico 0 1) ∧
      f '' unitInterval = W '' Metric.sphere (0 : Plane) 1 ∧
      StrictMono time ∧ (∀ i, time i ∈ Ioo 0 1) ∧
      ∃ lead : ∀ i, Path (out.point (.inl (.inl (vertex i)))) (f (time i)),
        (∀ i (t : I), 0 < (t : ℝ) → lead i t ∉ out.support) ∧
        (∀ i t, t < 1 → lead i t ∉ homeomorphicClosedDisk W) ∧
        (∀ i, Function.Injective (lead i)) ∧
        Pairwise (fun i j => Disjoint (lead i '' Ioc (0 : I) 1) (lead j '' Ioc (0 : I) 1)) := by
  intro k arrive vertex
  obtain ⟨pole,safe,A,access,H,off,separate,disks,diskOff,leadOff,clear,simple,clock⟩ :=
    M.exists_displacedFaceDiscs_atCorner d same forward connected root
  let original := M.drawing.invertAbout pole safe
  let visit := displacedBlackVisitRead face black stable
  obtain ⟨out,atOld,atRim,atMid,sleeve,inRim,inDisk,inArm⟩ :=
    exists_reverseBlackFaceDrawing_fromDisplacedDiscs original black stable A access (H ∘ Subtype.val)
      off separate (fun _ _ diff => disks (fun same => diff (Subtype.ext same)))
      (fun o => diskOff o.val) (fun a t h o => leadOff a t h o.val) clear simple (fun a _ => clock a)
  let darkDisk (o : DisplacedBlackOrbit face black) := homeomorphicClosedDisk (H o.val)
  let occupied := range original.point ∪ (⋃ o, darkDisk o) ∪
    ⋃ a : DisplacedBlackVisit face black, range (access (visit a).val)
  have rimOn (a : DisplacedBlackVisit face black) : out.point (.inl (.inr a)) ∈ darkDisk a.1 :=
    (frontier_subset_closure.trans
      (homeomorphicClosedDisk_isCompact (H a.1.val)).isClosed.closure_eq.subset) (inRim a)
  have vertexIn (v : ReverseFaceVertex (V := V) k) : out.point v ∈ occupied := by
    rcases v with (v | a) | (a | ⟨o,c⟩)
    · rw [atOld]
      exact Or.inl (Or.inl (mem_range_self _))
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨a.1,rimOn a⟩))
    · rw [atMid]
      exact Or.inr (mem_iUnion.mpr ⟨a,mem_range_self _⟩)
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨o,interior_subset (inDisk o c)⟩))
  have supportIn : out.support ⊆ occupied := by
    rintro _ (⟨v,rfl⟩ | onEdge)
    · exact vertexIn v
    · obtain ⟨e,t,rfl⟩ := mem_iUnion.mp onEdge
      by_cases start : t = 0
      · rw [start,out.curve_zero]
        exact vertexIn _
      by_cases finish : t = 1
      · rw [finish,out.curve_one]
        exact vertexIn _
      rcases e with ⟨a,b⟩ | ⟨⟨o,c⟩,j⟩
      · exact Or.inr (mem_iUnion.mpr ⟨a,sleeve a b (mem_range_self _)⟩)
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨o,interior_subset (inArm o c j t
          (PlaneDrawing.inside_of_ne_endpoints start finish))⟩))
  let whiteOrbit : PermutationOrbit steps := Quotient.mk (SameCycle.setoid steps) (root,true)
  let W := H whiteOrbit
  have distinct (o : DisplacedBlackOrbit face black) : whiteOrbit ≠ o.val := by
    obtain ⟨a,dark,read⟩ := o.prop
    intro same
    exact Bool.false_ne_true (white.symm.trans ((same_displacedFace_colour black stable (same.trans read.symm)).trans
        dark))
  have whiteDiskClear : Disjoint (homeomorphicClosedDisk W) out.support := by
    apply Disjoint.mono_right supportIn
    apply Set.disjoint_left.mpr
    intro p onWhite onPaid
    rcases onPaid with (onOld | onDark) | onLead
    · exact Set.disjoint_left.mp (diskOff whiteOrbit) onWhite (Or.inl onOld)
    · obtain ⟨o,hit⟩ := mem_iUnion.mp onDark
      exact Set.disjoint_left.mp (disks (distinct o)) onWhite hit
    · obtain ⟨a,t,rfl⟩ := mem_iUnion.mp onLead
      by_cases last : t = 1
      · have atTip := (access (visit a).val).target
        rw [last,atTip,← atRim] at onWhite
        exact Set.disjoint_left.mp (disks (distinct a.1)) onWhite (rimOn a)
      · exact leadOff (visit a).val t (lt_of_le_of_ne le_top last) whiteOrbit onWhite
  obtain ⟨f,time,contour,closed,inj,rim,ordered,within,atTip⟩ := clock root
  let label (i : Fin (minimalPeriod face root)) := (face^[i.val]) root
  have notDark (i : Fin (minimalPeriod face root)) : black (label i) = false :=
    (face_iterateColour black stable root i.val).trans white
  have orderedVisits : Function.Injective label := by
    intro i j h
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp h)
  let path (i : Fin (minimalPeriod face root)) :
      Path (out.point (.inl (.inl (vertex i)))) (f (time i)) :=
    (access (label i)).cast (atOld (vertex i)) ((atTip i).trans (access (label i)).target)
  refine ⟨out,W,f,time,whiteDiskClear,contour,closed,inj,rim,ordered,within,path,?_,?_,?_,?_⟩
  · intro i t live hit
    change access (label i) t ∈ out.support at hit
    by_cases endTime : t = 1
    · rw [endTime,← atTip i] at hit
      have atRim : f (time i) ∈ homeomorphicClosedDisk W := by
        apply frontier_subset_closure.trans (homeomorphicClosedDisk_isCompact W).isClosed.closure_eq.subset
        rw [homeomorphicClosedDisk_frontier_eq,← rim]
        exact mem_image_of_mem f (Ioo_subset_Icc_self (within i))
      exact Set.disjoint_left.mp whiteDiskClear atRim hit
    have inside := PlaneDrawing.inside_of_ne_endpoints
      (fun eq => live.ne' (congrArg Subtype.val eq)) endTime
    rcases supportIn hit with (onOld | onDark) | onLead
    · exact clear (label i) t inside (Or.inl onOld)
    · obtain ⟨o,member⟩ := mem_iUnion.mp onDark
      exact leadOff (label i) t inside.2 o.val member
    · obtain ⟨a,u,same⟩ := mem_iUnion.mp onLead
      by_cases first : u = 0
      · rw [first,Path.source] at same
        exact clear (label i) t inside (Or.inl ⟨_,same⟩)
      have names : (visit a).val ≠ label i := by
        intro equal
        exact Bool.false_ne_true ((notDark i).symm.trans ((congrArg black equal).symm.trans (visit a).prop))
      exact Set.disjoint_left.mp (separate names)
        ⟨u,⟨lt_of_le_of_ne bot_le (Ne.symm first),le_top⟩,same⟩ ⟨t,⟨live,le_top⟩,rfl⟩
  · exact fun i t early => leadOff (label i) t early whiteOrbit
  · exact fun i => simple (label i)
  · exact fun _ _ diff => separate (fun same => diff (orderedVisits same))

end SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
