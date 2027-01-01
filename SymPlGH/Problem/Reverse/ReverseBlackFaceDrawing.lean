module

public import SymPlGH.Problem.Ordered.OrderedBlackFaceCollars
public import SymPlGH.Problem.Black.BlackCollarVisitOrder
public import SymPlGH.Problem.Reverse.ReverseFaceAssemblyDrawing

/-!
# All face fans on the original ordered wall

Each rim port is the actual tip of the lead at its original black
corner. The single drawing uses all those tips and retains every
original vertex, including all specified outer ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing

open SymPlGH SymPlGH.ProjectingSpider
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open Set unitInterval Function

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
    [DecidableEq (Dart E)] {R : RotationRows G}

local notation "face" => R.rotation * reversePerm E

/-- The old arrival vertex at each numbered physical visit. -/
def reverseBlackFaceArrival (black : Dart E → Bool) [DisplacedBlackOrbitRoots (R.rotation * reversePerm E) black]
    (stable : ∀ a, black ((R.rotation * reversePerm E) a) = black a)
    (v : DisplacedBlackVisit face black) : V :=
  (G.dartPair ((reversePerm E) (displacedBlackVisitRead face black stable v).val)).1

/-- The specified ordered ports are the same original row sites. -/
def reverseBlackFacePorts {n : ℕ} {O : Type} (k : O → ℕ) (ports : Fin n ↪ V) :
    Fin n ↪ ReverseFaceVertex (V := V) k :=
  (ports.trans Function.Embedding.inl).trans Function.Embedding.inl

omit [Fintype V] in
/-- Place exactly the ordered fan and equality sleeves on the supplied
displaced contours and the original corner paths. -/
theorem exists_reverseBlackFaceDrawing_fromDisplacedDiscs
    (D : PlaneDrawing G) (black : Dart E → Bool) [DisplacedBlackOrbitRoots face black]
    (stable : ∀ a, black (face a) = black a)
    (A : PlaneDrawing (permutationArrows (alternatingBoundaryStep face)))
    (access : ∀ a, Path (D.point (G.dartPair ((reversePerm E) a)).1) (A.curve (a,true) PlaneDrawing.half))
    (H : DisplacedBlackOrbit face black → Plane ≃ₜ Plane)
    (off : Disjoint A.support D.support)
    (separate : Pairwise (fun a b => Disjoint (access a '' Ioc (0 : I) 1) (access b '' Ioc (0 : I) 1)))
    (disks : Pairwise (fun o p => Disjoint (homeomorphicClosedDisk (H o)) (homeomorphicClosedDisk (H p))))
    (diskOff : ∀ o, Disjoint (homeomorphicClosedDisk (H o)) D.support)
    (leadOff : ∀ a (t : I), t < 1 → ∀ o, access a t ∉ homeomorphicClosedDisk (H o))
    (clear : ∀ a t, Inside t → access a t ∉ D.support)
    (simple : ∀ a, Function.Injective (access a))
    (clock : ∀ (a : Dart E) (dark : black a = true),
      ∃ (f : ℝ → Plane) (time : Fin (minimalPeriod face a) → ℝ),
        ContinuousOn f unitInterval ∧ f 0 = f 1 ∧ InjOn f (Ico 0 1) ∧
        f '' unitInterval = H (displacedBlackOrbitAt face black a dark) '' Metric.sphere (0 : Plane) 1 ∧
        StrictMono time ∧ (∀ i, time i ∈ Ioo 0 1) ∧
        ∀ i : Fin (minimalPeriod face a), f (time i) = access ((face^[i.val]) a) 1) :
    let k := displacedBlackVisitTail face black
    let arrive := reverseBlackFaceArrival (R := R) black stable
    let visit := displacedBlackVisitRead face black stable
    ∃ out : PlaneDrawing (reverseFaceAssemblyGraph k arrive),
      (∀ v, out.point (.inl (.inl v)) = D.point v) ∧
      (∀ a, out.point (.inl (.inr a)) = A.curve ((visit a).val,true) PlaneDrawing.half) ∧
      (∀ a, out.point (.inr (.inl a)) = access (visit a).val PlaneDrawing.half) ∧
      (∀ a b, range (out.curve (.inl (a,b))) ⊆ range (access (visit a).val)) ∧
      (∀ a, out.point (.inl (.inr a)) ∈ frontier (homeomorphicClosedDisk (H a.1))) ∧
      (∀ o c, out.point (.inr (.inr ⟨o,c⟩)) ∈ interior (homeomorphicClosedDisk (H o))) ∧
      ∀ o c j t, Inside t → out.curve (.inr (⟨o,c⟩,j)) t ∈ interior (homeomorphicClosedDisk (H o)) := by
  classical
  intro k arrive visit
  let old : V ↪ Plane := ⟨D.point,D.point_injective⟩
  let rim (a : DisplacedBlackVisit face black) := A.curve ((visit a).val,true) PlaneDrawing.half
  let lead (a : DisplacedBlackVisit face black) : Path (old (arrive a)) (rim a) := access (visit a).val
  have touch (o : DisplacedBlackOrbit face black) :
      ∃ draw : PlaneDrawing (reverseFaceFanGraph (k o)),
        (∀ i, draw.point (.inl i) = rim ⟨o,i⟩) ∧
        (∀ i, rim ⟨o,i⟩ ∈ frontier (homeomorphicClosedDisk (H o))) ∧
        (∀ c, draw.point (.inr c) ∈ interior (homeomorphicClosedDisk (H o))) ∧
        ∀ e t, Inside t → draw.curve e t ∈ interior (homeomorphicClosedDisk (H o)) := by
    let a := displacedBlackOrbitRep face black o
    obtain ⟨f,time,continuous,closed,injective,boundary,monotone,inside,tip⟩ :=
      clock a (displacedBlackOrbitRep_dark face black o)
    rw [displacedBlackOrbitRep_at face black o,← homeomorphicClosedDisk_frontier_eq] at boundary
    let idx : Fin (k o+1) ≃ Fin (Function.minimalPeriod face a) :=
      finCongr (displacedBlackVisitTail_succ face black o)
    have read (i : Fin (k o+1)) : f (time (idx i)) = rim ⟨o,i⟩ :=
      (tip (idx i)).trans (lead ⟨o,i⟩).target
    obtain ⟨draw,mark,_,privateIn,curveIn⟩ := exists_reverseFaceFanDrawing_atLoop (H o) f
      continuous closed injective boundary (time ∘ idx) (fun i j less => monotone less)
      (fun i => inside (idx i))
    refine ⟨draw,fun i => (mark i).trans (read i),?_,privateIn,curveIn⟩
    intro i
    rw [← read i,← boundary]
    exact mem_image_of_mem f (Ioo_subset_Icc_self (inside (idx i)))
  choose fan mark onRim privateIn curvesIn using touch
  have avoidOld (a : DisplacedBlackVisit face black) (t : I) (positive : 0 < (t : ℝ)) :
      lead a t ∉ range old := by
    intro hit
    have oldPoint : lead a t ∈ D.support := Or.inl hit
    by_cases last : t = 1
    · subst t
      have atRim : lead a 1 ∈ A.support :=
        Or.inr (mem_iUnion.mpr ⟨((visit a).val,true),⟨PlaneDrawing.half,(lead a).target.symm⟩⟩)
      exact Set.disjoint_left.mp off atRim oldPoint
    · exact clear (visit a).val t (PlaneDrawing.inside_of_ne_endpoints
        (fun first => positive.ne' (congrArg Subtype.val first)) last) oldPoint
  have avoidEach : Pairwise fun a b : DisplacedBlackVisit face black =>
      Disjoint (lead a '' Ioc (0 : I) 1) (lead b '' Ioc (0 : I) 1) := by
    intro a b different
    exact separate (fun same => different ((displacedBlackVisitRead_bijective face black stable).1 (Subtype.ext same)))
  obtain ⟨draw,old_read,rimRead,midRead,leadRead,insideRead,curveRead⟩ :=
    exists_reverseFaceAssemblyDrawing k arrive old rim lead avoidOld (fun a => simple (visit a).val)
      avoidEach H disks (fun a => onRim a.1 a.2) (fun o =>
        (diskOff o).symm.mono_left (fun _ h => Or.inl h))
      (fun a => leadOff (visit a).val) fan mark privateIn curvesIn
  refine ⟨draw,old_read,rimRead,midRead,leadRead,?_,?_,?_⟩
  · intro a
    rw [rimRead]
    exact onRim a.1 a.2
  · intro o c
    rw [insideRead]
    exact privateIn o c
  · intro o c j t live
    rw [curveRead]
    exact curvesIn o (c,j) t live

variable (M : MeasuredPlaneDrawing R) {n : ℕ} {ports : Fin n ↪ V}
    (ordered : OrderedPortDrawing G ports) (oldDrawing : ordered.drawing = M.drawing)
    (black : Dart E → Bool) [DisplacedBlackOrbitRoots (R.rotation * reversePerm E) black]
    (stable : ∀ a, black ((R.rotation * reversePerm E) a) = black a)

end SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
