module

public import SymPlGH.Problem.RedexDiskGluing
public import SymPlGH.Problem.Directed.DirectedCycleJordan

/-!
# An ordered boundary after sewing two redex patches

The new boundary uses the exposed original arc of each patch.
Its two ordered groups of literal ports occur in consecutive
halves, with no additional intersection with the common tracks.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Kasteleyn Set unitInterval

/-- An exposed boundary arc, with the positions of its exact
common-track ports recorded in traversal order. -/
structure OrderedRedexBoundaryArc {n : ℕ} (common : Set Plane)
    (ports : Fin n → Plane) (p q : Plane) where
  path : Path p q
  simple : Function.Injective path
  time : Fin n → I
  inside : ∀ i, Inside (time i)
  order : StrictMono time
  atPort : ∀ i, path (time i) = ports i
  exactPorts : range path ∩ common = range ports

private def orderedBoundaryParameter {p q : Plane} (path : Path p q) (t : ℝ) : Schoenflies.Plane :=
  euclideanCoordinates (path (Set.projIcc (0 : ℝ) 1 zero_le_one t))

private theorem orderedBoundaryParameter_continuous {p q : Plane} (path : Path p q) :
    Continuous (orderedBoundaryParameter path) := by
  unfold orderedBoundaryParameter
  fun_prop

private theorem orderedBoundaryParameter_injOn {p q : Plane} (path : Path p q)
    (simple : Function.Injective path) : InjOn (orderedBoundaryParameter path) (Set.Icc 0 1) := by
  intro x xIn y yIn equal
  have h := congrArg Subtype.val (simple (euclideanCoordinates.injective equal))
  simpa only [Set.projIcc_of_mem zero_le_one xIn,Set.projIcc_of_mem zero_le_one yIn] using h

private theorem orderedBoundaryParameter_range {p q : Plane} (path : Path p q) :
    orderedBoundaryParameter path '' Set.Icc 0 1 = euclideanCoordinates '' range path := by
  ext z
  constructor
  · rintro ⟨t,_,rfl⟩
    exact ⟨_,⟨_,rfl⟩,rfl⟩
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨t,t.property,by simp [orderedBoundaryParameter,Set.projIcc_of_mem zero_le_one t.property]⟩

private theorem orderedBoundaryParameter_zero {p q : Plane} (path : Path p q) :
    orderedBoundaryParameter path 0 = euclideanCoordinates p := by
  simp [orderedBoundaryParameter]

private theorem orderedBoundaryParameter_one {p q : Plane} (path : Path p q) :
    orderedBoundaryParameter path 1 = euclideanCoordinates q := by
  simp [orderedBoundaryParameter]

/-- Close two actual ordered boundary arcs which meet only at
their corresponding endpoints. The cyclic traversal reads the
concatenation of their original named ports and retains the
parameter of every interior marked point of either arc. -/
theorem exists_orderedRedexBoundaryLoop_withHalfReads {m n : ℕ} {common : Set Plane}
    {p q : Plane} {firstPorts : Fin m → Plane} {secondPorts : Fin n → Plane}
    (left : OrderedRedexBoundaryArc common firstPorts p q)
    (right : OrderedRedexBoundaryArc common secondPorts q p)
    (meetRims : range left.path ∩ range right.path ⊆ ({p,q} : Set Plane)) :
    ∃ (loop : ℝ → Schoenflies.Plane) (time : Fin (m+n) → ℝ),
      let ports := Fin.addCases firstPorts secondPorts
      let rim := range left.path ∪ range right.path
      Schoenflies.IsLoop loop ∧ loop '' Set.Icc 0 1 = euclideanCoordinates '' rim ∧
      StrictMono time ∧ (∀ i, time i ∈ Ioo (0 : ℝ) 1 ∧ loop (time i) = euclideanCoordinates (ports i)) ∧
      rim ∩ common = range ports ∧
      (∀ t : I, loop (t.val / 2) = euclideanCoordinates (left.path t)) ∧
      (∀ t : I, loop ((1+t.val) / 2) = euclideanCoordinates (right.path t)) := by
  let A := range left.path
  let B := range right.path
  let f := orderedBoundaryParameter left.path
  let g := orderedBoundaryParameter right.path
  let loop := Schoenflies.concatenate f g
  let port : Fin (m+n) → Plane := Fin.addCases firstPorts secondPorts
  let lower (i : Fin m) := ((left.time i : I) : ℝ) / 2
  let upper (j : Fin n) := (1 + ((right.time j : I) : ℝ)) / 2
  let t : Fin (m+n) → ℝ := Fin.addCases lower upper
  have between : f 1 = g 0 := (orderedBoundaryParameter_one left.path).trans
    (orderedBoundaryParameter_zero right.path).symm
  have closes : g 1 = f 0 := (orderedBoundaryParameter_one right.path).trans
    (orderedBoundaryParameter_zero left.path).symm
  have meet : ∀ z ∈ f '' Set.Icc 0 1, z ∈ g '' Set.Icc 0 1 → z = f 0 ∨ z = f 1 := by
    intro z onLeft onRight
    rw [orderedBoundaryParameter_range left.path] at onLeft
    rw [orderedBoundaryParameter_range right.path] at onRight
    obtain ⟨x,xA,rfl⟩ := onLeft
    obtain ⟨y,yB,same⟩ := onRight
    have parts := meetRims ⟨xA,(euclideanCoordinates.injective same) ▸ yB⟩
    dsimp only [f]
    rw [orderedBoundaryParameter_zero,orderedBoundaryParameter_one]
    exact ((Set.mem_insert_iff.mp parts).imp id Set.mem_singleton_iff.mp).imp
      (congrArg euclideanCoordinates) (congrArg euclideanCoordinates)
  have simple : Schoenflies.IsLoop loop :=
    Schoenflies.IsLoop.concatenate (orderedBoundaryParameter_continuous left.path).continuousOn
      (orderedBoundaryParameter_injOn left.path left.simple)
      (orderedBoundaryParameter_continuous right.path).continuousOn
      (orderedBoundaryParameter_injOn right.path right.simple) between closes meet
  have formalImage : loop '' Set.Icc 0 1 = euclideanCoordinates '' (A ∪ B) := by
    change Schoenflies.concatenate f g '' Set.Icc 0 1 = _
    rw [Schoenflies.image_concatenate between,orderedBoundaryParameter_range left.path,
      orderedBoundaryParameter_range right.path,Set.image_union]
  have lowOpen (i : Fin m) : lower i ∈ Ioo 0 (1/2) := by
    exact ⟨by dsimp [lower]; linarith [(left.inside i).1],by dsimp [lower]; linarith [(left.inside i).2]⟩
  have highOpen (j : Fin n) : upper j ∈ Ioo (1/2) 1 := by
    exact ⟨by dsimp [upper]; linarith [(right.inside j).1],by dsimp [upper]; linarith [(right.inside j).2]⟩
  have ordered : StrictMono t := by
    intro i j
    refine Fin.addCases (motive := fun i => ∀ j, i < j → t i < t j) ?_ ?_ i j
    · intro a b
      refine Fin.addCases (motive := fun b => Fin.castAdd n a < b → t (Fin.castAdd n a) < t b) ?_ ?_ b
      · intro c earlier
        simp only [t,Fin.addCases_left,lower]
        have prior : a < c := earlier
        exact div_lt_div_of_pos_right (left.order prior) (by norm_num)
      · intro c _
        simp only [t,Fin.addCases_left,Fin.addCases_right]
        exact (lowOpen a).2.trans (highOpen c).1
    · intro a b
      refine Fin.addCases (motive := fun b => Fin.natAdd m a < b → t (Fin.natAdd m a) < t b) ?_ ?_ b
      · intro c earlier
        have impossible : m + a.val < c.val := earlier
        exact (Nat.not_lt_of_ge (c.isLt.le.trans (Nat.le_add_right m _)) impossible).elim
      · intro c earlier
        have prior : a < c := by
          have h : m + a.val < m + c.val := earlier
          omega
        simp only [t,Fin.addCases_right,upper]
        have timeOrder : (right.time a : ℝ) < (right.time c : ℝ) := right.order prior
        linarith
  have firstPoint (u : I) : loop (u.val / 2) = euclideanCoordinates (left.path u) := by
    have small : u.val / 2 ≤ 1/2 := by linarith [u.2.2]
    change Schoenflies.concatenate f g (u.val/2) = _
    rw [Schoenflies.concatenate_of_le small,show 2*(u.val/2)=u.val from by ring]
    change euclideanCoordinates (left.path (Set.projIcc 0 1 zero_le_one u.val)) = _
    rw [show Set.projIcc 0 1 zero_le_one u.val = u by ext; simp]
  have lastPoint (u : I) : loop ((1+u.val)/2) = euclideanCoordinates (right.path u) := by
    have large : (1+u.val)/2 ∈ Icc (1/2 : ℝ) 1 :=
      ⟨by linarith [u.2.1],by linarith [u.2.2]⟩
    change Schoenflies.concatenate f g ((1+u.val)/2) = _
    rw [Schoenflies.concatenate_upperHalf between large,show 2*((1+u.val)/2)-1=u.val from by ring]
    change euclideanCoordinates (right.path (Set.projIcc 0 1 zero_le_one u.val)) = _
    rw [show Set.projIcc 0 1 zero_le_one u.val = u by ext; simp]
  have reads (i : Fin (m+n)) : t i ∈ Ioo (0 : ℝ) 1 ∧ loop (t i) = euclideanCoordinates (port i) := by
    refine Fin.addCases (motive := fun i => t i ∈ Ioo (0 : ℝ) 1 ∧
      loop (t i) = euclideanCoordinates (port i)) ?_ ?_ i
    · intro j
      simp only [t,port,Fin.addCases_left]
      have here := lowOpen j
      refine ⟨⟨here.1,here.2.trans (by norm_num)⟩,?_⟩
      exact (firstPoint (left.time j)).trans (congrArg euclideanCoordinates (left.atPort j))
    · intro j
      simp only [t,port,Fin.addCases_right]
      have here := highOpen j
      refine ⟨⟨(by norm_num : (0 : ℝ) < 1/2).trans here.1,here.2⟩,?_⟩
      exact (lastPoint (right.time j)).trans (congrArg euclideanCoordinates (right.atPort j))
  refine ⟨loop,t,simple,formalImage,ordered,reads,?_,firstPoint,lastPoint⟩
  rw [union_inter_distrib_right,left.exactPorts,right.exactPorts]
  ext z
  constructor
  · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
    · exact ⟨Fin.castAdd n i,by simp⟩
    · exact ⟨Fin.natAdd m j,by simp⟩
  · rintro ⟨i,rfl⟩
    exact Fin.addCases (motive := fun i => port i ∈ range firstPorts ∪ range secondPorts)
      (fun j => Or.inl ⟨j,by simp [port]⟩) (fun j => Or.inr ⟨j,by simp [port]⟩) i

end PlanarHom.MultiGraph
