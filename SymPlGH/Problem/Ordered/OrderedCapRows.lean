module

public import SymPlGH.Problem.RoundRimArcCoordinates
public import SymPlGH.Problem.RoundRimPieceComparison
/-!
# Read the shared cap order as consecutive vertex rim pieces

Once the measured starts have the given common order, disjointness
forces each cap to end before the next starts. The resulting row is
the alternating list of literal starts and ends.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval RibbonDrawing

/-- The piece between the two named cuts of one cap. -/
def orderedCapPiece (m : ℕ) : Fin m ↪ Fin (m*2+1) where
  toFun k := ⟨2*k.val+1,by have := k.isLt; omega⟩
  inj' := by
    intro a b same
    apply Fin.ext
    have read := congrArg Fin.val same
    change 2*a.val+1 = 2*b.val+1 at read
    omega

private def alternatingEndpoints {m : ℕ} (first last : Fin m → I) : Fin (m*2) → I :=
  fun i => let address := (finProdFinEquiv (m := m) (n := 2)).symm i
    if address.2 = 0 then first address.1 else last address.1

private theorem alternatingEndpoints_read {m : ℕ} (first last : Fin m → I)
    (j : Fin m) (k : Fin 2) :
    alternatingEndpoints first last (finProdFinEquiv (j,k)) =
      if k = 0 then first j else last j := by
  rw [alternatingEndpoints,Equiv.symm_apply_apply]

private theorem alternatingEndpoints_strict {m : ℕ} (first last : Fin m → I)
    (one : ∀ j, first j < last j) (successive : ∀ {a b}, a < b → last a < first b) :
    StrictMono (alternatingEndpoints first last) := by
  intro i j before
  obtain ⟨⟨a,sideA⟩,rfl⟩ := (finProdFinEquiv (m := m) (n := 2)).surjective i
  obtain ⟨⟨b,sideB⟩,rfl⟩ := (finProdFinEquiv (m := m) (n := 2)).surjective j
  rw [alternatingEndpoints_read,alternatingEndpoints_read]
  have addressOrder : sideA.val + 2*a.val < sideB.val + 2*b.val := before
  by_cases different : a < b
  · have atMost : (if sideA = 0 then first a else last a) ≤ last a := by
      split
      · exact (one a).le
      · rfl
    have atLeast : first b ≤ (if sideB = 0 then first b else last b) := by
      split
      · rfl
      · exact (one b).le
    exact atMost.trans_lt ((successive different).trans_le atLeast)
  · have same : a = b := Fin.ext (by
      have aAbove : b.val ≤ a.val := le_of_not_gt different
      have := sideA.isLt
      have := sideB.isLt
      omega)
    subst b
    have aFirst : sideA = 0 := Fin.ext (by have := sideB.isLt; omega)
    have bLast : sideB ≠ 0 := by
      intro zero
      have h := congrArg Fin.val zero
      change sideB.val = 0 at h
      omega
    rw [ite_eq_left aFirst,ite_eq_right bLast]
    exact one a

/-- Disjoint oriented caps whose starts are in the named order give
actual consecutive numbered pieces with the same paired endpoint labels. -/
theorem exists_roundRimCutDrawing_of_orderedCaps (H : Plane ≃ₜ Plane) (base : Circle)
    {m : ℕ} (cap : Fin m → C(I,Plane)) (first last : Fin m → I)
    (firstOrdered : StrictMono first) (capOrdered : ∀ j, first j < last j)
    (firstInside : ∀ j, Inside (first j)) (lastInside : ∀ j, Inside (last j))
    (simple : ∀ j, Function.Injective (cap j))
    (onRim : ∀ j t, cap j t ∈ frontier (homeomorphicClosedDisk H))
    (offBase : ∀ j t, cap j t ≠ roundRimTraversal H base 0)
    (apart : Pairwise fun j k => Disjoint (range (cap j)) (range (cap k)))
    (firstRead : ∀ j, cap j 0 = roundRimTraversal H base (first j))
    (lastRead : ∀ j, cap j 1 = roundRimTraversal H base (last j)) :
    ∃ (time : Fin (m*2) → I) (increasing : StrictMono time) (inside : ∀ i, Inside (time i)),
      ∀ j, cap j 0 = (roundRimCutDrawing H base time increasing inside).curve ⟨(),orderedCapPiece m j⟩ 0 ∧
        cap j 1 = (roundRimCutDrawing H base time increasing inside).curve ⟨(),orderedCapPiece m j⟩ 1 := by
  have successive {j k : Fin m} (before : j < k) : last j < first k := by
    by_contra! overlap
    obtain ⟨speed,_,_,read⟩ := exists_roundRimArc_speed H base (cap j) (simple j) (onRim j)
      (offBase j) (capOrdered j) (firstRead j) (lastRead j)
    obtain ⟨r,atFirst⟩ := middleParameter_surjective_Icc (first j) (last j) (capOrdered j)
      (firstOrdered before).le overlap
    obtain ⟨t,speedAt⟩ := speed.surjective r
    have conflict : cap j t = cap k 0 := by
      rw [read t,speedAt,atFirst,firstRead k]
    exact disjoint_left.mp (apart before.ne) (mem_range_self t) (conflict.symm ▸ mem_range_self 0)
  let time := alternatingEndpoints first last
  have increasing : StrictMono time := alternatingEndpoints_strict first last capOrdered successive
  have inside (i : Fin (m*2)) : Inside (time i) := by
    obtain ⟨⟨j,k⟩,rfl⟩ := (finProdFinEquiv (m := m) (n := 2)).surjective i
    change Inside (alternatingEndpoints first last (finProdFinEquiv (j,k)))
    rw [alternatingEndpoints_read]
    split
    · exact firstInside j
    · exact lastInside j
  refine ⟨time,increasing,inside,?_⟩
  intro j
  let C := OrderedEdgeCuts.ofSortedTimes (fun _ : Unit => m*2) (fun _ => time) (fun _ => increasing) (fun _ => inside)
  let k : Fin (C.count ()+1) := orderedCapPiece m j
  let left : Fin (C.count ()) := finProdFinEquiv (j,0)
  let right : Fin (C.count ()) := finProdFinEquiv (j,1)
  have addressLeft : k.castSucc = C.cutIndex ⟨(),left⟩ := by
    apply Fin.ext
    change 2*j.val+1 = ((0 : Fin 2).val + 2*j.val)+1
    omega
  have addressRight : k.succ = C.cutIndex ⟨(),right⟩ := by
    apply Fin.ext
    change (2*j.val+1)+1 = ((1 : Fin 2).val + 2*j.val)+1
    omega
  have clockLeft : C.time () k.castSucc = first j := by
    rw [addressLeft,OrderedEdgeCuts.ofSortedTimes_cutTime]
    change alternatingEndpoints first last (finProdFinEquiv (j,0)) = first j
    rw [alternatingEndpoints_read,ite_eq_left rfl]
  have clockRight : C.time () k.succ = last j := by
    rw [addressRight,OrderedEdgeCuts.ofSortedTimes_cutTime]
    change alternatingEndpoints first last (finProdFinEquiv (j,1)) = last j
    rw [alternatingEndpoints_read,ite_eq_right (one_ne_zero : (1 : Fin 2) ≠ 0)]
  constructor
  · change cap j 0 = roundRimTraversal H base (C.parameter ⟨(),k⟩ 0)
    rw [OrderedEdgeCuts.parameter, middleParameter_zero,clockLeft,firstRead]
  · change cap j 1 = roundRimTraversal H base (C.parameter ⟨(),k⟩ 1)
    rw [OrderedEdgeCuts.parameter, middleParameter_one,clockRight,lastRead]

end PlanarHom.MultiGraph
