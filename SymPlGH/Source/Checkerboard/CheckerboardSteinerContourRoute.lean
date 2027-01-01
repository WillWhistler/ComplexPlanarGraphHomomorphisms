module

public import SymPlGH.Source.Checkerboard.CheckerboardSteinerContourNoRepeat
public import SymPlGH.Source.Checkerboard.CheckerboardForestLocalTurn
public import SymPlGH.Source.FiniteIntervalCuts
public import SymPlGH.Source.NamedForestOrderedPath

/-!
# The literal route of a contour segment through its live tree

The selected crossing indices divide one marked contour gap into
original local turns. Successive turns meet at the two opposite
flags of an original tree edge. The route lists no edge twice.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation

variable {source : MapCode}

/-- One path of original local turns, with the literal port
at each side of every crossed physical edge. -/
structure CheckerboardContourRoute (well : source.WellFormed) (p : Perm (Fin source.dartCount))
    (used : Set source.CanonicalEdgeDart) (ports : Set (Fin source.dartCount)) (start finish : Fin source.dartCount) where
  count : ℕ
  incoming : Fin (count+1) → Fin source.dartCount
  outgoing : Fin (count+1) → Fin source.dartCount
  first : incoming 0 = start
  last : outgoing (Fin.last count) = finish
  turns : ∀ i, FirstReturnSegment p ports (incoming i) (outgoing i)
  crosses : ∀ i : Fin count, incoming i.succ = source.pairing (outgoing i.castSucc)
  uses : ∀ i : Fin count, source.checkerboardEdgeName well (outgoing i.castSucc) ∈ used
  distinct : Function.Injective (fun i : Fin count => source.checkerboardEdgeName well (outgoing i.castSucc))

namespace CheckerboardContourRoute

variable {well : source.WellFormed} {p : Perm (Fin source.dartCount)}
variable {used : Set source.CanonicalEdgeDart} {ports : Set (Fin source.dartCount)}
variable {start finish : Fin source.dartCount}
variable (route : CheckerboardContourRoute well p used ports start finish)

/-- Each pair of local turn flags has the same original vertex. -/
theorem local_orbit (i : Fin (route.count+1)) :
    (⟦route.outgoing i⟧ : OrbitQuotient p) = ⟦route.incoming i⟧ := by
  obtain ⟨power,_,read,_⟩ := route.turns i
  have same : p.SameCycle (route.incoming i) (route.outgoing i) := ⟨(power : ℤ),by simpa only [zpow_natCast] using read⟩
  exact (Quotient.sound same).symm

/-- The literal route meets each original tree vertex at most
once, including when a turn has no forest edge on either side. -/
theorem orbit_injective
    (forest : NamedEdgeForest (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p) used) :
    Function.Injective (fun i : Fin (route.count+1) => (⟦route.incoming i⟧ : OrbitQuotient p)) := by
  apply forest.vertices_injective_of_trail _ (fun i => source.checkerboardEdgeName well (route.outgoing i.castSucc))
    route.uses route.distinct
  intro i
  have ends := source.checkerboardEdgeName_ends p well (route.outgoing i.castSucc)
  have start := route.local_orbit i.castSucc
  rw [CheckerboardEdgeEnds,start,← route.crosses i] at ends
  exact ends

end CheckerboardContourRoute

/-- An exact marked first-return segment through a Steiner forest
gives an ordered route of kept physical occurrences with no repeat. -/
theorem checkerboardSteinerContour_exists_route {D : Type*}
    (well : source.WellFormed) (p : Perm (Fin source.dartCount)) (full : Set source.CanonicalEdgeDart)
    (origin : D → Fin source.dartCount)
    (forest : NamedEdgeForest (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p) full)
    (connects : ∀ a b, NamedEdgeConnected (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p)
      full ⟦origin a⟧ ⟦origin b⟧)
    (fresh : ∀ d, source.checkerboardEdgeName well (origin d) ∉ full) (start finish : D)
    (walk :
      let used := namedSteinerEdges (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p)
        full (Set.range (fun i => (⟦origin i⟧ : OrbitQuotient p)))
      FirstReturnSegment (p * checkerboardForestDartSwap well used) (Set.range origin) (origin start) (origin finish)) :
    let used := namedSteinerEdges (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p)
      full (Set.range (fun i => (⟦origin i⟧ : OrbitQuotient p)))
    Nonempty (CheckerboardContourRoute well p used
      ({a | source.checkerboardEdgeName well a ∈ used} ∪ Set.range origin) (origin start) (origin finish)) := by
  let used := namedSteinerEdges (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p)
    full (Set.range (fun i => (⟦origin i⟧ : OrbitQuotient p)))
  let swap := checkerboardForestDartSwap well used
  let q := p * swap
  obtain ⟨length,positive,endAt,avoids⟩ := walk
  let addr (n : ℕ) := (q ^ n) (origin start)
  let selected : Set ℕ := {n | n < length ∧ source.checkerboardEdgeName well (addr n) ∈ used}
  have usedSubset : used ⊆ full := namedSteinerEdges_subset _ _ _ _
  have skip (n : ℕ) (pos : 0 < n) (early : n < length) (point : D) : addr n ≠ origin point :=
    fun seen => avoids n pos early ⟨point,seen.symm⟩
  have inside : ∀ n ∈ selected, 0 < n ∧ n < length := by
    intro n crosses
    refine ⟨?_,crosses.1⟩
    by_contra! zero
    have first : n = 0 := by omega
    have atFirst : addr n = origin start := by rw [first]; rfl
    have occupied := usedSubset crosses.2
    rw [atFirst] at occupied
    exact fresh start occupied
  obtain ⟨count,cut,increasing,first,last,allCuts,gaps⟩ :=
    exists_finiteIntervalCuts length positive selected inside
  refine ⟨{
    count := count
    incoming := fun i => swap (addr (cut i.castSucc))
    outgoing := fun i => addr (cut i.succ)
    first := ?_
    last := ?_
    turns := ?_
    crosses := ?_
    uses := ?_
    distinct := ?_ }⟩
  · have firstAddr : addr (cut (0 : Fin (count+1)).castSucc) = origin start := by
      change addr (cut 0) = _
      rw [first]; rfl
    change swap (addr (cut (0 : Fin (count+1)).castSucc)) = origin start
    rw [firstAddr,checkerboardForestDartSwap_apply,ite_eq_right (fun member => fresh start (usedSubset member))]
  · have finalIndex : (Fin.last count).succ = Fin.last (count+1) := rfl
    change addr (cut (Fin.last count).succ) = origin finish
    rw [finalIndex,last]
    exact endAt
  · intro i
    have endLe : cut i.succ ≤ length := (increasing.monotone (Fin.le_last i.succ)).trans (le_of_eq last)
    have between (n : ℕ) (low : cut i.castSucc < n) (high : n < cut i.succ) :
        source.checkerboardEdgeName well (addr n) ∉ used :=
      fun occurs => gaps i n low high ⟨high.trans_le endLe,occurs⟩
    exact checkerboardForestContour_localSegment well p used origin start length (cut i.castSucc) (cut i.succ)
      (increasing Fin.castSucc_lt_succ) endLe skip between
  · intro i
    have same : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
    have picked : cut i.castSucc.succ ∈ selected := (allCuts _).mpr ⟨i,rfl⟩
    change swap (addr (cut i.succ.castSucc)) = source.pairing (addr (cut i.castSucc.succ))
    rw [same,checkerboardForestDartSwap_apply,ite_eq_left picked.2]
  · intro i
    exact ((allCuts _).mpr ⟨i,rfl⟩).2
  · intro i j same
    have noRepeat := checkerboardSteinerContour_crossing_injective well p full origin forest connects fresh start length skip
    have atI : cut i.castSucc.succ ∈ selected := (allCuts _).mpr ⟨i,rfl⟩
    have atJ : cut j.castSucc.succ ∈ selected := (allCuts _).mpr ⟨j,rfl⟩
    have sameCuts := increasing.injective (noRepeat atI atJ same)
    exact Fin.ext (Nat.succ.inj (congrArg Fin.val sameCuts))

end SymPlGH.Source.MapCode
