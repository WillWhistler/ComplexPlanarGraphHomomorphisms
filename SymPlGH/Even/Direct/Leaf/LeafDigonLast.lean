module

public import SymPlGH.Even.Direct.BlackLeafAt

/-!
# The digon is the whole live map

See Section 14. At a cut of tag 2, the four darts of the black
leaf petal `d`, `rot d`, `pair d` and `pair (rot d)` are closed under the rotation and the pairing when the hub has
degree two; the live map is connected, so it holds no other dart, and the cut leaves no dart
(`liveMapAt_succ_count_blackLeafDigon`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.FieldedCheckerboardCutRead

open SymPlGH.Source

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  (C : FieldedCheckerboardCutRead source well step)

/-- A cut of physical tag `2`, the black leaf petal, is no bigon. -/
theorem kind_ne_one_of_tag2 (tag : C.physicalTag = 2) : C.kind ≠ 1 := by
  intro hk
  change checkerboardPhysicalMoveKind C.kind (C.colour.faceColour C.dart) = 2 at tag
  rw [hk] at tag
  cases h : C.colour.faceColour C.dart <;> simp [checkerboardPhysicalMoveKind, h] at tag

end SymPlGH.Record.FieldedCheckerboardCutRead

namespace SymPlGH.Source.MapCode

/-- A set of darts closed under the rotation and the pairing holds every dart reached from one of its darts. -/
theorem reachableFrom_subset (code : MapCode) (S : Finset (Fin code.dartCount))
    (hS : ∀ i ∈ S, code.rotation i ∈ S ∧ code.pairing i ∈ S) (start : Fin code.dartCount) (hs : start ∈ S) :
    code.reachableFrom start ⊆ S := by
  have round : ∀ R : Finset (Fin code.dartCount), R ⊆ S → code.reachRound R ⊆ S := by
    intro R hR i hi
    simp only [reachRound,Finset.mem_union,Finset.mem_biUnion,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with hi | ⟨j,hj,rfl | rfl⟩
    · exact hR hi
    · exact (hS j (hR hj)).1
    · exact (hS j (hR hj)).2
  have iter : ∀ n, code.reachRound^[n] {start} ⊆ S := by
    intro n
    induction n with
    | zero => simpa using hs
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact round _ ih
  exact iter _

end SymPlGH.Source.MapCode

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Record

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- **At a black leaf petal whose hub has degree two, the cut leaves no dart** (for Lemma 14.13): the
four darts of the petal are closed under the rotation and the pairing, so they are all the darts of the connected live
map, and the vertex cut erases them. -/
theorem liveMapAt_succ_count_blackLeafDigon (shoreBit : Input D → ℕ → Bool) (x : Input D) (clock : ℕ)
    (active : clock < (trace D x).length) (cut : CutAt D x clock active) (tag : cut.physicalTag = 2)
    (hub : (liveMapAt shoreBit x clock).rot ((liveMapAt shoreBit x clock).rot
      ((liveMapAt shoreBit x clock).face cut.dart.val)) = (liveMapAt shoreBit x clock).face cut.dart.val) :
    (liveMapAt shoreBit x (clock + 1)).count = 0 := by
  have bl := liveMapAt_blackLeafAt shoreBit x clock active cut tag
  have col := liveMapAt_coloured shoreBit x clock active cut
  obtain ⟨count,rot,pair⟩ := liveMapAt_current shoreBit x clock active cut
  have step := liveMapAt_succ_vertex shoreBit x clock active cut (cut.kind_ne_one_of_tag2 tag)
  rw [step.count]
  set M := liveMapAt shoreBit x clock with hM
  set dd := cut.dart.val with hdd
  have dlt : dd < M.count := bl.lt
  have rlt := col.rotLt dd dlt
  have plt := col.pairLt dd dlt
  have prlt := col.pairLt _ rlt
  -- the four darts of the petal are closed under the rotation and the pairing
  have fold : M.rot (M.pair dd) = M.pair (M.rot dd) := bl.fold
  have re : M.rot (M.pair (M.rot dd)) = M.pair dd := by
    have hf : M.face dd = M.pair (M.rot dd) := fold
    rw [hf] at hub
    refine col.rotInj _ (col.rotLt _ prlt) _ plt ?_
    rw [hub,fold]
  have closed : ∀ i, i ∈ M.vertexErased dd → M.rot i ∈ M.vertexErased dd ∧ M.pair i ∈ M.vertexErased dd := by
    intro i hi
    simp only [LiveMap.vertexErased,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨Or.inr (Or.inl rfl),Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨Or.inl bl.rotRot,Or.inr (Or.inr (Or.inr rfl))⟩
    · exact ⟨Or.inr (Or.inr (Or.inr fold)),Or.inl (col.pairPair _ dlt)⟩
    · exact ⟨Or.inr (Or.inr (Or.inl re)),Or.inr (Or.inl (col.pairPair _ rlt))⟩
  -- so they are all the darts of the connected map of the cut read
  let S : Finset (Fin cut.current.dartCount) := Finset.univ.filter fun i => i.val ∈ M.vertexErased dd
  have hS : ∀ i ∈ S, cut.current.rotation i ∈ S ∧ cut.current.pairing i ∈ S := by
    intro i hi
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    rw [← rot i,← pair i]
    exact closed _ hi
  have start : cut.dart ∈ S := by
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,LiveMap.vertexErased,List.mem_cons]
    exact Or.inl rfl
  have all : ∀ t : Fin cut.current.dartCount, t ∈ S := fun t =>
    MapCode.reachableFrom_subset _ S hS cut.dart start (cut.plane.2.2.1 cut.dart t)
  rw [List.length_eq_zero_iff,List.eq_nil_iff_forall_not_mem]
  intro k hk
  rw [mem_dartCrosswalk] at hk
  obtain ⟨klt,kn⟩ := hk
  have := all ⟨k,by rw [← count]; exact klt⟩
  simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at this
  exact kn this

end SymPlGH.Record.Direct
