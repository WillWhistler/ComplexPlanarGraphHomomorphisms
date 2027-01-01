module

public import SymPlGH.Even.Direct.MacroReplay

/-!
# How the live map changes at one step of the schedule

Lemmas 14.5, 14.8, 14.9 and 14.11:
a move of the schedule deletes the darts of its cut and keeps every other dart under its original
name. The live map at `clock+1` is the restriction of the live map at `clock` to the surviving darts,
listed in ascending order, with the rotation and the pairing re-read through a target map
(`LiveMap.CutStep`). At a vertex cut (the degree-two move Lemma 14.8 and the leaf moves, selector kind
other than the bigon) the four darts of the cut are the selected dart `d`, its rotation successor
and their mates, and an incoming rotation target that was one of the two deleted mates continues
along the star of the other (`LiveMap.vertexSplice`): the cyclic stars at the two ends are spliced.

* `LiveMap.CutStep`: the transition pattern of every move.
* `LiveMap.vertexErased`, `LiveMap.vertexSplice`.
* `liveMapAt_succ_vertex`: the live map after a vertex cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Algorithm.Pfaffian

/-- **One step of the live map**: the darts of `M'` are the darts `survivors` of `M` in this order,
with their original names, face colours and shores, the rotation of `M'` read through `rotTarget` and
its pairing through `pairTarget` (a target outside the survivors reads as the index of the list). -/
structure LiveMap.CutStep (M M' : LiveMap) (survivors : List ℕ) (rotTarget pairTarget : ℕ → ℕ) : Prop where
  count : M'.count = survivors.length
  name : ∀ k < M'.count, M'.name k = M.name (survivors.getD k 0)
  black : ∀ k < M'.count, M'.black k = M.black (survivors.getD k 0)
  shore : ∀ k < M'.count, M'.shore k = M.shore (survivors.getD k 0)
  rot : ∀ k < M'.count, M'.rot k = survivors.idxOf (rotTarget (survivors.getD k 0))
  pair : ∀ k < M'.count, M'.pair k = survivors.idxOf (pairTarget (survivors.getD k 0))

/-- The four darts of a vertex cut at the selected dart `d`: `d`, its rotation successor and their
mates. -/
def LiveMap.vertexErased (M : LiveMap) (d : ℕ) : List ℕ := [d,M.rot d,M.pair d,M.pair (M.rot d)]

/-- The splice of the stars at a vertex cut: a target that was the mate of `d` continues to the
rotation successor of the other mate, and conversely. -/
def LiveMap.vertexSplice (M : LiveMap) (d t : ℕ) : ℕ :=
  if t = M.pair d then M.rot (M.pair (M.rot d))
  else if t = M.pair (M.rot d) then M.rot (M.pair d) else t

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- The entry with default is the optional entry with default. -/
theorem getD_eq_atDart (row : List ℕ) (i : ℕ) : row.getD i 0 = row[i]?.getD 0 := List.getD_eq_getElem?_getD ..

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- **The live map after a vertex cut** (Lemmas 14.8 and 14.9 leaf petal, Lemma 14.11): when the selected
cut of row `clock` is not a bigon, the live map at `clock+1` keeps the darts of the live map at
`clock` outside the four darts of the cut, under their original names, with the spliced rotation and
the same pairing. -/
theorem liveMapAt_succ_vertex (shoreBit : Input D → ℕ → Bool) (x : Input D) (clock : ℕ)
    (active : clock < (trace D x).length) (cut : CutAt D x clock active) (notBigon : cut.kind ≠ 1) :
    (liveMapAt shoreBit x clock).CutStep (liveMapAt shoreBit x (clock+1))
      (dartCrosswalk (liveMapAt shoreBit x clock).count ((liveMapAt shoreBit x clock).vertexErased cut.dart.val))
      (fun o => (liveMapAt shoreBit x clock).vertexSplice cut.dart.val ((liveMapAt shoreBit x clock).rot o))
      (liveMapAt shoreBit x clock).pair := by
  obtain ⟨old,new⟩ := fieldedEvenCheckerboardTraceProgram_prefixes D.residuePalette x.val.val x.val.property.1 clock active
  have adv : fieldedEvenCheckerboardSchedulePrefix D.residuePalette x.val.val (List.replicate (clock+1) ()) =
      numericCheckerboardScheduleAdvance
        (fieldedEvenCheckerboardSchedulePrefix D.residuePalette x.val.val (List.replicate clock ()))
        (cut.kind,cut.dart.val) := by
    have a := cut.advance
    rw [old,new] at a
    exact a
  unfold liveMapAt
  rw [adv]
  set s := fieldedEvenCheckerboardSchedulePrefix D.residuePalette x.val.val (List.replicate clock ()) with hs
  have local_ : numericCheckerboardLocalCut s.1.2.1 s.1.2.2 (cut.kind,cut.dart.val) =
      numericDegreeTwoUpdate s.1.2.1 cut.dart.val s.1.2.2 := by
    simp [numericCheckerboardLocalCut,notBigon]
  set S := dartCrosswalk s.1.2.1.1.length (numericDegreeTwoErased s.1.2.1 cut.dart.val) with hS
  have erasedEq : (LiveMap.ofSchedule s (originalFaceBit x) (shoreBit x)).vertexErased cut.dart.val =
      numericDegreeTwoErased s.1.2.1 cut.dart.val := by
    simp [LiveMap.vertexErased,numericDegreeTwoErased,LiveMap.ofSchedule,getD_eq_atDart]
  have countEq : (LiveMap.ofSchedule s (originalFaceBit x) (shoreBit x)).count = s.1.2.1.1.length := rfl
  rw [erasedEq,countEq]
  unfold numericCheckerboardScheduleAdvance
  simp only [local_,numericDegreeTwoUpdate]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [LiveMap.ofSchedule,hS]
  all_goals
    intro k hk
    simp only [LiveMap.ofSchedule,List.length_map] at hk ⊢
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hk,Option.map_some,
      Option.getD_some]
    try rfl

/-- **The live map is the current map of the cut read** (the numeric tables are the successor tables of
its rotation and pairing). -/
theorem liveMapAt_current (shoreBit : Input D → ℕ → Bool) (x : Input D) (clock : ℕ)
    (active : clock < (trace D x).length) (cut : CutAt D x clock active) :
    (liveMapAt shoreBit x clock).count = cut.current.dartCount ∧
      (∀ i : Fin cut.current.dartCount, (liveMapAt shoreBit x clock).rot i.val = (cut.current.rotation i).val) ∧
      (∀ i : Fin cut.current.dartCount, (liveMapAt shoreBit x clock).pair i.val = (cut.current.pairing i).val) := by
  obtain ⟨old,_⟩ := fieldedEvenCheckerboardTraceProgram_prefixes D.residuePalette x.val.val x.val.property.1 clock active
  have rows : (fieldedEvenCheckerboardSchedulePrefix D.residuePalette x.val.val (List.replicate clock ())).1.2.1 =
      cut.current.checkerboardMoveRows := by
    have r := cut.rows
    rw [old] at r
    exact r
  unfold liveMapAt LiveMap.ofSchedule
  simp only
  rw [rows]
  refine ⟨by simp,fun i => ?_,fun i => ?_⟩
  · rw [List.getD_eq_getElem?_getD]; exact numericSuccessorTable_getD _ i
  · rw [List.getD_eq_getElem?_getD]; exact numericSuccessorTable_getD _ i

/-- **The selected dart of a degree-two move** (for Lemma 14.13): its vertex has exactly the two darts `d` and
`rot d`, and the cut is a vertex cut. -/
theorem liveMapAt_degreeTwo (shoreBit : Input D → ℕ → Bool) (x : Input D) (clock : ℕ)
    (active : clock < (trace D x).length) (cut : CutAt D x clock active) (tag : cut.physicalTag = 0) :
    cut.dart.val < (liveMapAt shoreBit x clock).count ∧
      (liveMapAt shoreBit x clock).rot ((liveMapAt shoreBit x clock).rot cut.dart.val) = cut.dart.val ∧
      (liveMapAt shoreBit x clock).rot cut.dart.val ≠ cut.dart.val := by
  obtain ⟨count,rot,_⟩ := liveMapAt_current shoreBit x clock active cut
  have phys := cut.physical
  rw [tag] at phys
  simp only [PermutationSystem.PhysicalMoveAt,↓reduceIte] at phys
  have two := phys.1
  have r₁ := two.first_to_second
  have r₂ := two.second_to_first
  have dist := two.distinct
  simp only [MapCode.componentPermutationSystem,MapCode.rotationPermutation_apply] at r₁ r₂
  refine ⟨by rw [count]; exact cut.dart.isLt,?_,?_⟩
  · rw [rot cut.dart,rot (cut.current.rotation cut.dart)]
    exact congrArg Fin.val r₂
  · rw [rot cut.dart]
    intro h
    exact dist (Fin.ext h).symm

end SymPlGH.Record.Direct
