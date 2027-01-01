module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitFringes
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitContent
public import SymPlGH.Paper.Section14RecordMoveWBTermVacRest
public import SymPlGH.Paper.Section14OpenUnmarkedCanonUInv

/-!
# The unshaded bigon on records: the setting of the visit (Theorem 14.10, `The diagram`)

The record `r` describes the state `t` (with the enumeration `e` of the darts), and `t'` is the host visit of `t`
read by names (`VisitFacts`), with the plan `pl`; the keys `V` of the visit on the record are those of the stack of
the deleted `Q`. The context of the visit (`VisitCtx`) collects these facts, and the naming after the visit
(`VisitCtx.nm'`) names the sides of the new crossings by the sides of the visits that the state chose. The sides of
every visit have one leg for each letter of the string of `Q` (`csd_len`, `fsd_len'`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)

section Sides

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt] {dim : ℕ → ℕ} {t t' : OState Dt} {pl : VisitPlan Dt}

/-- **A visited corner is in the list of visits**, with the sides that the plan gives it. -/
theorem csd_mem_visitList (vf : VisitFacts dim t t' pl) {x : Dt} {xy : List ℕ × List ℕ} (h : pl.csd x = some xy) :
    (HLeaf.corner (t.cname x) (t.C.shore x), xy) ∈ t.visitList pl.L pl.fsd pl.csd := by
  have hs : (pl.csd x).isSome = true := by rw [h]; rfl
  have hL : t.S.left x ∈ pl.L := ((vf.csd_some x).mp hs).1
  have hf : (facePerm t.S) (t.S.right x) = t.S.left x := by
    show t.S.left (t.S.right (t.S.right x)) = _
    rw [t.C.pairInvolutive]
  have he : t.S.right x ∈ pl.L := by
    have := vf.hostCycle.inv_apply_mem hL
    rw [← hf] at this
    simpa using this
  unfold OState.visitList
  refine List.mem_flatMap.mpr ⟨t.S.right x, he, ?_⟩
  unfold OState.visitGroup
  refine List.mem_append_right _ ?_
  rw [t.C.pairInvolutive, h]
  simp

/-- **A visited hanging tree is in the list of visits**, with the sides that the plan gives it. -/
theorem fsd_mem_visitList (vf : VisitFacts dim t t' pl) {e : Dt} (he : e ∈ pl.L) {xy : List ℕ × List ℕ}
    (h : xy ∈ pl.fsd e) : ∃ hl : HLeaf, (hl, xy) ∈ t.visitList pl.L pl.fsd pl.csd := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  have hlen : j < (fringeLeaves (t.fringes e)).length := by
    simp only [fringeLeaves, List.length_map]; rw [← vf.fsd_len e he]; exact hj
  refine ⟨(fringeLeaves (t.fringes e))[j], List.mem_flatMap.mpr ⟨e, he, ?_⟩⟩
  unfold OState.visitGroup
  refine List.mem_append_left _ ?_
  have hz : ((fringeLeaves (t.fringes e)).zip (pl.fsd e))[j]'(by simp; omega) =
      ((fringeLeaves (t.fringes e))[j], (pl.fsd e)[j]) := by simp
  rw [← hz]
  exact List.getElem_mem _

/-- The sides of every visit have one leg for each letter of the string of the stack. -/
theorem visit_side_len (vf : VisitFacts dim t t' pl) {h : HLeaf × (List ℕ × List ℕ)}
    (hh : h ∈ t.visitList pl.L pl.fsd pl.csd) :
    h.2.1.length = (SymPlGH.Decision.Even.Open.stackWord pl.ps).length ∧
      h.2.2.length = (SymPlGH.Decision.Even.Open.stackWord pl.ps).length := by
  obtain ⟨h₁, h₂⟩ := vf.sides h hh
  constructor
  · have := congrArg List.length h₁
    rwa [List.length_map, length_dualWord'] at this
  · have := congrArg List.length h₂
    rwa [List.length_map] at this

theorem csd_len (vf : VisitFacts dim t t' pl) {x : Dt} {xy : List ℕ × List ℕ} (h : pl.csd x = some xy) :
    xy.1.length = (SymPlGH.Decision.Even.Open.stackWord pl.ps).length ∧
      xy.2.length = (SymPlGH.Decision.Even.Open.stackWord pl.ps).length :=
  visit_side_len vf (csd_mem_visitList vf h)

theorem fsd_len' (vf : VisitFacts dim t t' pl) {e : Dt} (he : e ∈ pl.L) {xy : List ℕ × List ℕ}
    (h : xy ∈ pl.fsd e) :
    xy.1.length = (SymPlGH.Decision.Even.Open.stackWord pl.ps).length ∧
      xy.2.length = (SymPlGH.Decision.Even.Open.stackWord pl.ps).length := by
  obtain ⟨hl, hm⟩ := fsd_mem_visitList vf he h
  exact visit_side_len vf hm

end Sides

/-! ## The naming after the visit -/

section Naming

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt] (r : Record) (e : Dt ≃ Fin r.graph.count)

/-- **The sides of the crossing of the visit of the corner at the dart number `x`** (near, far): the sides of its
visit, the leaving side near for a crossing on a leg, the entering side near for a crossing above a root. -/
def cornerSides (csd : Dt → Option (List ℕ × List ℕ)) (x : ℕ) : Option (List ℕ × List ℕ) :=
  if h : x < r.graph.count then
    (csd (e.symm ⟨x, h⟩)).map fun xy => if WBVisitKeys.isRoot r x then (xy.1, xy.2) else (xy.2, xy.1)
  else none

/-- **The sides of the crossing of the visit of the `j`-th hanging tree on the edge of the dart number `f`.** -/
def fringeSidesOf (fsd : Dt → List (List ℕ × List ℕ)) (f j : ℕ) : Option (List ℕ × List ℕ) :=
  if h : f < r.graph.count then (fsd (e.symm ⟨f, h⟩))[j]? else none

/-- **The naming after the visit**: the old names below the base `b`, the sides of the visits above it. -/
def visitNm (nm : Naming) (pl : VisitPlan Dt) (V : WBVisitKeys) : Naming :=
  visitNaming nm V.b r.graph.count (cornerSides r e pl.csd) (fringeSidesOf r e pl.fsd)

variable {r e}

theorem visitNm_old (nm : Naming) (pl : VisitPlan Dt) (V : WBVisitKeys) {κ : ℕ} (h : κ < V.b) :
    visitNm r e nm pl V κ = nm κ :=
  visitNaming_old nm V.b _ _ _ h

/-- **The sides of the crossing above a visited root.** -/
theorem visitNm_root (nm : Naming) (pl : VisitPlan Dt) (V : WBVisitKeys) {x : Dt} {xy : List ℕ × List ℕ}
    (hx : pl.csd x = some xy) (hr : WBVisitKeys.isRoot r (e x).val = true) :
    names (visitNm r e nm pl V) (V.cornerKey (e x).val) nearSide 0 xy.1.length = xy.1 ∧
      names (visitNm r e nm pl V) (V.cornerKey (e x).val) farSide 0 xy.2.length = xy.2 := by
  have hc : cornerSides r e pl.csd (e x).val = some (xy.1, xy.2) := by
    simp [cornerSides, hx, hr]
  exact visitNaming_corner nm V.b r.graph.count _ _ (e x).isLt hc

/-- **The sides of the crossing on the leg of a visited corner leaf**: entering far, leaving near. -/
theorem visitNm_leaf (nm : Naming) (pl : VisitPlan Dt) (V : WBVisitKeys) {x : Dt} {xy : List ℕ × List ℕ}
    (hx : pl.csd x = some xy) (hr : WBVisitKeys.isRoot r (e x).val = false) :
    names (visitNm r e nm pl V) (V.cornerKey (e x).val) nearSide 0 xy.2.length = xy.2 ∧
      names (visitNm r e nm pl V) (V.cornerKey (e x).val) farSide 0 xy.1.length = xy.1 := by
  have hc : cornerSides r e pl.csd (e x).val = some (xy.2, xy.1) := by
    simp [cornerSides, hx, hr]
  exact visitNaming_corner nm V.b r.graph.count _ _ (e x).isLt hc

/-- **The sides of the crossing at the root of the `j`-th hanging tree on the edge of `f`.** -/
theorem visitNm_fringe (nm : Naming) (pl : VisitPlan Dt) (V : WBVisitKeys) (f : Dt) {j : ℕ}
    (hj : j < (pl.fsd f).length) :
    names (visitNm r e nm pl V) (V.fringeKey r (e f).val j) nearSide 0 ((pl.fsd f)[j]).1.length = ((pl.fsd f)[j]).1 ∧
      names (visitNm r e nm pl V) (V.fringeKey r (e f).val j) farSide 0 ((pl.fsd f)[j]).2.length =
        ((pl.fsd f)[j]).2 := by
  have hc : fringeSidesOf r e pl.fsd (e f).val j = some ((pl.fsd f)[j]) := by
    simp [fringeSidesOf, hj]
  have := visitNaming_fringe nm V.b r.graph.count (cornerSides r e pl.csd) _ (e f).isLt hc
  simpa [WBVisitKeys.fringeKey, visitNm] using this

end Naming

end SymPlGH.Paper.Section14Record
