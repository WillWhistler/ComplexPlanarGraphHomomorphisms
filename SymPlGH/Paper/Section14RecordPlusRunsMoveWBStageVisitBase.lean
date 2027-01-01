module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitBlocks
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitSpot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTrees
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexEnds
public import SymPlGH.Paper.Section14RecordMoveM2InvKeysSub
public import SymPlGH.Paper.Section14RecordMoveShadedReadingWords
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedTrack

/-!
# The record before the visit (Theorem 14.10, `The diagram`)

In the context of the visit of the unshaded bigon (`VisitCtx`) the keys of the trees of the record before the visit
lie below the base of the new keys, and the crossing `κQ` on the leg of the deleted corner is by the node `PQ` with
the passage (`VisitCtx.baseFacts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]
variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

theorem kQ_key : V.kQ ∈ r.rtrees.flatMap RTree.keys := by
  obtain ⟨w, hw, rest, -, hw2⟩ := c.treeQ
  refine List.mem_flatMap.mpr ⟨w.2, by
    simp only [Record.rtrees, List.mem_append, List.mem_map]; exact .inl ⟨w, hw, rfl⟩, ?_⟩
  rcases hw2 with h | ⟨h, -⟩ <;> rw [h] <;> simp [RTree.keys, RForest.keys]

theorem kQ_crossKN : (V.kQ, V.PQ) ∈ Record.crossingItems r := by
  obtain ⟨w, hw, rest, -, hw2⟩ := c.treeQ
  refine List.mem_flatMap.mpr ⟨w.2, by
    simp only [Record.trees, List.mem_append, List.mem_map]; exact .inl ⟨w, hw, rfl⟩, ?_⟩
  rcases hw2 with h | ⟨h, -⟩ <;> rw [h] <;> simp [RTree.crossingsKN, RForest.crossingsKN]

theorem kQ_crossKI : (V.kQ, false) ∈ Record.crossingInvs r := by
  obtain ⟨w, hw, rest, -, hw2⟩ := c.treeQ
  refine List.mem_flatMap.mpr ⟨w.2, by
    simp only [Record.trees, List.mem_append, List.mem_map]; exact .inl ⟨w, hw, rfl⟩, ?_⟩
  rcases hw2 with h | ⟨h, -⟩ <;> rw [h] <;> simp [RTree.crossingsKI, RForest.crossingsKI]

/-- **The facts of the record before the visit.** -/
theorem baseFacts : VisitBaseFacts r V := by
  have hb := c.hb
  have hs := c.visitSpot
  have hkey : ∀ κ, (∃ t ∈ r.trees, κ ∈ t.keys) → κ < V.b := fun κ ⟨t, ht, hk⟩ =>
    hb κ (List.mem_flatMap.mpr ⟨t, ht, hk⟩)
  refine ⟨fun κ p h => ?_, fun κ p d h => ?_, fun κ h => ?_, fun it hit => ?_, c.kQ_crossKN, ?_,
    hb _ c.kQ_key, c.hP⟩
  · obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp h
    exact hkey κ ⟨t, ht, (RTree.crossingsKN_keys_sub t).subset (List.mem_map_of_mem (f := Prod.fst) hc)⟩
  · obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp h
    exact hkey κ ⟨t, ht, (RTree.readoutsKND_keys_sub t).subset (List.mem_map_of_mem (f := Prod.fst) hc)⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp hx
    exact hkey x.1 ⟨t, ht, RTree.crossingsKI_keys t x hc⟩
  · obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp (c.si.itemsOfTrees it hit)
    exact hkey it.key ⟨t, ht, RTree.ritems_key_mem t it hc⟩
  · have h := Record.passOf_eq_lookup r V.kQ
    have hk := hs.kQ_inv
    unfold Record.passOf at h
    rw [h] at hk
    cases hl : (Record.crossingInvs r).lookup V.kQ with
    | none =>
      exfalso
      have hm := c.kQ_crossKI
      have key : ∀ l : List (ℕ × Bool), (V.kQ, false) ∈ l → l.lookup V.kQ ≠ none := by
        intro l hl'
        induction l with
        | nil => cases hl'
        | cons a l ih =>
          obtain ⟨a1, a2⟩ := a
          by_cases h1 : V.kQ = a1
          · subst h1; simp [List.lookup]
          · have h2 : (V.kQ == a1) = false := by simpa using h1
            simp only [List.lookup, h2]
            exact ih (by rcases List.mem_cons.mp hl' with h | h
                         · cases h; exact absurd rfl h1
                         · exact h)
      exact key _ hm hl
    | some b => rw [hl] at hk; simp only [Option.getD_some] at hk; rw [hk]

end VisitCtx

end SymPlGH.Paper.Section14Record
