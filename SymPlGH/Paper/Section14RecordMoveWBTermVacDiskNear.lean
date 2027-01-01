module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacDiskLegs

/-!
# The unshaded bigon on records: the near side of the crossing ends the reading of the disk (Theorem 14.10)

Two lists of distinct legs that commute, the second nonempty, leave the first empty (`vac_comm_nodup`). The disk of the
record reads the entries of its two darts in one order, the state in the order of its walk; both readings are the
same legs, so the entry of the dart other than `φ i` is read first or holds no leg, and the near side of the crossing
above the leaf of `Q`, which ends the entry of `φ i`, ends the reading (`vac_disk_near_last`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **Two commuting lists of distinct elements, the second nonempty**: the first is empty. -/
theorem vac_comm_nodup {α : Type} {X Y : List α} (h : X ++ Y = Y ++ X) (hnd : (X ++ Y).Nodup) (hY : Y ≠ []) :
    X = [] := by
  rcases X with _ | ⟨x, X'⟩
  · rfl
  · exfalso
    rcases Y with _ | ⟨y, Y'⟩
    · exact hY rfl
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rw [List.cons_append, List.nodup_cons] at hnd
      exact hnd.1 (List.mem_append_right _ List.mem_cons_self)

/-- A list of items whose strings are nonempty reads no leg only when it is empty. -/
theorem vac_items_nil {ws : WordProgram} {nm : Naming} {E : List RItem} (hw : ∀ it ∈ E, ws.word it.node ≠ [])
    (h : readingLegs ws nm E = []) : E = [] := by
  rcases E with _ | ⟨it, E'⟩
  · rfl
  · exfalso
    have hl : (it.legs ws nm).length = (ws.word it.node).length := by
      unfold RItem.legs; exact length_names _ _ _ _ _
    have hpos : 0 < (ws.word it.node).length := List.length_pos_of_ne_nil (hw it List.mem_cons_self)
    have : (readingLegs ws nm (it :: E')).length = 0 := by rw [h]; rfl
    simp only [readingLegs, List.flatMap_cons, List.length_append] at this
    omega

/-- **The near side ends the reading of the disk**: with the disk listed as `[q, p]`, the reading of the entry of `q`
holds no leg, when the reading of the disk is also the legs of `q` followed by those of `p`. -/
theorem vac_disk_near_last {ws : WordProgram} {nm : Naming} {Ep Eq : List RItem}
    (hw : ∀ it ∈ Eq, ws.word it.node ≠ []) (hp : readingLegs ws nm Ep ≠ [])
    (hcomm : readingLegs ws nm Eq ++ readingLegs ws nm Ep = readingLegs ws nm Ep ++ readingLegs ws nm Eq)
    (hnd : (readingLegs ws nm Eq ++ readingLegs ws nm Ep).Nodup) : Eq = [] :=
  vac_items_nil hw (vac_comm_nodup hcomm hnd hp)

end SymPlGH.Paper.Section14Record
