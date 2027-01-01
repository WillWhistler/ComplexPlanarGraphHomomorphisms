module

public import SymPlGH.Even.Direct.ContractPlanar

/-!
# The nesting record of a plane drawing

See Lemma 14.23. A move rewrites the nesting record of the drawing: the components of
the new drawing, each named by its least dart, each listed as an outer component (`Macro.nestingOf`), at most one entry
per port (`Macro.length_nestingOf_le`). A drawing whose map is plane is a plane drawing with this record
(`Macro.isPlaneDrawing_nestingOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source

/-- The nesting record of a drawing written by a move: every component, named by its least dart, as an outer
component. -/
def Macro.nestingOf (m : Macro) : List NestingEntry :=
  ((List.finRange m.toMap.dartCount).filter fun c => decide (m.toMap.IsComponentMinimum c)).map fun c => (c.val,none)

/-- **The nesting record of a drawing written by a move has at most one entry per port** (Lemma 14.23): one entry per
component, named by its least dart, and the darts of the drawing are its ports (`Macro.portNames`, the port list of
its nodes). -/
theorem Macro.length_nestingOf_le (m : Macro) : m.nestingOf.length ≤ m.portNames.length := by
  unfold Macro.nestingOf
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans List.length_finRange.le

/-- **A drawing with a plane map is a plane drawing with its nesting record** (Lemma 14.23). -/
theorem Macro.isPlaneDrawing_nestingOf (m : Macro) (planar : m.toMap.IsPlanar) : m.IsPlaneDrawing m.nestingOf := by
  have nd : (((List.finRange m.toMap.dartCount).filter fun c => decide (m.toMap.IsComponentMinimum c)).map
      Fin.val).Nodup :=
    ((List.nodup_finRange _).filter _).map Fin.val_injective
  have h := Macro.isPlaneDrawing_of_minima m planar _ nd fun c => by
    simp only [List.mem_map,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
    constructor
    · intro hc; exact ⟨c,hc,rfl⟩
    · rintro ⟨c',hc',e⟩; rwa [Fin.ext e] at hc'
  simpa [Macro.nestingOf,List.map_map,Function.comp_def] using h

end SymPlGH.Record.Direct
