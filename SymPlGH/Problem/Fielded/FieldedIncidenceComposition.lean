module

public import SymPlGH.Problem.Fielded.FieldedIncidenceEquiv

/-!
# Compose literal marked incidence comparisons
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldedIncidenceEquiv

variable {l r : ℕ} {P : Presentation l r} {I J K : FieldedInput P}

/-- Compose the two old vertex and edge maps and retain both mark words. -/
def trans (e : FieldedIncidenceEquiv I J) (f : FieldedIncidenceEquiv J K) : FieldedIncidenceEquiv I K where
  incidence := e.incidence.trans f.incidence
  shore v := (f.shore (e.incidence.vertex v)).trans (e.shore v)
  leftWord v := (e.leftWord v).trans (f.leftWord (e.incidence.vertex v))
  rightWord v := (e.rightWord v).trans (f.rightWord (e.incidence.vertex v))

/-- Invert the correspondence with every marked row read at its old source. -/
def symm (e : FieldedIncidenceEquiv I J) : FieldedIncidenceEquiv J I where
  incidence := e.incidence.symm
  shore v := by
    obtain ⟨w,rfl⟩ := e.incidence.vertex.surjective v
    change shoreSide (e.incidence.vertex.symm (e.incidence.vertex w)) = shoreSide (e.incidence.vertex w)
    rw [Equiv.symm_apply_apply]
    exact (e.shore w).symm
  leftWord v := by
    obtain ⟨w,rfl⟩ := e.incidence.vertex.surjective v
    change Sum.elim J.leftMarks (fun _ => []) (e.incidence.vertex w) =
      Sum.elim I.leftMarks (fun _ => []) (e.incidence.vertex.symm (e.incidence.vertex w))
    rw [Equiv.symm_apply_apply]
    exact (e.leftWord w).symm
  rightWord v := by
    obtain ⟨w,rfl⟩ := e.incidence.vertex.surjective v
    change Sum.elim (fun _ => []) J.rightMarks (e.incidence.vertex w) =
      Sum.elim (fun _ => []) I.rightMarks (e.incidence.vertex.symm (e.incidence.vertex w))
    rw [Equiv.symm_apply_apply]
    exact (e.rightWord w).symm

end SymPlGH.TwoSorted.FieldedIncidenceEquiv
