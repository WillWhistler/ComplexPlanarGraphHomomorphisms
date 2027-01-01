module

public import SymPlGH.Paper.Section14RecordMoveM2RotAgree
public import SymPlGH.Paper.Section14RecordMoveWLPMembers

/-!
# The rotation stage of the contraction agrees with the record (Lemma 14.8 on records, proof of Lemma 14.23)

The rotation of the content of a face (`Record.rotFace`) appends to the expressions, sets the content of that face
and replaces the form of the old content; with the program extended by the node for the dual of the string of the
items read first, the rotation stage of the contraction (`m2RotStage`) agrees with the record (`m2RotStage_agree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem map_modify_m2r {α β : Type} (h : α → β) (g : α → α) (hg : ∀ x, h (g x) = h x) (l : List α) (n : ℕ) :
    (l.modify n g).map h = l.map h := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_map, List.getElem_modify]
  split <;> simp [hg]

theorem pushExprs_fields_m2r (s : Record) : ∀ es : List ENode,
    (s.pushExprs es).graph = s.graph ∧ (s.pushExprs es).vertexTrees = s.vertexTrees ∧
      (s.pushExprs es).stretches = s.stretches ∧ (s.pushExprs es).faces = s.faces ∧
      (s.pushExprs es).program = s.program ∧ (s.pushExprs es).q = s.q
  | [] => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | e :: es => by
    rw [Record.pushExprs]
    exact pushExprs_fields_m2r (s.pushExpr e) es

section Rot

variable {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **The rotation of the content of a face agrees with the record.** -/
theorem rotFace_agree (s : Record) (fi p k : ℕ) : M2RotAgree s (s.rotFace ops fi p k) := by
  unfold Record.rotFace
  split
  · exact M2RotAgree.refl s
  · rename_i fm _
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := pushExprs_fields_m2r s (rotateNodes ops s fm p k)
    refine ⟨h₁, h₂, h₃, ?_, ⟨[], by simp [Record.setForm, Record.setContent, h₅]⟩, h₆⟩
    simp only [Record.setForm, Record.setContent, h₄]
    exact map_modify_m2r (fun f : List ℕ × List (List RItem) × ℕ => (f.1, f.2.1))
      (fun f : List ℕ × List (List RItem) × ℕ => (f.1, f.2.1, s.exprs.length + 4)) (fun _ => rfl) _ _

/-- **The rotation stage of the contraction agrees with the record**: it changes the program, the expressions, the
forms and the content of the white face around `z` only. -/
theorem m2RotStage_agree (r : Record) (d : ℕ) : M2RotAgree r (m2RotStage ops r d) := by
  unfold m2RotStage
  split
  · obtain ⟨m, hm⟩ := wlpDualNode_ext r.program (r.m2RotItems d)
    have h₀ : M2RotAgree r ({ r with program := (r.m2RotDual d).2 } : Record) :=
      ⟨rfl, rfl, rfl, rfl, ⟨m, hm⟩, rfl⟩
    exact h₀.trans (rotFace_agree ops _ _ _ _)
  · exact M2RotAgree.refl r

end Rot

end SymPlGH.Paper.Section14Record
