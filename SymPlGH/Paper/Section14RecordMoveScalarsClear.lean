module

public import SymPlGH.Paper.Section14RecordMoveScalarsGrow
public import SymPlGH.Paper.Section14RecordMoveClearVertex

/-!
# The fixed scalars written by the clearing of a vertex (proof of Lemma 14.23)

The clearing of the tree of a vertex (`Record.clearVertex`) appends to the expressions only the cups placed in the
contents (`placeOneCup`), which are no fixed scalars; so it grows the expressions below every bound
(`clearVertex_grow`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem placeOneCup_grow (s : CupState) (c : ℕ × ℕ) :
    ∃ l, (placeOneCup s c).1 = s.1 ++ l ∧ ScalarsBelow 0 l := by
  unfold placeOneCup
  split
  · exact ⟨_, rfl, by simp [scalarsBelow_cons]⟩
  · exact ⟨_, rfl, by simp [scalarsBelow_cons]⟩

theorem placeCups_grow : ∀ (cups : List (ℕ × ℕ)) (s : CupState),
    ∃ l, (placeCups s cups).1 = s.1 ++ l ∧ ScalarsBelow 0 l
  | [], s => ⟨[], by simp [placeCups], scalarsBelow_nil 0⟩
  | c :: cs, s => by
      obtain ⟨l₁, e₁, s₁⟩ := placeOneCup_grow s c
      obtain ⟨l₂, e₂, s₂⟩ := placeCups_grow cs (placeOneCup s c)
      refine ⟨l₁ ++ l₂, ?_, scalarsBelow_append.2 ⟨s₁, s₂⟩⟩
      show (placeCups (placeOneCup s c) cs).1 = _
      rw [e₂, e₁, List.append_assoc]

theorem clearFaces_grow (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    ∀ (fs : List (List ℕ × List (List RItem) × ℕ)) (s : List ENode × List BVForm),
      ∃ l, (clearFaces r ws x secs fs s).2.1 = s.1 ++ l ∧ ScalarsBelow 0 l
  | [], s => ⟨[], by simp [clearFaces], scalarsBelow_nil 0⟩
  | f :: fs, s => by
      obtain ⟨l₁, e₁, s₁⟩ := placeCups_grow (clearFaceCups r ws x secs f) (s.1, s.2, f.2.2)
      obtain ⟨l₂, e₂, s₂⟩ := clearFaces_grow r ws x secs fs
        ((placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)).1,
          (placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)).2.1)
      refine ⟨l₁ ++ l₂, ?_, scalarsBelow_append.2 ⟨s₁, s₂⟩⟩
      show (clearFaces r ws x secs fs _).2.1 = _
      rw [e₂, e₁]
      simp

/-- **The clearing of a vertex grows the expressions** below every bound: it writes cups only. -/
theorem clearVertex_grow (m : ℕ) (r : Record) (x : ℕ) : ExprsGrow m r (r.clearVertex x) := by
  unfold Record.clearVertex
  split
  · exact ExprsGrow.refl m r
  · obtain ⟨l, e, s⟩ := clearFaces_grow r _ x _ r.faces (r.exprs, r.forms)
    exact ⟨l, e, s.mono (Nat.zero_le m)⟩

end SymPlGH.Paper.Section14Record
