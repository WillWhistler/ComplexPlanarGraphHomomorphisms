module

public import SymPlGH.Paper.Section14RecordMoveWLPRunInvExprs
public import SymPlGH.Paper.Section14RecordMoveM2InvWords

/-!
# The program after the move at an unshaded doubled leaf has no empty node (proof of Lemma 14.23)

The steps of the content of the face beyond (`wlpContent`) write duals and concatenations of nodes for the strings of
items (`pushAll`), the letters of bank wires, and the dual of the string of `U`: no node with the empty word
(`content_chain_noEmpty`). So the program after the move has no node with the empty word when the program with the
emitted vector has none and refers backwards (`wlp_words_nonempty`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem noEmpty_snoc {ws : WordProgram} (h : NoEmpty ws) {n : WordNode ℕ ℕ} (hn : n ≠ .empty) :
    NoEmpty (ws ++ [n]) := h.append (by intro m hm; simp at hm; rw [hm]; exact hn)

theorem pushNodeS_noEmpty {ws : WordProgram} (h : NoEmpty ws) (acc : Option ℕ) (p : ℕ) (inv : Bool) :
    NoEmpty (pushNodeS ws acc p inv).2 := by
  rcases acc with _ | P <;> cases inv
  · exact h
  · exact noEmpty_snoc h (by intro e; cases e)
  · exact noEmpty_snoc h (by intro e; cases e)
  · show NoEmpty (ws ++ [.dual p, .cat ws.length P])
    exact h.append (by intro m hm; simp at hm; rcases hm with rfl | rfl <;> intro e <;> cases e)

theorem pushAll_noEmpty {ws : WordProgram} (h : NoEmpty ws) : ∀ l : List (ℕ × Bool), NoEmpty (pushAll ws l).2
  | [] => h
  | _ :: l => pushNodeS_noEmpty (pushAll_noEmpty h l) _ _ _

section Content

variable {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

theorem wlpRotStep_noEmpty {s : Record} (h : NoEmpty s.program) (fm : BVForm) (l : List (ℕ × Bool)) :
    NoEmpty (wlpRotStep ops s fm l).1.program := by
  cases l with
  | nil => exact h
  | cons y l =>
    show NoEmpty ((({ s with program := (wlpDualNode s.program (y :: l)).2 } : Record)).pushExprs _).program
    rw [Record.pushExprs_program']
    exact pushAll_noEmpty h _

theorem wlpJuxtStep_noEmpty {s : Record} (h : NoEmpty s.program) (f₁ f₂ : BVForm) :
    NoEmpty (wlpJuxtStep ops s f₁ f₂).1.program := by
  show NoEmpty ((({ s with program := s.program ++ wlpWireNodes K _ } : Record)).pushExprs _).program
  rw [Record.pushExprs_program']
  refine h.append ?_
  intro m hm
  simp only [wlpWireNodes, List.mem_map] at hm
  obtain ⟨b, -, rfl⟩ := hm
  intro e; cases e

theorem wlpCloseStep_noEmpty {s : Record} (h : NoEmpty s.program) (fm : BVForm) (pos : ℕ)
    (U : Option (ℕ × ℕ × Bool)) : NoEmpty (wlpCloseStep s fm pos U).1.program := by
  rcases U with _ | ⟨k, p, inv⟩
  · exact h
  · cases inv
    · show NoEmpty ((({ s with program := s.program ++ [.dual p] } : Record)).pushExprs _).program
      rw [Record.pushExprs_program']
      exact noEmpty_snoc h (by intro e; cases e)
    · show NoEmpty (s.pushExprs _).program
      rw [Record.pushExprs_program']
      exact h

/-- **The program written for the content of the face beyond has no empty node.** -/
theorem wlpContent_noEmpty (lk : LeafEmission) (r : Record) (d : ℕ) (U : Option (ℕ × ℕ × Bool)) (new : List RItem)
    (h : NoEmpty (r.program ++ lk.prog r d)) : NoEmpty (wlpContent ops lk r d U new).1.program :=
  wlpRotStep_noEmpty ops (wlpCloseStep_noEmpty (wlpJuxtStep_noEmpty ops (wlpRotStep_noEmpty ops h _ _) _ _) _ _ _) _ _

end Content

variable {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {lk : LeafEmission} {r r' : Record} {d : ℕ}

/-- **The program after the move has no node with the empty word**, when it refers backwards and the program with
the emitted vector has none. -/
theorem wlp_words_nonempty (h : wlpStep ops lk r d = some r') (hB : Backward r'.program)
    (hr : ∀ p < r.program.length, r.program.word p ≠ []) (hlk : NoEmpty (lk.prog r d)) :
    ∀ p < r'.program.length, r'.program.word p ≠ [] := by
  refine words_nonempty_of_noEmpty hB ?_
  unfold wlpStep at h
  rcases hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) with _ | ⟨U, cz, th⟩
  · simp only [hs] at h; exact absurd h (by simp)
  · simp only [hs, Option.some.injEq] at h
    subst h
    exact wlpContent_noEmpty ops lk r d U _ ((noEmpty_of_words_nonempty hr).append hlk)

end SymPlGH.Paper.Section14Record
