module

public import SymPlGH.Paper.Section14RecordMoveClearVertex
public import SymPlGH.Paper.Section14RecordProgramOpsM2Tokens

/-!
# The numbers of a cleared tree (proof of Lemma 14.23)

The clearing of a tree below a stack (`RTree.bare`) appends to the program at most three nodes for each node of the
tree, raises the fresh key by at most one for each node, and writes chains with at most two nodes for each node of the
tree, whose numbers are at most the bound `P` of the numbers of the tree plus one, the nodes of the program and the
fresh key after it, when the node of the stack is at most `P` plus the nodes of the program before it
(`RTree.bare_bound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem pushNode_bound' {P : ℕ} (ws : WordProgram) (acc : Option ℕ) (p : ℕ) (inv : Bool) (hp : p ≤ P)
    (hacc : ∀ a ∈ acc, a ≤ P + ws.length) :
    (∃ more, (pushNode ws acc p inv).2 = ws ++ more) ∧ (pushNode ws acc p inv).2.length ≤ ws.length + 2 ∧
      (pushNode ws acc p inv).1 ≤ P + (pushNode ws acc p inv).2.length := by
  rcases acc with _ | a <;> cases inv <;> simp [pushNode] <;> omega

/-- The statement of the bounds of the clearing of a tree. -/
def BareBound (P : ℕ) (n : ℕ) (s : BState) (o : List RTree × BState) : Prop :=
  (∃ more, o.2.1 = s.1 ++ more) ∧ o.2.1.length ≤ s.1.length + 3 * n ∧ s.2 ≤ o.2.2 ∧ o.2.2 ≤ s.2 + n ∧
    (o.1.map RTree.nodes).sum ≤ 2 * n ∧ ∀ u ∈ o.1, u.Payload (P + 1 + o.2.1.length + o.2.2)

mutual
theorem RTree.bare_bound {P : ℕ} : ∀ (t : RTree) (acc : Option ℕ) (s : BState), t.Payload P →
    (∀ a ∈ acc, a ≤ P + s.1.length) → BareBound P t.nodes s (t.bare acc s)
  | .equality .nil, none, s, _, _ => by
      refine ⟨⟨[], by simp [RTree.bare]⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [RTree.bare, RTree.nodes, RForest.nodes, RTree.Payload, RForest.Payload]
  | .equality .nil, some a, s, _, hacc => by
      have ha := hacc a rfl
      refine ⟨⟨[], by simp [RTree.bare]⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [RTree.bare, RTree.nodes, RForest.nodes, RTree.Payload, RForest.Payload] <;> omega
  | .equality (.cons t rest), acc, s, ht, hacc => by
      have h := RForest.bare_bound (.cons t rest) acc s ht hacc
      simp only [RTree.bare, RTree.nodes]
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
      exact ⟨h₁, by omega, h₃, by omega, by omega, h₆⟩
  | .crossing _ p inv c, acc, s, ht, hacc => by
      obtain ⟨hk, hp, hc⟩ := ht
      obtain ⟨⟨m, hm⟩, hl, ha⟩ := pushNode_bound' s.1 acc p inv hp hacc
      have h := RTree.bare_bound c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2) hc
        (fun a h' => by cases h'; exact ha)
      simp only [RTree.bare, RTree.nodes]
      obtain ⟨⟨m', hm'⟩, h₂, h₃, h₄, h₅, h₆⟩ := h
      refine ⟨⟨m ++ m', by rw [hm', hm, List.append_assoc]⟩, by simp only at h₂; omega, h₃, by simp only at h₄; omega,
        by omega, h₆⟩
  | .readout key k z dd, none, s, ht, _ => by
      refine ⟨⟨[], by simp [RTree.bare]⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [RTree.bare, RTree.nodes]
      exact (RTree.Payload.mono (by omega) (t := .readout key k z dd) ht)
  | .readout key k z dd, some a, s, ht, hacc => by
      obtain ⟨-, hk, -, hd⟩ := ht
      refine ⟨⟨absorbNodes s.1 a z false, by simp [RTree.bare]⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [RTree.bare, RTree.nodes, absorbNodes, RTree.Payload] <;> omega
  | .corner c, none, s, ht, _ => by
      refine ⟨⟨[], by simp [RTree.bare]⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [RTree.bare, RTree.nodes, RTree.Payload]
      have : c ≤ P := ht
      omega
  | .corner c, some a, s, ht, hacc => by
      have ha := hacc a rfl
      have : c ≤ P := ht
      refine ⟨⟨[], by simp [RTree.bare]⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [RTree.bare, RTree.nodes, RTree.Payload] <;> omega

theorem RForest.bare_bound {P : ℕ} : ∀ (cs : RForest) (acc : Option ℕ) (s : BState), cs.Payload P →
    (∀ a ∈ acc, a ≤ P + s.1.length) → BareBound P cs.nodes s (cs.bare acc s)
  | .nil, acc, s, _, _ => by
      refine ⟨⟨[], by simp [RForest.bare]⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [RForest.bare, RForest.nodes]
  | .cons t rest, acc, s, ht, hacc => by
      obtain ⟨ht₁, ht₂⟩ := ht
      have h₁ := RTree.bare_bound t acc s ht₁ hacc
      obtain ⟨⟨m, hm⟩, a₂, a₃, a₄, a₅, a₆⟩ := h₁
      have h₂ := RForest.bare_bound rest acc (t.bare acc s).2 ht₂ (fun a h' => by
        have := hacc a h'
        rw [hm, List.length_append]; omega)
      obtain ⟨⟨m', hm'⟩, b₂, b₃, b₄, b₅, b₆⟩ := h₂
      have hl : (RForest.bare acc rest (t.bare acc s).2).2.1.length ≥ (t.bare acc s).2.1.length := by
        rw [hm', List.length_append]; omega
      simp only [RForest.bare, RForest.nodes, BareBound]
      refine ⟨⟨m ++ m', by rw [hm', hm, List.append_assoc]⟩, by omega, by omega, by omega, ?_, ?_⟩
      · simp only [List.map_append, List.sum_append]; omega
      · intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · exact (a₆ u hu).mono (by omega)
        · exact b₆ u hu
end

end SymPlGH.Paper.Section14Record
