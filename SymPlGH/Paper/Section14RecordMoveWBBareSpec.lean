module

public import SymPlGH.Paper.Section14RecordMoveWBBare

/-!
# The cleared tree of a record is the normal form of its tree of the diagram (Theorem 14.10, clearing)

Clearing a tree moves every crossing down to the leaves below it (`RTree.bare`). The tree of the diagram goes to its
normal form (`Pushes`): one COPY vertex over chains, a stack of strips above each leaf, in contour order, with fresh
names at the gaps between consecutive chains. Every chain of the record agrees with the chain of the diagram, under a
naming that differs from the given one only at the fresh key of the chain (`RTree.bare_spec`): a corner leaf below a
stack carries one crossing by its string, and a readout leaf below a stack has absorbed it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-! ## Facts that survive appending nodes to the program -/

mutual
theorem RTree.nodesBelow_mono {b b' : ℕ} (hb : b ≤ b') : ∀ t : RTree, t.NodesBelow b → t.NodesBelow b'
  | .equality cs, h => RForest.nodesBelow_mono hb cs h
  | .crossing _ _ _ c, h => ⟨by have := h.1; omega, RTree.nodesBelow_mono hb c h.2⟩
  | .readout _ _ _ _, h => by simp only [RTree.NodesBelow] at h ⊢; omega
  | .corner _, _ => trivial

theorem RForest.nodesBelow_mono {b b' : ℕ} (hb : b ≤ b') : ∀ cs : RForest, cs.NodesBelow b → cs.NodesBelow b'
  | .nil, _ => trivial
  | .cons t rest, h => ⟨RTree.nodesBelow_mono hb t h.1, RForest.nodesBelow_mono hb rest h.2⟩
end

mutual
theorem RTree.readoutsFit_append (ws more : WordProgram) (hB : Backward ws) :
    ∀ t : RTree, t.NodesBelow ws.length → t.ReadoutsFit ws → t.ReadoutsFit (ws ++ more)
  | .equality cs, hn, hf => RForest.readoutsFit_append ws more hB cs hn hf
  | .crossing _ _ _ c, hn, hf => RTree.readoutsFit_append ws more hB c hn.2 hf
  | .readout _ _ p d, hn, hf => by
    simp only [RTree.ReadoutsFit, RTree.NodesBelow] at hn hf ⊢
    rw [peel_append ws more hB d p hn, WordProgram.word_append ws more hn]
    exact hf
  | .corner _, _, _ => trivial

theorem RForest.readoutsFit_append (ws more : WordProgram) (hB : Backward ws) :
    ∀ cs : RForest, cs.NodesBelow ws.length → RTree.ReadoutsFit ws (.equality cs) →
      RTree.ReadoutsFit (ws ++ more) (.equality cs)
  | .nil, _, _ => trivial
  | .cons t rest, hn, hf => ⟨RTree.readoutsFit_append ws more hB t hn.1 hf.1,
      RForest.readoutsFit_append ws more hB rest hn.2 hf.2⟩
end

/-! ## Stacks on the program -/

/-- **The stack of a leg on the program**: no stack and no node, or a stack whose string is the node. -/
def AccOK (ws : WordProgram) : Option ℕ → StripStack → Prop
  | none, ps => ps = []
  | some P, ps => ps ≠ [] ∧ P < ws.length ∧ ws.word P = stackWord ps

theorem accOK_append {ws : WordProgram} {acc : Option ℕ} {ps : StripStack} (h : AccOK ws acc ps)
    (more : WordProgram) : AccOK (ws ++ more) acc ps := by
  rcases acc with _ | P
  · exact h
  · exact ⟨h.1, by have := h.2.1; simp; omega, by rw [WordProgram.word_append ws more h.2.1]; exact h.2.2⟩

theorem accWord_of_accOK {ws : WordProgram} {acc : Option ℕ} {ps : StripStack} (h : AccOK ws acc ps) :
    accWord ws acc = stackWord ps := by
  rcases acc with _ | P
  · cases h; rfl
  · exact h.2.2

theorem stackWord_append : ∀ (ps : StripStack) (x : Word × List ℕ × List ℕ),
    stackWord (ps ++ [x]) = x.1 ++ stackWord ps
  | [], (W, a, b) => by simp [stackWord]
  | (W', a', b') :: ps, x => by
    simp only [List.cons_append, stackWord, stackWord_append ps x, List.append_assoc]

theorem stackWord_left : ∀ (ps : StripStack) (block : List (List ℕ × List ℕ)), ps.length = block.length →
    stackWord (stackLeft ps block) = stackWord ps
  | [], [], _ => rfl
  | (W, a, b) :: ps, gp :: gs, h => by
    have := stackWord_left ps gs (by simpa using h)
    simp only [stackWord, stackLeft] at this ⊢
    rw [this]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem stackWord_right : ∀ (ps : StripStack) (block : List (List ℕ × List ℕ)), ps.length = block.length →
    stackWord (stackRight ps block) = stackWord ps
  | [], [], _ => rfl
  | (W, a, b) :: ps, gp :: gs, h => by
    have := stackWord_right ps gs (by simpa using h)
    simp only [stackWord, stackRight] at this ⊢
    rw [this]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem stackLeft_ne : ∀ (ps : StripStack) (block : List (List ℕ × List ℕ)), ps.length = block.length → ps ≠ [] →
    stackLeft ps block ≠ []
  | x :: ps, gp :: gs, _, _ => by simp [stackLeft]
  | [], _, _, h => absurd rfl h
  | _ :: _, [], h, _ => by simp at h

theorem stackRight_ne : ∀ (ps : StripStack) (block : List (List ℕ × List ℕ)), ps.length = block.length → ps ≠ [] →
    stackRight ps block ≠ []
  | x :: ps, gp :: gs, _, _ => by simp [stackRight]
  | [], _, _, h => absurd rfl h
  | _ :: _, [], h, _ => by simp at h

theorem stackLeft_nil : ∀ block : List (List ℕ × List ℕ), stackLeft [] block = []
  | [] => rfl
  | _ :: _ => rfl

theorem stackRight_nil : ∀ block : List (List ℕ × List ℕ), stackRight [] block = []
  | [] => rfl
  | _ :: _ => rfl

theorem sidesOK_left {ps : StripStack} {block : List (List ℕ × List ℕ)}
    (hf : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps block) (h : SidesOK ps) :
    SidesOK (stackLeft ps block) := by
  induction hf with
  | nil => simp [SidesOK, stackLeft]
  | cons hxy _ ih =>
    intro y hy
    simp only [stackLeft, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨(h _ List.mem_cons_self).1, hxy.1⟩
    · exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) y hy

theorem sidesOK_right {ps : StripStack} {block : List (List ℕ × List ℕ)}
    (hf : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps block) (h : SidesOK ps) :
    SidesOK (stackRight ps block) := by
  induction hf with
  | nil => simp [SidesOK, stackRight]
  | cons hxy _ ih =>
    intro y hy
    simp only [stackRight, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨by simpa using hxy.2, (h _ List.mem_cons_self).2⟩
    · exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) y hy

theorem accOK_left {ws : WordProgram} {acc : Option ℕ} {ps : StripStack} {block : List (List ℕ × List ℕ)}
    (hl : ps.length = block.length) (h : AccOK ws acc ps) : AccOK ws acc (stackLeft ps block) := by
  rcases acc with _ | P
  · cases h; exact stackLeft_nil block
  · exact ⟨stackLeft_ne ps block hl h.1, h.2.1, by rw [stackWord_left ps block hl]; exact h.2.2⟩

theorem accOK_right {ws : WordProgram} {acc : Option ℕ} {ps : StripStack} {block : List (List ℕ × List ℕ)}
    (hl : ps.length = block.length) (h : AccOK ws acc ps) : AccOK ws acc (stackRight ps block) := by
  rcases acc with _ | P
  · cases h; exact stackRight_nil block
  · exact ⟨stackRight_ne ps block hl h.1, h.2.1, by rw [stackWord_right ps block hl]; exact h.2.2⟩

/-! ## The naming of a fresh key -/

/-- The naming with the near and far sides of the key `κ` read from two lists. -/
def sideNaming (nm : Naming) (κ : ℕ) (A B : List ℕ) : Naming := fun k s i =>
  if k = κ then (if s = nearSide then A.getD i 0 else if s = farSide then B.getD i 0 else nm k s i) else nm k s i

theorem names_getD (nm : Naming) (κ side : ℕ) (l : List ℕ) (h : ∀ i, nm κ side i = l.getD i 0) :
    names nm κ side 0 l.length = l := by
  simp only [names, Nat.zero_add, h]
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

theorem toCTree_sideNaming (ws : WordProgram) (nm : Naming) (κ P : ℕ) (ps : StripStack) (hs : SidesOK ps)
    (hw : ws.word P = stackWord ps) (c : RTree) (hc : ∀ k ∈ c.keys, k ≠ κ) :
    (RTree.crossing κ P false c).toCTree ws (sideNaming nm κ (stackA ps) (stackB ps)) =
      .strip (stackWord ps) (stackA ps) (stackB ps) (c.toCTree ws nm) := by
  obtain ⟨la, lb⟩ := stack_lengths ps hs
  have hc' : c.toCTree ws (sideNaming nm κ (stackA ps) (stackB ps)) = c.toCTree ws nm :=
    RTree.toCTree_congr ws nm _ c fun k hk => by
      funext s i
      simp [sideNaming, hc k hk]
  have e₁ : names (sideNaming nm κ (stackA ps) (stackB ps)) κ nearSide 0 (stackWord ps).length = stackA ps := by
    rw [← la]; exact names_getD _ _ _ _ fun i => by simp [sideNaming]
  have e₂ : names (sideNaming nm κ (stackA ps) (stackB ps)) κ farSide 0 (stackWord ps).length = stackB ps := by
    rw [← lb]; exact names_getD _ _ _ _ fun i => by simp [sideNaming, nearSide, farSide]
  simp only [RTree.toCTree, crossWord, Bool.false_eq_true, ↓reduceIte, hw, hc', e₁, e₂]

theorem forall₂_append' {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β} {m₁ : List α} {m₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ R m₁ m₂ →
      List.Forall₂ R (l₁ ++ m₁) (l₂ ++ m₂)
  | [], [], _, _, .nil, h => h
  | _ :: _, _ :: _, _, _, .cons h₁ h₂, h => .cons h₁ (forall₂_append' h₂ h)

theorem RForest.bare_cons (acc : Option ℕ) (t : RTree) (rest : RForest) (s : BState) :
    RForest.bare acc (.cons t rest) s =
      ((t.bare acc s).1 ++ (rest.bare acc (t.bare acc s).2).1, (rest.bare acc (t.bare acc s).2).2) := by
  rw [RForest.bare]

/-! ## The counts of the clearing -/

theorem pushNode_length (ws : WordProgram) (acc : Option ℕ) (p : ℕ) (inv : Bool) :
    (pushNode ws acc p inv).2.length ≤ ws.length + 2 := by
  rcases acc with _ | P <;> cases inv <;> simp [pushNode]

mutual
/-- **The clearing writes at most two nodes of the program for each crossing and three for each readout leaf**, uses
at most one fresh key for each leaf and equality tensor, and gives one chain for each leaf, with the corner leaves and the readout leaves
of the tree. -/
theorem RTree.bare_counts : ∀ (t : RTree) (acc : Option ℕ) (s : BState),
    (t.bare acc s).2.1.length ≤ s.1.length + 2 * t.crossingKeys.length + 3 * t.readoutKeys.length ∧
      (t.bare acc s).2.2 ≤ s.2 + t.leaves + t.equalities ∧
      ((t.bare acc s).1.map RTree.corners).sum = t.corners ∧
      ((t.bare acc s).1.map fun c => c.readoutKeys.length).sum = t.readoutKeys.length ∧
      ((t.bare acc s).1.map RTree.nodes).sum ≤ 2 * (t.leaves + t.equalities)
  | .equality .nil, none, s => by
    simp [RTree.bare, RTree.crossingKeys, RTree.readoutKeys, RTree.leaves, RTree.corners, RTree.nodes,
      RTree.equalities, RForest.crossingKeys, RForest.readoutKeys, RForest.leaves, RForest.corners, RForest.nodes,
      RForest.equalities]
  | .equality .nil, some P, s => by
    simp [RTree.bare, RTree.crossingKeys, RTree.readoutKeys, RTree.leaves, RTree.corners, RTree.nodes,
      RTree.equalities, RForest.crossingKeys, RForest.readoutKeys, RForest.leaves, RForest.corners, RForest.nodes,
      RForest.equalities]
  | .equality (.cons t rest), acc, s => by
    have := RForest.bare_counts (.cons t rest) acc s
    simp only [RTree.bare, RTree.crossingKeys, RTree.readoutKeys, RTree.leaves, RTree.corners,
      RTree.equalities] at this ⊢
    omega
  | .crossing _ p inv c, acc, s => by
    have h := RTree.bare_counts c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2)
    have hl := pushNode_length s.1 acc p inv
    simp only [RTree.bare, RTree.crossingKeys, RTree.readoutKeys, RTree.leaves, RTree.corners,
      RTree.equalities, List.length_cons] at h ⊢
    refine ⟨by omega, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  | .readout _ _ _ _, none, s => by
    simp [RTree.bare, RTree.readoutKeys, RTree.crossingKeys, RTree.leaves, RTree.corners, RTree.nodes,
      RTree.equalities]
  | .readout _ _ _ _, some P, s => by
    simp [RTree.bare, RTree.readoutKeys, RTree.crossingKeys, RTree.leaves, RTree.corners, RTree.nodes, absorbNodes,
      RTree.equalities]
  | .corner _, none, s => by
    simp [RTree.bare, RTree.readoutKeys, RTree.leaves, RTree.corners, RTree.nodes, RTree.equalities]
  | .corner _, some P, s => by
    simp [RTree.bare, RTree.readoutKeys, RTree.leaves, RTree.corners, RTree.nodes, RTree.crossingKeys,
      RTree.equalities]

/-- The counts of the clearing of a forest. -/
theorem RForest.bare_counts : ∀ (cs : RForest) (acc : Option ℕ) (s : BState),
    (cs.bare acc s).2.1.length ≤ s.1.length + 2 * cs.crossingKeys.length + 3 * cs.readoutKeys.length ∧
      (cs.bare acc s).2.2 ≤ s.2 + cs.leaves + cs.equalities ∧
      ((cs.bare acc s).1.map RTree.corners).sum = cs.corners ∧
      ((cs.bare acc s).1.map fun c => c.readoutKeys.length).sum = cs.readoutKeys.length ∧
      ((cs.bare acc s).1.map RTree.nodes).sum ≤ 2 * (cs.leaves + cs.equalities)
  | .nil, acc, s => by
    simp [RForest.bare, RForest.crossingKeys, RForest.readoutKeys, RForest.leaves, RForest.corners,
      RForest.equalities]
  | .cons t rest, acc, s => by
    have h₁ := RTree.bare_counts t acc s
    have h₂ := RForest.bare_counts rest acc (t.bare acc s).2
    rw [RForest.bare_cons]
    simp only [List.map_append, List.sum_append, RForest.crossingKeys, RForest.readoutKeys, RForest.leaves,
      RForest.corners, RForest.equalities, List.length_append] at h₁ h₂ ⊢
    omega
end

end SymPlGH.Paper.Section14Record
