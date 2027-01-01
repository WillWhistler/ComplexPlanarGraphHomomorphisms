module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxItems
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxChain
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksFreshPorts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksTreeTarget

/-!
# Items with the same ports below a cutoff (Lemma 14.40, (R3); Lemma 14.22)

Two items of nodes are alike below `n₀` (`ItemSim`) when they read the same word, their ports have as many letters,
and every node below `n₀` occurs in them at the same places. The node written for an entry of a contour (the node of
the entry, or its dual written after the program, `slNearNode`) is alike to the dual of the entry, and its dual to the
entry (`nearNode_sim`), for every list of entries written one after the other (`slRegroupNodes_sim`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (n₀ : ℕ)

/-- **Two items of nodes alike below `n₀`**: the same word, ports with as many letters, and the same occurrences of
every node below `n₀`. -/
def ItemSim (a b : Item) : Prop :=
  a.word ws = b.word ws ∧ ∃ i bi j bj, a = Item.node i bi ∧ b = Item.node j bj ∧
    Cat.plen ws (Cat.flatAddr ws i, bi) = Cat.plen ws (Cat.flatAddr ws j, bj) ∧
    ∀ q, q < n₀ → portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws i, bi) =
      portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws j, bj)

variable {Cat ws n₀}

theorem ItemSim.refl_node (i : ℕ) (b : Bool) : ItemSim Cat ws n₀ (Item.node i b) (Item.node i b) :=
  ⟨rfl, i, b, i, b, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem ItemSim.word {a b : Item} (h : ItemSim Cat ws n₀ a b) : a.word ws = b.word ws := h.1

theorem map_map_flip_id {L lQ : ℕ} (X : List (ℕ × Bool)) (hX : ∀ kd ∈ X, kd.1 + lQ ≤ L) :
    (X.map fun kd => (L - kd.1 - lQ, !kd.2)).map (fun kd => (L - kd.1 - lQ, !kd.2)) = X := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id X]
  refine List.map_congr_left fun kd hkd => ?_
  have := hX kd hkd
  simp only [Function.comp_apply, Bool.not_not, id_eq]
  ext
  · simp only; omega
  · rfl

/-- **The node written for an entry is alike to the dual of the entry, and its dual to the entry.** -/
theorem nearNode_sim (hF : Cat.FlatCat) {R : Record} (hB : Backward R.program) (W : WordProgram) {p : ℕ}
    (hp : p < W.length) (b : Bool) (hext : ∃ more, R.program = (slNearNode W p b).2 ++ more)
    (hn₀ : n₀ ≤ W.length) :
    ItemSim Cat R.program n₀ (Item.node (slNearNode W p b).1 false) (Item.node p (!b)) ∧
      ItemSim Cat R.program n₀ (Item.node (slNearNode W p b).1 true) (Item.node p b) := by
  obtain ⟨hgl, hgw⟩ := word_slNearNode (R := R) W hp b hext
  cases b
  · -- the dual of the node written after the program
    set g := (slNearNode W p false).1 with hg
    have hg' : g = W.length := rfl
    obtain ⟨more, hm⟩ := hext
    have hpl : p < R.program.length := by rw [hm]; simp [slNearNode]; omega
    have hd : R.program.getD g .empty = .dual p := by
      rw [hm, hg']
      simp [slNearNode, List.getD_eq_getElem?_getD, List.getElem?_append_left, List.getElem?_append_right]
    have hw₁ : (Item.node g false).word R.program = (Item.node p true).word R.program := by
      simp only [Item.word]; rw [hgw]; rfl
    have hw₂ : (Item.node g true).word R.program = (Item.node p false).word R.program := by
      simp only [Item.word]; rw [hgw]; simp [crossWord, dualWord_dualWord]
    have hb : Cat.bLam R.program g = Cat.bLam R.program p := by
      rw [← lamW_crossWord (Cat := Cat) hgl false, ← lamW_crossWord (Cat := Cat) hpl false]
      simp only [crossWord, Bool.false_eq_true, ↓reduceIte]
      rw [hgw, lamW_dual]; rfl
    have hpl₁ : Cat.plen R.program (Cat.flatAddr R.program g, false) =
        Cat.plen R.program (Cat.flatAddr R.program p, true) := by
      rw [plen_flat_bLam, plen_flat_bLam, hb]
    have hpl₂ : Cat.plen R.program (Cat.flatAddr R.program g, true) =
        Cat.plen R.program (Cat.flatAddr R.program p, false) := by
      rw [plen_flat_bLam, plen_flat_bLam, hb]
    have hocc₁ : ∀ q, q < n₀ → portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q)
        (Cat.flatAddr R.program g, false) =
        portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q) (Cat.flatAddr R.program p, true) := by
      intro q hq
      have hqg : g ≠ q := by rw [hg']; omega
      rw [(hF R.program hB g hgl q (by omega)).2.1 p hd, if_neg hqg, List.nil_append]
    have hlen : ((Cat.plusProgram R.program).word (Cat.flatAddr R.program g)).length =
        ((Cat.plusProgram R.program).word (Cat.flatAddr R.program p)).length := by
      have e₁ := hb; unfold PlusCatalogue.bLam at e₁; simpa [portWordAt] using e₁
    refine ⟨⟨hw₁, g, false, p, true, rfl, rfl, hpl₁, hocc₁⟩, ⟨hw₂, g, true, p, false, rfl, rfl, hpl₂, fun q hq => ?_⟩⟩
    rw [portOccs_true_eq, hocc₁ q hq, portOccs_true_eq, hlen]
    refine map_map_flip_id _ fun kd hkd => ?_
    rw [portOccs_false] at hkd
    exact subOcc_inside _ _ _ kd hkd
  · exact ⟨ItemSim.refl_node _ _, ItemSim.refl_node _ _⟩

/-- **The nodes written for a list of entries are alike to their duals, and their duals to the entries.** -/
theorem slRegroupNodes_sim (hF : Cat.FlatCat) {R : Record} (hB : Backward R.program) :
    ∀ (E : List (ℕ × Bool)) (W : WordProgram), (∀ x ∈ E, x.1 < W.length) →
      (∃ more, R.program = (slRegroupNodes W E).2 ++ more) → n₀ ≤ W.length →
      List.Forall₂ (fun g x => ItemSim Cat R.program n₀ (Item.node g false) (Item.node x.1 (!x.2)) ∧
        ItemSim Cat R.program n₀ (Item.node g true) (Item.node x.1 x.2)) (slRegroupNodes W E).1 E
  | [], _, _, _, _ => by simp [slRegroupNodes]
  | x :: xs, W, hx, hext, hn₀ => by
    obtain ⟨m, hm⟩ := slRegroupNodes_grow_np (slNearNode W x.1 x.2).2 xs
    obtain ⟨more, hmore⟩ := hext
    simp only [slRegroupNodes] at hmore ⊢
    have hlen : W.length ≤ (slNearNode W x.1 x.2).2.length := by unfold slNearNode; split <;> simp
    refine .cons (nearNode_sim hF hB W (hx x List.mem_cons_self) x.2 ⟨m ++ more, by rw [hmore, hm, List.append_assoc]⟩
      hn₀) ?_
    exact slRegroupNodes_sim hF hB xs _ (fun y hy => lt_of_lt_of_le (hx y (List.mem_cons_of_mem _ hy)) hlen)
      ⟨more, hmore⟩ (le_trans hn₀ hlen)

end SymPlGH.Paper.Section14Record
