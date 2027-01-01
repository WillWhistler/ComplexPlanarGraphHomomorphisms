module

public import SymPlGH.Paper.Section14RecordDenotes

/-!
# The string of a stretch on the program (proof of Lemma 14.23)

When a corner is carried past a stretch, the string of the stretch is formed from the strings of its hanging trees,
and when the leg of a vertex is crossed by a hanging tree, by the string of that tree. A string read round a tree is
its contour: for a crossing the dual of its string on the near side, the contour of its subtree, its string on the far
side; for a readout leaf the string of its node (`RTree.contour`, a list of nodes with their orientation). The program
writes one concatenation for each item of the contour and a dual for each item read against its node (`pushAll`,
built on `pushNodeS`), and the written node reads the string of the contour (`pushAll_spec`). The contour reads the
word of the tree of the diagram when every readout leaf reads the string of its node (`RTree.word_toCTree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## One more item at the front of a string -/

theorem backwardS_snoc {ws : WordProgram} (hB : Backward ws) {n : WordNode ℕ ℕ}
    (hc : ∀ x y, n = .cat x y → x < ws.length ∧ y < ws.length) (hd : ∀ x, n = .dual x → x < ws.length) :
    Backward (ws ++ [n]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases h : i < ws.length
  · rw [List.getElem_append_left h]
    have := hB i h
    split at this <;> simp_all
  · obtain rfl : i = ws.length := by omega
    rw [List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    rcases n with _ | _ | ⟨x, y⟩ | x
    · trivial
    · trivial
    · exact hc x y rfl
    · exact hd x rfl

theorem backwardS_snoc_cat {ws : WordProgram} (hB : Backward ws) {x y : ℕ} (hx : x < ws.length)
    (hy : y < ws.length) : Backward (ws ++ [.cat x y]) :=
  backwardS_snoc hB (fun _ _ h => by cases h; exact ⟨hx, hy⟩) (fun _ h => by cases h)

theorem backwardS_snoc_dual {ws : WordProgram} (hB : Backward ws) {x : ℕ} (hx : x < ws.length) :
    Backward (ws ++ [.dual x]) :=
  backwardS_snoc hB (fun _ _ h => by cases h) (fun _ h => by cases h; exact hx)

theorem backwardS_absorbNodes {ws : WordProgram} (hB : Backward ws) {p z : ℕ} (hp : p < ws.length)
    (hz : z < ws.length) (inv : Bool) : Backward (ws ++ absorbNodes ws p z inv) := by
  have h₁ := backwardS_snoc_dual hB hp
  have l₁ : (ws ++ [WordNode.dual p]).length = ws.length + 1 := by simp
  cases inv
  · have h₂ := backwardS_snoc_cat h₁ (x := ws.length) (y := z) (by omega) (by omega)
    have l₂ : (ws ++ [WordNode.dual p] ++ [WordNode.cat ws.length z]).length = ws.length + 2 := by simp
    have h₃ := backwardS_snoc_cat h₂ (x := ws.length + 1) (y := p) (by omega) (by omega)
    simpa [absorbNodes] using h₃
  · have h₂ := backwardS_snoc_cat h₁ (x := p) (y := z) (by omega) (by omega)
    have l₂ : (ws ++ [WordNode.dual p] ++ [WordNode.cat p z]).length = ws.length + 2 := by simp
    have h₃ := backwardS_snoc_cat h₂ (x := ws.length + 1) (y := ws.length) (by omega) (by omega)
    simpa [absorbNodes] using h₃

/-! ## One more crossing below a stack -/

/-- The string of the stack of a leg, read on the program: empty without a stack. -/
def accWordS (ws : WordProgram) : Option ℕ → Word
  | none => []
  | some P => ws.word P

/-- **The node of the string of a stack after one more crossing below it**: the crossing by the node `p` (by the
inverse passage when `inv`) is innermost, its string first; a dual is written for the inverse passage, and a
concatenation when the stack was not empty. -/
def pushNodeS (ws : WordProgram) : Option ℕ → ℕ → Bool → ℕ × WordProgram
  | none, p, false => (p, ws)
  | none, p, true => (ws.length, ws ++ [.dual p])
  | some P, p, false => (ws.length, ws ++ [.cat p P])
  | some P, p, true => (ws.length + 1, ws ++ [.dual p, .cat ws.length P])

theorem pushNodeS_spec {ws : WordProgram} (hB : Backward ws) (acc : Option ℕ) {p : ℕ} (inv : Bool)
    (hp : p < ws.length) (hacc : ∀ P, acc = some P → P < ws.length) :
    (∃ more, (pushNodeS ws acc p inv).2 = ws ++ more) ∧ Backward (pushNodeS ws acc p inv).2 ∧
      (pushNodeS ws acc p inv).1 < (pushNodeS ws acc p inv).2.length ∧
      (pushNodeS ws acc p inv).2.word (pushNodeS ws acc p inv).1 = crossWord ws p inv ++ accWordS ws acc ∧
      (pushNodeS ws acc p inv).2.length ≤ ws.length + 2 := by
  rcases acc with _ | P <;> cases inv
  · exact ⟨⟨[], by simp [pushNodeS]⟩, hB, hp, by simp [pushNodeS, crossWord, accWordS], by simp [pushNodeS]⟩
  · refine ⟨⟨_, rfl⟩, backwardS_snoc_dual hB hp, by simp [pushNodeS], ?_, by simp [pushNodeS]⟩
    simp [pushNodeS, word_snoc, WordNode.read, crossWord, accWordS]
  · have hP := hacc P rfl
    refine ⟨⟨_, rfl⟩, backwardS_snoc_cat hB hp hP, by simp [pushNodeS], ?_, by simp [pushNodeS]⟩
    simp [pushNodeS, word_snoc, WordNode.read, crossWord, accWordS]
  · have hP := hacc P rfl
    have h₁ := backwardS_snoc_dual hB hp
    have h₂ := backwardS_snoc_cat h₁ (x := ws.length) (y := P) (by simp) (by simp; omega)
    have e : ws ++ [WordNode.dual p, WordNode.cat ws.length P] = (ws ++ [.dual p]) ++ [.cat ws.length P] := by simp
    refine ⟨⟨_, rfl⟩, by simpa [pushNodeS] using h₂, by simp [pushNodeS], ?_, by simp [pushNodeS]⟩
    have w₁ : (ws ++ [WordNode.dual p]).word ws.length = WordNode.dualWord (ws.word p) := by
      rw [word_snoc]; rfl
    have w₂ : (ws ++ [WordNode.dual p]).word P = ws.word P := WordProgram.word_append ws _ hP
    have w₃ : ((ws ++ [WordNode.dual p]) ++ [WordNode.cat ws.length P]).word (ws ++ [WordNode.dual p]).length =
        (ws ++ [WordNode.dual p]).word ws.length ++ (ws ++ [WordNode.dual p]).word P := by
      rw [word_snoc]; rfl
    have l₁ : (ws ++ [WordNode.dual p]).length = ws.length + 1 := by simp
    simp only [pushNodeS, e]
    rw [← l₁, w₃, w₁, w₂]
    rfl

/-! ## The contour of a tree -/

mutual
/-- **The contour of a tree of the record**: the nodes of the program met round it, each with its orientation
(`true` for the dual), the string of the contour being the concatenation of `crossWord` of its items. -/
def RTree.contour : RTree → List (ℕ × Bool)
  | .equality cs => cs.contour
  | .crossing _ p inv c => (p, !inv) :: (c.contour ++ [(p, inv)])
  | .readout _ _ p _ => [(p, false)]
  | .corner _ => []

/-- The contour of a forest. -/
def RForest.contour : RForest → List (ℕ × Bool)
  | .nil => []
  | .cons t rest => t.contour ++ rest.contour
end

/-- The string of a list of items. -/
def itemsString (ws : WordProgram) (l : List (ℕ × Bool)) : Word := l.flatMap fun x => crossWord ws x.1 x.2

mutual
/-- Every readout leaf of a tree reads the string of its node. -/
def RTree.ReadoutWords (K : StrandKit) (ws : WordProgram) (nm : Naming) : RTree → Prop
  | .equality cs => cs.ReadoutWords K ws nm
  | .crossing _ _ _ c => c.ReadoutWords K ws nm
  | .readout key k p d => ((RTree.readout key k p d).toCTree ws nm).word K = ws.word p
  | .corner _ => True

/-- Every readout leaf of a forest reads the string of its node. -/
def RForest.ReadoutWords (K : StrandKit) (ws : WordProgram) (nm : Naming) : RForest → Prop
  | .nil => True
  | .cons t rest => t.ReadoutWords K ws nm ∧ rest.ReadoutWords K ws nm
end

theorem crossWord_not' (ws : WordProgram) (p : ℕ) (inv : Bool) :
    crossWord ws p (!inv) = WordNode.dualWord (crossWord ws p inv) := by
  cases inv <;> simp [crossWord, WordNode.dualWord, List.map_reverse, List.map_map, Function.comp_def]

mutual
/-- **The word of the tree of the diagram is the string of the contour.** -/
theorem RTree.word_toCTree (K : StrandKit) (ws : WordProgram) (nm : Naming) :
    ∀ t : RTree, t.ReadoutWords K ws nm → (t.toCTree ws nm).word K = itemsString ws t.contour
  | .equality cs, h => by
    simp only [RTree.toCTree, CTree.word, RTree.contour]
    exact RForest.word_toCForest K ws nm cs h
  | .crossing key p inv c, h => by
    simp only [RTree.toCTree, CTree.word, RTree.contour, itemsString, List.flatMap_cons, List.flatMap_append,
      List.flatMap_nil, List.append_nil, crossWord_not']
    rw [RTree.word_toCTree K ws nm c h]
    simp [itemsString]
  | .readout key k p d, h => by
    have h' : ((RTree.readout key k p d).toCTree ws nm).word K = ws.word p := h
    simpa [RTree.contour, itemsString, crossWord] using h'
  | .corner c, _ => rfl

/-- The word of the forest of the diagram is the string of its contour. -/
theorem RForest.word_toCForest (K : StrandKit) (ws : WordProgram) (nm : Naming) :
    ∀ cs : RForest, cs.ReadoutWords K ws nm → (cs.toCForest ws nm).word K = itemsString ws cs.contour
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [RForest.toCForest, CForest.word, RForest.contour, itemsString, List.flatMap_append]
    rw [RTree.word_toCTree K ws nm t h.1, RForest.word_toCForest K ws nm rest h.2]
    rfl
end

/-! ## Writing a string -/

/-- **The nodes of the string of a list of items**, written from the last item: one concatenation for each item but
the last, and a dual for each item read against its node. The node is `none` for the empty list. -/
def pushAll (ws : WordProgram) : List (ℕ × Bool) → Option ℕ × WordProgram
  | [] => (none, ws)
  | x :: xs => (some (pushNodeS (pushAll ws xs).2 (pushAll ws xs).1 x.1 x.2).1,
      (pushNodeS (pushAll ws xs).2 (pushAll ws xs).1 x.1 x.2).2)

/-- **The written string**: the program grows, stays backward, by at most two nodes for each item, and the node
written reads the string of the items. -/
theorem pushAll_spec {ws : WordProgram} (hB : Backward ws) :
    ∀ (l : List (ℕ × Bool)), (∀ x ∈ l, x.1 < ws.length) →
      (∃ more, (pushAll ws l).2 = ws ++ more) ∧ Backward (pushAll ws l).2 ∧
        (∀ P, (pushAll ws l).1 = some P → P < (pushAll ws l).2.length) ∧
        accWordS (pushAll ws l).2 (pushAll ws l).1 = itemsString ws l ∧
        (pushAll ws l).2.length ≤ ws.length + 2 * l.length
  | [], _ => ⟨⟨[], by simp [pushAll]⟩, hB, by simp [pushAll], by simp [pushAll, accWordS, itemsString], by simp [pushAll]⟩
  | x :: xs, hl => by
    obtain ⟨⟨more, hm⟩, hB', hacc, hw, hlen⟩ := pushAll_spec hB xs fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hx : x.1 < (pushAll ws xs).2.length := by
      rw [hm, List.length_append]; have := hl x List.mem_cons_self; omega
    obtain ⟨⟨more', hm'⟩, hB'', hlt, hw', hlen'⟩ := pushNodeS_spec hB' (pushAll ws xs).1 x.2 hx hacc
    refine ⟨⟨more ++ more', by simp only [pushAll]; rw [hm', hm, List.append_assoc]⟩, hB'', ?_, ?_, ?_⟩
    · intro P hP
      simp only [pushAll, Option.some.injEq] at hP
      subst hP
      exact hlt
    · simp only [pushAll, accWordS]
      rw [hw', hw]
      have : crossWord (pushAll ws xs).2 x.1 x.2 = crossWord ws x.1 x.2 := by
        rw [hm]; simp only [crossWord]; rw [WordProgram.word_append ws more (hl x List.mem_cons_self)]
      rw [this]
      simp [itemsString]
    · simp only [pushAll, List.length_cons]
      omega

end SymPlGH.Paper.Section14Record
