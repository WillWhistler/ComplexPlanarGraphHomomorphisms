module

public import SymPlGH.Paper.Section14RecordMoveM2DenotesReadouts
public import SymPlGH.Paper.Section14RecordMoveM2InvProgram
public import SymPlGH.Paper.Section14RecordPlusExpand
public import SymPlGH.Paper.Section14RecordPlusWords
public import SymPlGH.Paper.Section14RecordMoveM2Word
public import SymPlGH.Paper.Section14RecordNormRecList
public import SymPlGH.Paper.Section14RecordNormRec

/-!
# The nodes of the readout leaves are split by their absorbed crossings (Lemma 14.40)

A readout leaf with `d` absorbed crossings stands on a node `X^∨ Z X` written `cat (cat _ Z) X`, where `Z` is the node
of the readout with `d - 1` absorbed crossings, down to the node of the listed readout (`ReadoutShape`). This is how
the normal form writes the node of an absorption (`absorbNodes`, `readoutShape_absorb`), and the expansion reads the
readout leaf through it (`readoutSplit`, `PlusCatalogue.ReadoutCovered`). `Record.ReadoutsSplit r`: every readout leaf of
the trees of the record has this shape. It holds for a readout leaf without absorbed crossings
(`readoutsSplit_readout_zero`), passes to a grown program (`Record.readoutsSplit_append`), to trees whose readout
leaves are readout leaves of the old trees (`Record.readoutsSplit_of_leaves`), and through the normal form of a tree
(`RTree.readoutsSplit_norm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The node of a readout leaf with `d` absorbed crossings is split**: for `d + 1`, the node `p` is
`cat (cat _ z) x` with the string `X^∨ Z X` of the strings `X`, `Z` of the nodes `x`, `z`, and `z` is split for `d`. -/
def ReadoutShape (ws : WordProgram) : ℕ → ℕ → Prop
  | 0, _ => True
  | d + 1, p => ∃ x z, readoutSplit ws p = some (x, z) ∧ x < ws.length ∧ z < ws.length ∧
      ws.word p = WordNode.dualWord (ws.word x) ++ ws.word z ++ ws.word x ∧ ReadoutShape ws d z

theorem readoutShape_zero (ws : WordProgram) (p : ℕ) : ReadoutShape ws 0 p := trivial

theorem readoutShape_succ (ws : WordProgram) (d p : ℕ) :
    ReadoutShape ws (d + 1) p ↔ ∃ x z, readoutSplit ws p = some (x, z) ∧ x < ws.length ∧ z < ws.length ∧
      ws.word p = WordNode.dualWord (ws.word x) ++ ws.word z ++ ws.word x ∧ ReadoutShape ws d z := Iff.rfl

theorem getD_append_lt_rs (ws more : WordProgram) {i : ℕ} (hi : i < ws.length) :
    (ws ++ more).getD i .empty = ws.getD i .empty := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- **A split node stays split in a grown program.** -/
theorem readoutShape_append (ws more : WordProgram) : ∀ (d p : ℕ), p < ws.length → ReadoutShape ws d p →
    ReadoutShape (ws ++ more) d p
  | 0, _, _, _ => trivial
  | d + 1, p, hp, ⟨x, z, hs, hx, hz, hw, hr⟩ => by
    refine ⟨x, z, ?_, by simp; omega, by simp; omega, ?_, readoutShape_append ws more d z hz hr⟩
    · unfold readoutSplit at hs ⊢
      rw [getD_append_lt_rs ws more hp]
      revert hs
      cases hc : ws.getD p .empty with
      | cat l y =>
        intro hs
        simp only at hs ⊢
        by_cases hl : l < ws.length
        · rw [getD_append_lt_rs ws more hl]; exact hs
        · rw [List.getD_eq_default _ _ (by omega)] at hs; simp at hs
      | _ => intro hs; simp at hs
    · rw [WordProgram.word_append _ _ hp, WordProgram.word_append _ _ hx, WordProgram.word_append _ _ hz]
      exact hw

/-! ## Trees and records -/

/-- **The readout leaves of a tree are split**, their nodes on the program. -/
def RTree.ReadoutsSplit (ws : WordProgram) (t : RTree) : Prop :=
  ∀ o ∈ t.readoutLeaves, o.2.2.1 < ws.length ∧ ReadoutShape ws o.2.2.2 o.2.2.1

/-- **The readout leaves of the trees of a record are split.** -/
def Record.ReadoutsSplit (r : Record) : Prop := ∀ t ∈ r.trees, t.ReadoutsSplit r.program

/-- A readout leaf without absorbed crossings on a node of the program is split. -/
theorem readoutsSplit_readout_zero {ws : WordProgram} (key k p : ℕ) (hp : p < ws.length) :
    (RTree.readout key k p 0).ReadoutsSplit ws := by
  intro o ho
  simp only [RTree.readoutLeaves, List.mem_singleton] at ho
  subst ho
  exact ⟨hp, trivial⟩

/-- A tree without readout leaves is split. -/
theorem readoutsSplit_of_nil {ws : WordProgram} {t : RTree} (h : t.readoutLeaves = []) : t.ReadoutsSplit ws := by
  intro o ho; rw [h] at ho; simp at ho

/-- **A tree whose readout leaves are readout leaves of split trees is split.** -/
theorem RTree.readoutsSplit_of_sub {ws : WordProgram} {t : RTree} {T : List RTree}
    (hT : ∀ u ∈ T, u.ReadoutsSplit ws) (h : ∀ o ∈ t.readoutLeaves, ∃ u ∈ T, o ∈ u.readoutLeaves) :
    t.ReadoutsSplit ws := by
  intro o ho
  obtain ⟨u, hu, hou⟩ := h o ho
  exact hT u hu o hou

/-- **A split tree stays split in a grown program.** -/
theorem RTree.readoutsSplit_append {ws : WordProgram} (more : WordProgram) {t : RTree} (h : t.ReadoutsSplit ws) :
    t.ReadoutsSplit (ws ++ more) := by
  intro o ho
  obtain ⟨hp, hs⟩ := h o ho
  exact ⟨by simp; omega, readoutShape_append ws more _ _ hp hs⟩

/-- **A grown program keeps the readout leaves of a record split.** -/
theorem Record.readoutsSplit_append {r r' : Record} (h : r.ReadoutsSplit) (ht : r'.trees = r.trees)
    (hp : ∃ more, r'.program = r.program ++ more) : r'.ReadoutsSplit := by
  obtain ⟨more, hm⟩ := hp
  intro t htr
  rw [ht] at htr
  rw [hm]
  exact RTree.readoutsSplit_append more (h t htr)

/-- **The trees of a record whose readout leaves are readout leaves of the trees of a record with split readout
leaves, over a grown program, are split** (moves, re-rootings and grafts of trees, the renaming of their keys). -/
theorem Record.readoutsSplit_of_leaves {r r' : Record} (h : r.ReadoutsSplit)
    (hp : ∃ more, r'.program = r.program ++ more)
    (hl : ∀ t ∈ r'.trees, ∀ o ∈ t.readoutLeaves, ∃ u ∈ r.trees, o ∈ u.readoutLeaves) : r'.ReadoutsSplit := by
  obtain ⟨more, hm⟩ := hp
  intro t ht
  rw [hm]
  exact RTree.readoutsSplit_of_sub (fun u hu => RTree.readoutsSplit_append more (h u hu)) (hl t ht)

/-! ## The absorption of a crossing -/

theorem word_absorb_cat (ws : WordProgram) {p z : ℕ} (hp : p < ws.length) (hz : z < ws.length) (inv : Bool) :
    (ws ++ absorbNodes ws p z inv).word (ws.length + 2) =
      if inv then ws.word p ++ ws.word z ++ WordNode.dualWord (ws.word p)
      else WordNode.dualWord (ws.word p) ++ ws.word z ++ ws.word p := by
  have l₀ : (ws ++ [WordNode.dual p]).length = ws.length + 1 := by simp
  have v₀ : (ws ++ [WordNode.dual p]).word ws.length = WordNode.dualWord (ws.word p) := by rw [word_snoc]; rfl
  have vp : (ws ++ [WordNode.dual p]).word p = ws.word p := by rw [WordProgram.word_append _ _ hp]
  have vz : (ws ++ [WordNode.dual p]).word z = ws.word z := by rw [WordProgram.word_append _ _ hz]
  have step : ∀ (n₁ n₂ : WordNode ℕ ℕ), (ws ++ [WordNode.dual p, n₁, n₂]).word (ws.length + 2) =
      n₂.read (fun i => if i = ws.length + 1 then n₁.read (ws ++ [WordNode.dual p]).word
        else (ws ++ [WordNode.dual p]).word i) := by
    intro n₁ n₂
    have e : ws ++ [WordNode.dual p, n₁, n₂] = (ws ++ [WordNode.dual p]) ++ [n₁, n₂] := by simp
    rw [e, show ws.length + 2 = (ws ++ [WordNode.dual p]).length + 1 by simp, word_snoc_two, l₀]
  have hne : p ≠ ws.length + 1 := by omega
  have hne' : ws.length ≠ ws.length + 1 := by omega
  cases inv
  · simp only [absorbNodes, Bool.false_eq_true, ↓reduceIte]
    rw [step]
    simp only [WordNode.read, ↓reduceIte, hne, v₀, vz, vp, List.append_assoc]
  · simp only [absorbNodes, ↓reduceIte]
    rw [step]
    simp only [WordNode.read, ↓reduceIte, hne', v₀, vz, vp, List.append_assoc]

/-- **The node of an absorption is split** (`RTree.crossOn` at a readout leaf): the readout leaf on the node `z` with
`d` absorbed crossings, split, absorbs the crossing by the node `p`; the new node `|ws| + 2` is split for `d + 1`. -/
theorem readoutShape_absorb (ws : WordProgram) {p z : ℕ} (hp : p < ws.length) (hz : z < ws.length) (inv : Bool)
    {d : ℕ} (hs : ReadoutShape ws d z) :
    ReadoutShape (ws ++ absorbNodes ws p z inv) (d + 1) (ws.length + 2) := by
  have hlen : (ws ++ absorbNodes ws p z inv).length = ws.length + 3 := by cases inv <;> simp [absorbNodes]
  have hw := word_absorb_cat ws hp hz inv
  have hz' := readoutShape_append ws (absorbNodes ws p z inv) d z hz hs
  have g₂ : (ws ++ absorbNodes ws p z inv).getD (ws.length + 2) .empty =
      if inv then WordNode.cat (ws.length + 1) ws.length else WordNode.cat (ws.length + 1) p := by
    cases inv <;> simp [absorbNodes, List.getD_eq_getElem?_getD, List.getElem?_append_right]
  have g₁ : (ws ++ absorbNodes ws p z inv).getD (ws.length + 1) .empty =
      if inv then WordNode.cat p z else WordNode.cat ws.length z := by
    cases inv <;> simp [absorbNodes, List.getD_eq_getElem?_getD, List.getElem?_append_right]
  have g₀ : (ws ++ absorbNodes ws p z inv).word ws.length = WordNode.dualWord (ws.word p) := by
    cases inv
    · rw [show ws ++ absorbNodes ws p z false = (ws ++ [WordNode.dual p]) ++
        [WordNode.cat ws.length z, WordNode.cat (ws.length + 1) p] by simp [absorbNodes],
        WordProgram.word_append _ _ (by simp), word_snoc]; rfl
    · rw [show ws ++ absorbNodes ws p z true = (ws ++ [WordNode.dual p]) ++
        [WordNode.cat p z, WordNode.cat (ws.length + 1) ws.length] by simp [absorbNodes],
        WordProgram.word_append _ _ (by simp), word_snoc]; rfl
  cases inv
  · refine ⟨p, z, ?_, by omega, by omega, ?_, hz'⟩
    · unfold readoutSplit; rw [g₂]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [g₁]; simp
    · rw [hw, WordProgram.word_append _ _ hp, WordProgram.word_append _ _ hz]; simp
  · refine ⟨ws.length, z, ?_, by omega, by omega, ?_, hz'⟩
    · unfold readoutSplit; rw [g₂]; simp only [↓reduceIte]; rw [g₁]; simp
    · rw [hw, g₀, dualWord_dualWord, WordProgram.word_append _ _ hz]
      simp

/-! ## The normal form -/

/-- A readout leaf on a split node: the condition of `RTree.ReadoutsSplit` at one leaf. -/
abbrev ReadoutOK (ws : WordProgram) (o : ℕ × ℕ × ℕ × ℕ) : Prop := o.2.2.1 < ws.length ∧ ReadoutShape ws o.2.2.2 o.2.2.1

theorem readoutOK_append {ws : WordProgram} (more : WordProgram) {o : ℕ × ℕ × ℕ × ℕ} (h : ReadoutOK ws o) :
    ReadoutOK (ws ++ more) o :=
  ⟨by simp; omega, readoutShape_append ws more _ _ h.1 h.2⟩

mutual
/-- **The normal form of a tree keeps its readout leaves split**: a readout leaf is kept or absorbs a crossing, on the
node of the absorption (`readoutShape_absorb`). -/
theorem RTree.readoutsSplit_norm : ∀ (t : RTree) (s : WordProgram × ℕ), t.NodesBelow s.1.length →
    t.ReadoutsSplit s.1 → (t.norm s).1.ReadoutsSplit (t.norm s).2.1.1
  | .equality cs, s, hb, h => by
    intro o ho
    simp only [RTree.norm] at ho ⊢
    rw [RTree.readoutLeaves_collapse_m2d] at ho
    exact RForest.readoutsSplit_norm cs s hb (fun o ho => h o (by simpa [RTree.readoutLeaves] using ho)) o ho
  | .crossing key p inv c, s, hb, h => by
    have ih := RTree.readoutsSplit_norm c s hb.2 (fun o ho => h o (by simpa [RTree.readoutLeaves] using ho))
    obtain ⟨m₁, h₁⟩ := RTree.norm_grow c s
    have hps : p < (c.norm s).2.1.1.length := by rw [h₁, List.length_append]; have := hb.1; omega
    intro o ho
    simp only [RTree.norm] at ho ⊢
    rcases RTree.readoutLeaves_crossOn key p inv _ _ o ho with ho' | ⟨kr, k, z, dd, he, rfl⟩
    · obtain ⟨more, hm⟩ := RTree.crossOn_grow key p inv (c.norm s).1 (c.norm s).2.1
      rw [hm]
      exact readoutOK_append more (ih o ho')
    · have hz := ih (kr, k, z, dd) (by rw [he]; simp [RTree.readoutLeaves])
      rw [he]
      simp only [RTree.crossOn]
      exact ⟨by cases inv <;> simp [absorbNodes], readoutShape_absorb _ hps hz.1 inv hz.2⟩
  | .readout key k p d, s, _, h => by simpa [RTree.norm] using h
  | .corner c, s, _, _ => by intro o ho; simp [RTree.norm, RTree.readoutLeaves] at ho

/-- **The normal form of the further legs of an equality tensor keeps their readout leaves split.** -/
theorem RForest.readoutsSplit_norm : ∀ (cs : RForest) (s : WordProgram × ℕ), cs.NodesBelow s.1.length →
    (∀ o ∈ cs.readoutLeaves, ReadoutOK s.1 o) →
    ∀ o ∈ (cs.norm s).1.flatMap RTree.readoutLeaves, ReadoutOK (cs.norm s).2.1.1 o
  | .nil, s, _, _ => by intro o ho; simp [RForest.norm] at ho
  | .cons t rest, s, hb, h => by
    obtain ⟨m₁, h₁⟩ := RTree.norm_grow t s
    obtain ⟨m₂, h₂⟩ := RForest.norm_grow rest (t.norm s).2.1
    have iht := RTree.readoutsSplit_norm t s hb.1
      (fun o ho => h o (by simp [RForest.readoutLeaves, ho]))
    have hbr : rest.NodesBelow (t.norm s).2.1.1.length :=
      RForest.nodesBelow_le (by rw [h₁, List.length_append]; omega) rest hb.2
    have ihr := RForest.readoutsSplit_norm rest (t.norm s).2.1 hbr
      (fun o ho => by
        rw [h₁]; exact readoutOK_append m₁ (h o (by simp [RForest.readoutLeaves, ho])))
    intro o ho
    simp only [RForest.norm, List.flatMap_append] at ho ⊢
    rcases List.mem_append.mp ho with ho | ho
    · rw [RTree.readoutLeaves_spliceOne] at ho
      rw [h₂]
      exact readoutOK_append m₂ (iht o ho)
    · exact ihr o ho
end

/-- The normal forms of a list of trees, one after the other, are as many as the trees. -/
theorem normList_forall₂_true : ∀ (ts : List RTree) (s : WordProgram × ℕ),
    List.Forall₂ (fun _ _ => True) ts (normList ts s).1
  | [], _ => List.Forall₂.nil
  | _ :: ts, s => List.Forall₂.cons trivial (normList_forall₂_true ts _)

theorem normList_grow_rs : ∀ (ts : List RTree) (s : WordProgram × ℕ), ∃ more, (normList ts s).2.1.1 = s.1 ++ more
  | [], _ => ⟨[], by simp [normList]⟩
  | t :: ts, s => by
    obtain ⟨m₁, h₁⟩ := RTree.norm_grow t s
    obtain ⟨m₂, h₂⟩ := normList_grow_rs ts (t.norm s).2.1
    exact ⟨m₁ ++ m₂, by simp only [normList]; rw [h₂, h₁, List.append_assoc]⟩

/-- **The normal forms of a list of trees keep their readout leaves split**, over the program after all of them. -/
theorem normList_readoutsSplit : ∀ (ts : List RTree) (s : WordProgram × ℕ), (∀ t ∈ ts, t.NodesBelow s.1.length) →
    (∀ t ∈ ts, t.ReadoutsSplit s.1) → ∀ t ∈ (normList ts s).1, t.ReadoutsSplit (normList ts s).2.1.1
  | [], _, _, _ => by intro t ht; simp [normList] at ht
  | t :: ts, s, hb, h => by
    obtain ⟨m₁, h₁⟩ := RTree.norm_grow t s
    obtain ⟨m₂, h₂⟩ := normList_grow_rs ts (t.norm s).2.1
    intro u hu
    simp only [normList, List.mem_cons] at hu ⊢
    rcases hu with rfl | hu
    · rw [h₂]
      exact RTree.readoutsSplit_append m₂
        (RTree.readoutsSplit_norm t s (hb t List.mem_cons_self) (h t List.mem_cons_self))
    · refine normList_readoutsSplit ts _ (fun v hv => ?_) (fun v hv => ?_) u hu
      · rw [h₁]; exact RTree.nodesBelow_le (by simp) v (hb v (List.mem_cons_of_mem _ hv))
      · rw [h₁]; exact RTree.readoutsSplit_append m₁ (h v (List.mem_cons_of_mem _ hv))

/-- **The normal form of the trees of a record keeps their readout leaves split.** -/
theorem Record.readoutsSplit_normRec {r : Record} (hb : ∀ t ∈ r.trees, t.NodesBelow r.program.length)
    (h : r.ReadoutsSplit) : (normRec r).ReadoutsSplit := by
  intro t ht
  rw [(normRec_fill r (normList_forall₂_true r.trees (r.program, r.normKey))).2.2] at ht
  exact normList_readoutsSplit r.trees (r.program, r.normKey) hb h t ht

end SymPlGH.Paper.Section14Record
