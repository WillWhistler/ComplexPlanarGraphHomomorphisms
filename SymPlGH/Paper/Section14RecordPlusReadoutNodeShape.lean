module

public import SymPlGH.Paper.Section14RecordPlusReadoutsSplit

/-!
# The nodes of the readout leaves with absorbed crossings (Lemma 14.40)

A readout leaf with `d + 1` absorbed crossings stands on a node `p = cat a x` with `a = cat l z`, where one of `l`, `x`
is the dual of the other (`ReadoutNodeShape`): the absorption of a crossing by the passage writes `dual` of its node
first and reads `X^∨ Z X`, by the inverse passage it reads `X Z X^∨` (`readoutNodeShape_absorb`). The shape stays in a
grown program (`readoutNodeShape_append`), and the normal form of a tree keeps it (`RTree.readoutsNodeShape_norm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The node of a readout leaf with `d` absorbed crossings**: for `d + 1`, the node `p` is `cat a x` with
`a = cat l z`, one of `l`, `x` the dual of the other, and `z` of this shape for `d`; all on the program. -/
def ReadoutNodeShape (ws : WordProgram) : ℕ → ℕ → Prop
  | 0, _ => True
  | d + 1, p => p < ws.length ∧ ∃ a l x z, a < ws.length ∧ l < ws.length ∧ x < ws.length ∧ z < ws.length ∧
      ws.getD p .empty = .cat a x ∧ ws.getD a .empty = .cat l z ∧
      (ws.getD l .empty = .dual x ∨ ws.getD x .empty = .dual l) ∧ ReadoutNodeShape ws d z

/-- **The readout leaves of a tree have the node shape.** -/
def RTree.ReadoutsNodeShape (ws : WordProgram) (t : RTree) : Prop :=
  ∀ o ∈ t.readoutLeaves, ReadoutNodeShape ws o.2.2.2 o.2.2.1

/-- **A node of the shape keeps it in a grown program.** -/
theorem readoutNodeShape_append (ws more : WordProgram) : ∀ (d p : ℕ), ReadoutNodeShape ws d p →
    ReadoutNodeShape (ws ++ more) d p
  | 0, _, _ => trivial
  | d + 1, p, ⟨hp, a, l, x, z, ha, hl, hx, hz, h1, h2, h3, h4⟩ => by
    refine ⟨by simp; omega, a, l, x, z, by simp; omega, by simp; omega, by simp; omega, by simp; omega, ?_, ?_, ?_,
      readoutNodeShape_append ws more d z h4⟩
    · rw [getD_append_lt_rs ws more hp]; exact h1
    · rw [getD_append_lt_rs ws more ha]; exact h2
    · rw [getD_append_lt_rs ws more hl, getD_append_lt_rs ws more hx]; exact h3

theorem RTree.readoutsNodeShape_append {ws : WordProgram} (more : WordProgram) {t : RTree}
    (h : t.ReadoutsNodeShape ws) : t.ReadoutsNodeShape (ws ++ more) := fun o ho =>
  readoutNodeShape_append ws more _ _ (h o ho)

/-- **The node of an absorption has the shape** (`RTree.crossOn` at a readout leaf). -/
theorem readoutNodeShape_absorb (ws : WordProgram) {p z : ℕ} (hp : p < ws.length) (hz : z < ws.length) (inv : Bool)
    {d : ℕ} (hs : ReadoutNodeShape ws d z) :
    ReadoutNodeShape (ws ++ absorbNodes ws p z inv) (d + 1) (ws.length + 2) := by
  have hlen : (ws ++ absorbNodes ws p z inv).length = ws.length + 3 := by cases inv <;> simp [absorbNodes]
  have hz' := readoutNodeShape_append ws (absorbNodes ws p z inv) d z hs
  have g₀ : (ws ++ absorbNodes ws p z inv).getD ws.length .empty = .dual p := by
    cases inv <;> simp [absorbNodes, List.getD_eq_getElem?_getD, List.getElem?_append_right]
  have g₂ : (ws ++ absorbNodes ws p z inv).getD (ws.length + 2) .empty =
      if inv then WordNode.cat (ws.length + 1) ws.length else WordNode.cat (ws.length + 1) p := by
    cases inv <;> simp [absorbNodes, List.getD_eq_getElem?_getD, List.getElem?_append_right]
  have g₁ : (ws ++ absorbNodes ws p z inv).getD (ws.length + 1) .empty =
      if inv then WordNode.cat p z else WordNode.cat ws.length z := by
    cases inv <;> simp [absorbNodes, List.getD_eq_getElem?_getD, List.getElem?_append_right]
  cases inv
  · simp only [Bool.false_eq_true, ↓reduceIte] at g₁ g₂
    exact ⟨by omega, ws.length + 1, ws.length, p, z, by omega, by omega, by omega, by omega, g₂, g₁, .inl g₀, hz'⟩
  · simp only [↓reduceIte] at g₁ g₂
    exact ⟨by omega, ws.length + 1, p, ws.length, z, by omega, by omega, by omega, by omega, g₂, g₁, .inr g₀, hz'⟩

mutual
/-- **The normal form of a tree keeps the node shape of its readout leaves**: a readout leaf is kept or absorbs a
crossing, on the node of the absorption (`readoutNodeShape_absorb`). -/
theorem RTree.readoutsNodeShape_norm : ∀ (t : RTree) (s : WordProgram × ℕ), t.NodesBelow s.1.length →
    t.ReadoutsSplit s.1 → t.ReadoutsNodeShape s.1 → (t.norm s).1.ReadoutsNodeShape (t.norm s).2.1.1
  | .equality cs, s, hb, hS, h => by
    intro o ho
    simp only [RTree.norm] at ho ⊢
    rw [RTree.readoutLeaves_collapse_m2d] at ho
    exact RForest.readoutsNodeShape_norm cs s hb (fun o ho => hS o (by simpa [RTree.readoutLeaves] using ho))
      (fun o ho => h o (by simpa [RTree.readoutLeaves] using ho)) o ho
  | .crossing key p inv c, s, hb, hS, h => by
    have hS' : c.ReadoutsSplit s.1 := fun o ho => hS o (by simpa [RTree.readoutLeaves] using ho)
    have ih := RTree.readoutsNodeShape_norm c s hb.2 hS' (fun o ho => h o (by simpa [RTree.readoutLeaves] using ho))
    have ihS := RTree.readoutsSplit_norm c s hb.2 hS'
    obtain ⟨m₁, h₁⟩ := RTree.norm_grow c s
    have hps : p < (c.norm s).2.1.1.length := by rw [h₁, List.length_append]; have := hb.1; omega
    intro o ho
    simp only [RTree.norm] at ho ⊢
    rcases RTree.readoutLeaves_crossOn key p inv _ _ o ho with ho' | ⟨kr, k, z, dd, he, rfl⟩
    · obtain ⟨more, hm⟩ := RTree.crossOn_grow key p inv (c.norm s).1 (c.norm s).2.1
      rw [hm]
      exact readoutNodeShape_append _ more _ _ (ih o ho')
    · have hz := ih (kr, k, z, dd) (by rw [he]; simp [RTree.readoutLeaves])
      have hzS := ihS (kr, k, z, dd) (by rw [he]; simp [RTree.readoutLeaves])
      rw [he]
      simp only [RTree.crossOn]
      exact readoutNodeShape_absorb _ hps hzS.1 inv hz
  | .readout key k p d, s, _, _, h => by simpa [RTree.norm] using h
  | .corner c, s, _, _, _ => by intro o ho; simp [RTree.norm, RTree.readoutLeaves] at ho

/-- **The normal form of the further legs of an equality tensor keeps the node shape of their readout leaves.** -/
theorem RForest.readoutsNodeShape_norm : ∀ (cs : RForest) (s : WordProgram × ℕ), cs.NodesBelow s.1.length →
    (∀ o ∈ cs.readoutLeaves, ReadoutOK s.1 o) → (∀ o ∈ cs.readoutLeaves, ReadoutNodeShape s.1 o.2.2.2 o.2.2.1) →
    ∀ o ∈ (cs.norm s).1.flatMap RTree.readoutLeaves, ReadoutNodeShape (cs.norm s).2.1.1 o.2.2.2 o.2.2.1
  | .nil, s, _, _, _ => by intro o ho; simp [RForest.norm] at ho
  | .cons t rest, s, hb, hS, h => by
    obtain ⟨m₁, h₁⟩ := RTree.norm_grow t s
    obtain ⟨m₂, h₂⟩ := RForest.norm_grow rest (t.norm s).2.1
    have iht := RTree.readoutsNodeShape_norm t s hb.1
      (fun o ho => hS o (by simp [RForest.readoutLeaves, ho]))
      (fun o ho => h o (by simp [RForest.readoutLeaves, ho]))
    have hbr : rest.NodesBelow (t.norm s).2.1.1.length :=
      RForest.nodesBelow_le (by rw [h₁, List.length_append]; omega) rest hb.2
    have ihr := RForest.readoutsNodeShape_norm rest (t.norm s).2.1 hbr
      (fun o ho => by
        rw [h₁]; exact readoutOK_append m₁ (hS o (by simp [RForest.readoutLeaves, ho])))
      (fun o ho => by
        rw [h₁]; exact readoutNodeShape_append _ m₁ _ _ (h o (by simp [RForest.readoutLeaves, ho])))
    intro o ho
    simp only [RForest.norm, List.flatMap_append] at ho ⊢
    rcases List.mem_append.mp ho with ho | ho
    · rw [RTree.readoutLeaves_spliceOne] at ho
      rw [h₂]
      exact readoutNodeShape_append _ m₂ _ _ (iht o ho)
    · exact ihr o ho
end

end SymPlGH.Paper.Section14Record
