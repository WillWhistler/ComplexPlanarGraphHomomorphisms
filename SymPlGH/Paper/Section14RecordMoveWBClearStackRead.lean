module

public import SymPlGH.Paper.Section14RecordMoveWBClearStems
public import SymPlGH.Paper.Section14RecordMoveClearVertexTrees
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeVerts
public import SymPlGH.Paper.Section14RecordTreeClean

/-!
# Reading the stack on a stem off the state (proof of Theorem 14.10, `Clearing`)

A record tree with the corner leaf `c` on its stem, bare or below one crossing, that has the structure of the cleaned
tree of a state whose first child is a stack `ps` on the leaf `k`: then `c = k`, the stem is bare when the stack has
the empty word, and otherwise the crossing has the word of the stack and its two sides as its legs
(`stem_reads_stack`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

theorem CTree.Merged.leaf_inv {k : ℕ} {X : CTree} (h : CTree.Merged (.leaf k) X) : X = .leaf k := by
  generalize hx : (CTree.leaf k) = x at h
  cases h with
  | leaf => cases hx; rfl
  | decoder => cases hx
  | strip ps c C _ _ _ =>
    cases ps with
    | nil => cases hx
    | cons y _ => obtain ⟨W, a, b⟩ := y; simp [stackWord] at hx
  | copy => cases hx

theorem CTree.Merged.strip_inv {W : Word} {a b : List ℕ} {c X : CTree} (h : CTree.Merged (.strip W a b c) X) :
    ∃ ps C, ps ≠ [] ∧ W = stackWord ps ∧ a = stackA ps ∧ b = stackB ps ∧ X = stackOn ps C ∧ CTree.Merged c C := by
  generalize hx : (CTree.strip W a b c) = x at h
  cases h with
  | leaf => cases hx
  | decoder => cases hx
  | strip ps c' C hne _ hm =>
    simp only [CTree.strip.injEq] at hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
    exact ⟨ps, C, hne, rfl, rfl, rfl, rfl, hm⟩
  | copy => cases hx

theorem CTree.Merged.copy_inv {cs : CForest} {X : CTree} (h : CTree.Merged (.copy cs) X) :
    ∃ CS, X = .copy CS ∧ CForest.MergedF cs CS := by
  generalize hx : (CTree.copy cs) = x at h
  cases h with
  | leaf => cases hx
  | decoder => cases hx
  | strip => cases hx
  | copy cs' CS hm =>
    simp only [CTree.copy.injEq] at hx
    subst hx; exact ⟨CS, rfl, hm⟩

theorem CForest.MergedF.cons_inv {t : CTree} {ts : CForest} {T : CTree} {TS : CForest}
    (h : CForest.MergedF (.cons t ts) (.cons T TS)) (hT : ∀ inner, T ≠ .copy inner) : CTree.Merged t T := by
  generalize hx : (CForest.cons t ts) = x at h
  generalize hy : (CForest.cons T TS) = y at h
  cases h with
  | nil => cases hx
  | cons t' T' ts' TS' hm _ =>
    simp only [CForest.cons.injEq] at hx hy
    obtain ⟨rfl, -⟩ := hx; obtain ⟨rfl, -⟩ := hy; exact hm
  | splice cs inner rest _ _ =>
    simp only [CForest.cons.injEq] at hy
    exact absurd hy.1 (hT inner)

theorem stackOn_leaf_ne_copy' (k : ℕ) (ps : StripStack) (inner : CForest) : stackOn ps (.leaf k) ≠ .copy inner := by
  cases ps with
  | nil => simp [stackOn]
  | cons x ps => obtain ⟨W, a, b⟩ := x; simp [stackOn]

theorem stackOn_leaf_inj_wb : ∀ {P P' : StripStack} {k k' : ℕ}, stackOn P (.leaf k) = stackOn P' (.leaf k') →
    P = P' ∧ k = k'
  | [], [], _, _, h => by simp [stackOn] at h; exact ⟨rfl, h⟩
  | (W, a, b) :: P, (W', a', b') :: P', k, k', h => by
    simp only [stackOn, CTree.strip.injEq] at h
    obtain ⟨h₁, h₂⟩ := stackOn_leaf_inj_wb h.2.2.2
    exact ⟨by rw [h.1, h.2.1, h.2.2.1, h₁], h₂⟩
  | [], _ :: _, _, _, h => by simp [stackOn] at h
  | (W, a, b) :: _, [], _, _, h => by simp [stackOn] at h

theorem stackOn_merged_leaf {ps : StripStack} {k c : ℕ} (h : CTree.Merged (.leaf c) (stackOn ps (.leaf k))) :
    ps = [] ∧ c = k := by
  have := h.leaf_inv
  cases ps with
  | nil => simp [stackOn] at this; exact ⟨rfl, this.symm⟩
  | cons x ps => obtain ⟨W, a, b⟩ := x; simp [stackOn] at this

/-- **The stem against the stack of the state**: the record tree with the leaf `c` on its stem `T`, merged into the
cleaned tree whose first child is the stack `ps` on the leaf `k`. -/
theorem stem_reads_stack {ws : WordProgram} {nm : Naming} {W T : RTree} {c k : ℕ} {ps : StripStack}
    (hW : W = T ∨ ∃ rest, W = .equality (.cons T rest))
    (hT : T = .corner c ∨ ∃ κ p inv, T = .crossing κ p inv (.corner c)) {X : CTree}
    (hX : X = stackOn ps (.leaf k) ∨ ∃ Z, X = .copy (.cons (stackOn ps (.leaf k)) Z))
    (hm : CTree.Merged (W.toCTree ws nm) X) :
    c = k ∧ (T = .corner c → ps = []) ∧
      ∀ κ p inv, T = .crossing κ p inv (.corner c) → ps ≠ [] ∧ crossWord ws p inv = stackWord ps ∧
        names nm κ nearSide 0 (crossWord ws p inv).length = stackA ps ∧
        names nm κ farSide 0 (crossWord ws p inv).length = stackB ps := by
  -- the stem against the first child
  have hTm : CTree.Merged (T.toCTree ws nm) (stackOn ps (.leaf k)) := by
    have hTnc : ∀ cs, T.toCTree ws nm ≠ .copy cs := by
      intro cs
      rcases hT with rfl | ⟨κ, p, inv, rfl⟩ <;> simp [RTree.toCTree]
    rcases hW with rfl | ⟨rest, rfl⟩
    · rcases hX with rfl | ⟨Z, rfl⟩
      · exact hm
      · exfalso
        rcases hT with rfl | ⟨κ, p, inv, rfl⟩
        · have := hm.leaf_inv; cases this
        · simp only [RTree.toCTree] at hm
          obtain ⟨ps', C, hne, -, -, -, he, -⟩ := hm.strip_inv
          cases ps' with
          | nil => exact hne rfl
          | cons x _ => obtain ⟨W', a, b⟩ := x; simp [stackOn] at he
    · simp only [RTree.toCTree, RForest.toCForest] at hm
      obtain ⟨CS, hCS, hmf⟩ := hm.copy_inv
      rcases hX with rfl | ⟨Z, rfl⟩
      · exact absurd hCS (stackOn_leaf_ne_copy' k ps CS)
      · simp only [CTree.copy.injEq] at hCS
        subst hCS
        exact hmf.cons_inv (stackOn_leaf_ne_copy' k ps)
  rcases hT with rfl | ⟨κ, p, inv, rfl⟩
  · obtain ⟨h₁, h₂⟩ := stackOn_merged_leaf hTm
    exact ⟨h₂, fun _ => h₁, fun κ p inv h => (by cases h)⟩
  · simp only [RTree.toCTree] at hTm
    obtain ⟨ps', C, hne, hw, ha, hb, he, hmc⟩ := hTm.strip_inv
    have hC := CTree.Merged.leaf_inv (k := c) hmc
    subst hC
    obtain ⟨hps, hk⟩ := stackOn_leaf_inj_wb he
    subst hps
    refine ⟨?_, (fun h => by cases h), fun κ' p' inv' h => ?_⟩
    · first | exact hk | exact hk.symm
    simp only [RTree.crossing.injEq] at h
    obtain ⟨rfl, rfl, rfl, -⟩ := h
    exact ⟨hne, hw, ha, hb⟩

theorem stack_dropE : ∀ ps : StripStack,
    stackWord (dropE ps) = stackWord ps ∧ stackA (dropE ps) = stackA ps ∧ stackB (dropE ps) = stackB ps
  | [] => ⟨rfl, rfl, rfl⟩
  | x :: ps => by
    obtain ⟨h₁, h₂, h₃⟩ := stack_dropE ps
    rw [dropE_cons]
    split
    · obtain ⟨W, a, b⟩ := x
      simp [stackWord, stackA, stackB, h₁, h₂, h₃]
    · rename_i hk
      obtain ⟨W, a, b⟩ := x
      obtain ⟨rfl, rfl, rfl⟩ := keepStrip_false.mp (by simpa using hk)
      simp [stackWord, stackA, stackB, h₁, h₂, h₃]

theorem stackWord_dropE_nil {ps : StripStack} (h : dropE ps = []) : stackWord ps = [] ∧ stackA ps = [] ∧
    stackB ps = [] := by
  obtain ⟨h₁, h₂, h₃⟩ := stack_dropE ps
  rw [h] at h₁ h₂ h₃
  exact ⟨h₁.symm, h₂.symm, h₃.symm⟩

end SymPlGH.Paper.Section14Record
