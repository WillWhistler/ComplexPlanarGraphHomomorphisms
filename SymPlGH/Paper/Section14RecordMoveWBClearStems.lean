module

public import SymPlGH.Paper.Section14RecordMoveWBClearFlipStem
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvRecTrees
public import SymPlGH.Paper.Section14RecordMoveWBClearRelistFix
public import SymPlGH.Paper.Section14RecordMoveWBClearPassAuto

/-!
# The stems of the two vertices of a cleared white bigon (proof of Theorem 14.10, `Clearing`)

The tree of a vertex has its corner leaf `c` on the stem (`StemAt`): the tree at the root, or the first subtree of the
equality tensor at the root, is the corner leaf `c`, bare or just below one crossing. The passes keep it: a crossing
keeps its passage when its node is replaced (`RTree.setNode`), and a new crossing is put only on a bare corner leaf
(`stemAt_passTree`). Reading a crossing by the passage keeps it too (`stemAt_flipKey`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-- **The corner leaf `c` on the stem `T` of the tree `W`**: `T` at the root or first under the equality tensor at the
root, and `T` the leaf `c`, bare or just below one crossing (of the passage `b`, when `b = some _`). -/
def StemAt (W : RTree) (c : ℕ) (b : Option Bool) : Prop :=
  ∃ T, (W = T ∨ ∃ rest, W = .equality (.cons T rest)) ∧
    (T = .corner c ∨ ∃ κ p inv, T = .crossing κ p inv (.corner c) ∧ ∀ b₀, b = some b₀ → inv = b₀)

theorem StemAt.weaken {W : RTree} {c : ℕ} {b : Option Bool} (h : StemAt W c b) : StemAt W c none := by
  obtain ⟨T, hW, hT⟩ := h
  refine ⟨T, hW, ?_⟩
  rcases hT with h | ⟨κ, p, inv, h, -⟩
  · exact .inl h
  · exact .inr ⟨κ, p, inv, h, fun _ h' => by cases h'⟩

theorem StemAt.setNode {W : RTree} {c : ℕ} {b : Option Bool} (h : StemAt W c b) (κ p' : ℕ) :
    StemAt (W.setNode κ p') c b := by
  obtain ⟨T, hW, hT⟩ := h
  have hT' : T.setNode κ p' = .corner c ∨
      ∃ κ' p inv, T.setNode κ p' = .crossing κ' p inv (.corner c) ∧ ∀ b₀, b = some b₀ → inv = b₀ := by
    rcases hT with rfl | ⟨κ', p, inv, rfl, hinv⟩
    · exact .inl rfl
    · exact .inr ⟨κ', if κ' = κ then p' else p, inv, by simp [RTree.setNode], hinv⟩
  refine ⟨T.setNode κ p', ?_, hT'⟩
  rcases hW with rfl | ⟨rest, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨rest.setNode κ p', rfl⟩

/-- **A new crossing on a corner leaf other than the stem's keeps the stem; on the stem's bare leaf it is put on it.** -/
theorem StemAt.substCorner {W : RTree} {c : ℕ} {b : Option Bool} (h : StemAt W c b) (cn κ' p' : ℕ)
    (hfree : W.cornerCrossing cn = none) :
    StemAt (RTree.substCorner cn (.crossing κ' p' true (.corner cn)) W) c (if cn = c then none else b) := by
  obtain ⟨T, hW, hT⟩ := h
  have hTf : T.cornerCrossing cn = none := by
    rcases hW with rfl | ⟨rest, rfl⟩
    · exact hfree
    · simp only [RTree.cornerCrossing, RForest.cornerCrossing] at hfree
      cases hT' : T.cornerCrossing cn with
      | none => rfl
      | some x => rw [hT'] at hfree; simp at hfree
  have hT' : RTree.substCorner cn (.crossing κ' p' true (.corner cn)) T = .corner c ∨
      ∃ κ p inv, RTree.substCorner cn (.crossing κ' p' true (.corner cn)) T = .crossing κ p inv (.corner c) ∧
        ∀ b₀, (if cn = c then none else b) = some b₀ → inv = b₀ := by
    rcases hT with rfl | ⟨κ, p, inv, rfl, hinv⟩
    · by_cases hc : c = cn
      · subst hc
        exact .inr ⟨κ', p', true, by simp [RTree.substCorner], fun b₀ h' => by simp at h'⟩
      · left; simp [RTree.substCorner, hc]
    · by_cases hc : c = cn
      · subst hc
        simp [RTree.cornerCrossing, RTree.isCornerOf] at hTf
      · right
        refine ⟨κ, p, inv, by simp [RTree.substCorner, hc], fun b₀ h' => ?_⟩
        rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hc)] at h'
        exact hinv b₀ h'
  refine ⟨RTree.substCorner cn (.crossing κ' p' true (.corner cn)) T, ?_, hT'⟩
  rcases hW with rfl | ⟨rest, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨RForest.substCorner cn (.crossing κ' p' true (.corner cn)) rest, rfl⟩

theorem StemAt.flipKey {W : RTree} {c : ℕ} {b : Option Bool} (h : StemAt W c b) (κ p' : ℕ) :
    StemAt (W.flipKey κ p') c none := by
  obtain ⟨T, hW, hT⟩ := h
  have hT' : T.flipKey κ p' = .corner c ∨
      ∃ κ' p inv, T.flipKey κ p' = .crossing κ' p inv (.corner c) ∧ ∀ b₀, (none : Option Bool) = some b₀ → inv = b₀ := by
    rcases hT with rfl | ⟨κ', p, inv, rfl, -⟩
    · exact .inl rfl
    · right
      unfold RTree.flipKey
      split
      · exact ⟨κ', p', false, by simp [RTree.flipKey], fun _ h => by cases h⟩
      · exact ⟨κ', p, inv, by simp [RTree.flipKey], fun _ h => by cases h⟩
  refine ⟨T.flipKey κ p', ?_, hT'⟩
  rcases hW with rfl | ⟨rest, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨rest.flipKey κ p', rfl⟩

end SymPlGH.Paper.Section14Record
