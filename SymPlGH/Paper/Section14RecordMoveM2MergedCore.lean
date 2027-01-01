module

public import SymPlGH.Paper.Section14RecordMoveM2Picks
public import SymPlGH.Paper.Section14RecordMoveM2FacesNaming

/-!
# The normal form of the merged tree keeps the match (Lemma 14.8)

If the re-rooted trees of the two neighbours are merged with trees `Zx` and `Zx'` of the state, the merged tree of
the record before its normal form (`m2Raw`) is merged with the equality tensor of the strip through `Y` above `Zx`
beside `Zx'`; and its normal form is merged with that tree cleaned (`m2Raw_norm_merged`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

mutual
/-- A clean tree has no empty strip. -/
theorem CTree.stripsFull_of_isClean : ∀ t : CTree, t.IsClean → CTree.StripsFull t
  | .copy cs, ⟨_, h⟩ => CForest.stripsFull_of_isCleanF cs h
  | .strip _ _ _ c, ⟨hW, h⟩ => ⟨hW, by
      rcases h with rfl | h
      · exact trivial
      · exact CTree.stripsFull_of_isClean c h⟩
  | .decoder _ _, _ => trivial
  | .leaf _, _ => trivial

/-- A clean forest has no empty strip. -/
theorem CForest.stripsFull_of_isCleanF : ∀ cs : CForest, cs.IsCleanF → CForest.StripsFull cs
  | .nil, _ => trivial
  | .cons t rest, ⟨_, ht, hr⟩ => ⟨CTree.stripsFull_of_isClean t ht, CForest.stripsFull_of_isCleanF rest hr⟩
end

/-- A strip by one word, as a stack of one strip. -/
theorem merged_strip_one {W : Word} {a b : List ℕ} {c C : CTree} (ha : a.length = W.length)
    (hb : b.length = W.length) (h : CTree.Merged c C) :
    CTree.Merged (.strip W a b c) (.strip W a b C) := by
  have := CTree.Merged.strip [(W, a, b)] c C (by simp)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨ha, hb⟩) h
  simpa [stackWord, stackA, stackB, stackOn] using this

/-- **The merged tree before its normal form is merged with the state tree.** -/
theorem m2Raw_merged (ws : WordProgram) (nm : Naming) (K₀ Y : ℕ) {tx tx' : RTree} {Zx Zx' : CTree}
    (hX : CTree.Merged (tx.toCTree ws nm) Zx) (hX' : CTree.Merged (tx'.toCTree ws nm) Zx')
    {a b : List ℕ} (ha : names nm K₀ nearSide 0 (ws.word Y).length = a)
    (hb : names nm K₀ farSide 0 (ws.word Y).length = b) :
    CTree.Merged ((m2Raw K₀ Y tx tx').toCTree ws nm)
      (.copy (.cons (.strip (ws.word Y) a b Zx) (.cons Zx' .nil))) := by
  simp only [m2Raw, RTree.toCTree, RForest.toCForest, crossWord, Bool.false_eq_true, ite_false, ha, hb]
  refine .copy _ _ (.cons _ _ _ _ (merged_strip_one ?_ ?_ hX) (.cons _ _ _ _ hX' .nil))
  · rw [← ha, length_names]
  · rw [← hb, length_names]

/-- **The normal form of the merged tree is merged with the cleaned state tree.** -/
theorem m2Raw_norm_merged (Kt : OpenKit) (s : WordProgram × ℕ) (hB : Backward s.1) (nm : Naming) (K₀ Y : ℕ)
    {tx tx' : RTree} (hnx : tx.Normal) (hnx' : tx'.Normal)
    (hNB : (m2Raw K₀ Y tx tx').NodesBelow s.1.length) (hk : ∀ κ ∈ (m2Raw K₀ Y tx tx').keys, κ < s.2)
    (hfit : (m2Raw K₀ Y tx tx').ReadoutsFit s.1) {Zx Zx' : CTree}
    (hX : CTree.Merged (tx.toCTree s.1 nm) Zx) (hX' : CTree.Merged (tx'.toCTree s.1 nm) Zx')
    {a b : List ℕ} (ha : names nm K₀ nearSide 0 (s.1.word Y).length = a)
    (hb : names nm K₀ farSide 0 (s.1.word Y).length = b) (hW : s.1.word Y ≠ [])
    (hF : CTree.StripsFull Zx) (hF' : CTree.StripsFull Zx') :
    CTree.Merged (((m2Raw K₀ Y tx tx').norm s).1.toCTree ((m2Raw K₀ Y tx tx').norm s).2.1.1
      (normNaming ((m2Raw K₀ Y tx tx').norm s).2.2 nm))
      (CTree.copy (.cons (.strip (s.1.word Y) a b Zx) (.cons Zx' .nil))).clean := by
  have hM := m2Raw_merged s.1 nm K₀ Y hX hX' ha hb
  have hL : CTree.StripsLive ((m2Raw K₀ Y tx tx').toCTree s.1 nm) := by
    simp only [m2Raw, RTree.toCTree, RForest.toCForest]
    refine ⟨⟨?_, RTree.stripsLive_toCTree s.1 nm tx hnx⟩, RTree.stripsLive_toCTree s.1 nm tx' hnx', trivial⟩
    rw [RTree.live_toCTree]
    simpa using RTree.leaves_ne_zero_of_normal tx hnx
  have hfull : CTree.StripsFull (CTree.copy (.cons (.strip (s.1.word Y) a b Zx) (.cons Zx' .nil))) :=
    ⟨⟨fun h => hW h.1, hF⟩, hF', trivial⟩
  have := RTree.norm_merged Kt (m2Raw K₀ Y tx tx') s hB hNB hk hfit nm _ hM hfull
  rwa [CTree.Merged.clearDead_eq hM hL] at this

end SymPlGH.Paper.Section14Record
