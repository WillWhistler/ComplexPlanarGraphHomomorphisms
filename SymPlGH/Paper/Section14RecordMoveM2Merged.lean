module

public import SymPlGH.Paper.Section14RecordMoveM2Bridge
public import SymPlGH.Paper.Section14RecordMoveM2Geometry
public import SymPlGH.Paper.Section14RecordNormReroot

/-!
# The merged tree of the contraction matches the state (Lemma 14.8)

The tree of the merged vertex after the contraction is, on the record, the normal form of the crossing by the
string `Y` of the interval above the re-rooted tree of `x`, beside the re-rooted tree of `x'`; on the state it is
the strip through `Y` above the tree of `x`, beside the tree of `x'`, both re-rooted (after the lift) and with the
marks made trivial. The two match:

* a tree of the diagram of a record has its strips over live trees (`RTree.stripsLive_toCTree`), and a tree it is
  merged with keeps no strip over a dead tree (`CTree.Merged.clearDead_eq`), so the normal form keeps the match
  (`RTree.norm_merged`);
* a tree that is merged with the cleaned state tree matches the state tree (`matches_of_merged`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Strips over live trees -/

mutual
/-- **Every strip of a tree stands over a live tree** (one with a leaf or a decoder). -/
def CTree.StripsLive : CTree → Prop
  | .copy cs => CForest.StripsLiveF cs
  | .strip _ _ _ c => CTree.live c = true ∧ CTree.StripsLive c
  | .decoder _ _ => True
  | .leaf _ => True

/-- Every strip of a forest stands over a live tree. -/
def CForest.StripsLiveF : CForest → Prop
  | .nil => True
  | .cons t rest => CTree.StripsLive t ∧ CForest.StripsLiveF rest
end

theorem clearDead_stackOn : ∀ (ps : StripStack) (C : CTree), CTree.live C = true →
    CTree.clearDead (stackOn ps C) = stackOn ps (CTree.clearDead C)
  | [], _, _ => rfl
  | (W, a, b) :: ps, C, h => by
    simp only [stackOn, CTree.clearDead, live_stackOn, h, if_true, clearDead_stackOn ps C h]

theorem stripsLive_stackOn : ∀ (ps : StripStack) (c : CTree), ps ≠ [] →
    CTree.StripsLive (.strip (stackWord ps) (stackA ps) (stackB ps) c) → CTree.StripsLive c
  | _, _, _, h => h.2

theorem clearDead_forestApp : ∀ a b : CForest,
    CForest.clearDead (forestApp a b) = forestApp (CForest.clearDead a) (CForest.clearDead b)
  | .nil, _ => rfl
  | .cons t rest, b => by simp only [forestApp, CForest.clearDead, clearDead_forestApp rest b]

theorem CForest.length_clearDead : ∀ a : CForest, (CForest.clearDead a).toList.length = a.toList.length
  | .nil => rfl
  | .cons t rest => by simp [CForest.clearDead, CForest.toList, CForest.length_clearDead rest]

theorem forestApp_inj : ∀ {a a' b b' : CForest}, a'.toList.length = a.toList.length →
    forestApp a' b' = forestApp a b → a' = a ∧ b' = b
  | .nil, .nil, _, _, _, h => ⟨rfl, h⟩
  | .nil, .cons _ _, _, _, hl, _ => by simp [CForest.toList] at hl
  | .cons _ _, .nil, _, _, hl, _ => by simp [CForest.toList] at hl
  | .cons t rest, .cons t' rest', b, b', hl, h => by
    simp only [forestApp, CForest.cons.injEq] at h
    simp only [CForest.toList, List.length_cons, Nat.add_right_cancel_iff] at hl
    obtain ⟨e₁, e₂⟩ := forestApp_inj hl h.2
    exact ⟨by rw [h.1, e₁], e₂⟩

mutual
/-- **A tree merged with a tree whose strips stand over live trees has no strip over a dead tree.** -/
theorem CTree.Merged.clearDead_eq : ∀ {y Z : CTree}, CTree.Merged y Z → CTree.StripsLive y → CTree.clearDead Z = Z
  | _, _, .leaf _, _ => rfl
  | _, _, .decoder _ _, _ => rfl
  | _, _, .strip ps c C _ _ hm, hl => by
    have hc : CTree.live C = true := by rw [← CTree.Merged.live_eq hm]; exact hl.1
    rw [clearDead_stackOn ps C hc, CTree.Merged.clearDead_eq hm hl.2]
  | _, _, .copy _ _ hm, hl => by
    simp only [CTree.clearDead]
    rw [CForest.MergedF.clearDead_eq hm hl]

/-- A forest merged with a forest whose strips stand over live trees has no strip over a dead tree. -/
theorem CForest.MergedF.clearDead_eq : ∀ {ys F : CForest}, CForest.MergedF ys F → CForest.StripsLiveF ys →
    CForest.clearDead F = F
  | _, _, .nil, _ => rfl
  | _, _, .cons _ _ _ _ hm hr, hl => by
    simp only [CForest.clearDead]
    rw [CTree.Merged.clearDead_eq hm hl.1, CForest.MergedF.clearDead_eq hr hl.2]
  | _, _, .splice _ inner rest _ hr, hl => by
    have h := CForest.MergedF.clearDead_eq hr hl
    rw [clearDead_forestApp] at h
    obtain ⟨e₁, e₂⟩ := forestApp_inj (CForest.length_clearDead inner) h
    simp only [CForest.clearDead, CTree.clearDead, e₁, e₂]
end

mutual
/-- **The strips of the tree of the diagram of a record tree in normal form stand over live trees.** -/
theorem RTree.stripsLive_toCTree (ws : WordProgram) (nm : Naming) :
    ∀ t : RTree, t.Normal → CTree.StripsLive (t.toCTree ws nm)
  | .equality cs, ⟨_, _, hn⟩ => RForest.stripsLive_toCForest ws nm cs hn
  | .crossing _ _ _ c, ⟨_, hn⟩ => by
    refine ⟨?_, RTree.stripsLive_toCTree ws nm c hn⟩
    rw [RTree.live_toCTree]
    simpa using RTree.leaves_ne_zero_of_normal c hn
  | .readout _ _ p d, _ => by
    simp only [RTree.toCTree]
    exact readoutC_stripsLive nm _ _ _ _ _
  | .corner _, _ => trivial

/-- The strips of the forest of the diagram of a record forest in normal form stand over live trees. -/
theorem RForest.stripsLive_toCForest (ws : WordProgram) (nm : Naming) :
    ∀ cs : RForest, cs.Normal → CForest.StripsLiveF (cs.toCForest ws nm)
  | .nil, _ => trivial
  | .cons t rest, hn => ⟨RTree.stripsLive_toCTree ws nm t hn.1, RForest.stripsLive_toCForest ws nm rest hn.2⟩

/-- The strips of the tree of a readout leaf stand over live trees. -/
theorem readoutC_stripsLive (nm : Naming) (key k : ℕ) :
    ∀ (Xs : List Word) (start len : ℕ), CTree.StripsLive (readoutC nm key k Xs start len)
  | [], _, _ => trivial
  | X :: Xs, start, len => ⟨readoutC_live nm key k Xs _ _, readoutC_stripsLive nm key k Xs _ _⟩

/-- A tree in normal form has a leaf. -/
theorem RTree.leaves_ne_zero_of_normal : ∀ t : RTree, t.Normal → t.leaves ≠ 0
  | .equality cs, ⟨hlen, _, hn⟩ => RForest.leaves_ne_zero_of_normal cs hn (by
      intro h; subst h; simp [RForest.length] at hlen)
  | .crossing _ _ _ c, ⟨_, hn⟩ => by simpa [RTree.leaves] using RTree.leaves_ne_zero_of_normal c hn
  | .readout _ _ _ _, _ => by simp [RTree.leaves]
  | .corner _, _ => by simp [RTree.leaves]

/-- A forest in normal form with a tree has a leaf. -/
theorem RForest.leaves_ne_zero_of_normal : ∀ cs : RForest, cs.Normal → cs ≠ .nil → cs.leaves ≠ 0
  | .nil, _, h => (h rfl).elim
  | .cons t _, hn, _ => by
    have := RTree.leaves_ne_zero_of_normal t hn.1
    simp only [RForest.leaves]; omega
end

end SymPlGH.Paper.Section14Record
