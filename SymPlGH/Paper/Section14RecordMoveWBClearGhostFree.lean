module

public import SymPlGH.Paper.Section14OpenUnmarkedGhosts
public import SymPlGH.Decision.Even.Open.StateRootBareNF

/-!
# The grafts of a cleared tree hold no ghost (proof of Theorem 14.10, `Clearing`)

A tree with no empty equality tensor anywhere (`CTree.NoNil`) has, in the normal form below a stack (`CTree.pushNF`),
only chains of strips over a leaf or a decoder (`CTree.pushNF_ends`), so no output tree is a ghost or holds one
(`CTree.pushNF_noGhost`). A tree without ghost children and without a strip over a ghost, other than the empty
equality tensor itself, has no empty equality tensor anywhere (`CTree.noNil_of`), and re-rooting keeps this
(`CTree.NoNil.rerootIn`). So the leafless grafts that the clearing moves into the fringes hold no ghost.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

mutual
/-- **No empty equality tensor anywhere in the tree.** -/
def CTree.NoNil : CTree → Prop
  | .copy cs => cs ≠ .nil ∧ CForest.NoNilF cs
  | .strip _ _ _ c => CTree.NoNil c
  | .decoder _ _ => True
  | .leaf _ => True

/-- No empty equality tensor anywhere in the forest. -/
def CForest.NoNilF : CForest → Prop
  | .nil => True
  | .cons t rest => CTree.NoNil t ∧ CForest.NoNilF rest
end

theorem CForest.noNilF_ofList : ∀ L : List CTree, (∀ t ∈ L, t.NoNil) → (CForest.ofList L).NoNilF
  | [], _ => trivial
  | t :: L, h => ⟨h t List.mem_cons_self, CForest.noNilF_ofList L fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

theorem CForest.noNil_toList : ∀ cs : CForest, cs.NoNilF → ∀ t ∈ cs.toList, t.NoNil
  | .nil, _, t, ht => by simp [CForest.toList] at ht
  | .cons u rest, h, t, ht => by
      simp only [CForest.toList, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact h.1
      · exact CForest.noNil_toList rest h.2 t ht

theorem CForest.ofList_ne_nil_of_ne : ∀ {L : List CTree}, L ≠ [] → CForest.ofList L ≠ .nil
  | _ :: _, _ => by simp [CForest.ofList]

mutual
/-- **Re-rooting keeps the trees without empty equality tensors.** -/
theorem CTree.NoNil.rerootIn (k : ℕ) : ∀ {t : CTree} (H : CTree), t.NoNil → H.NoNil → (t.rerootIn k H).NoNil
  | .copy cs, H, ht, hH => CForest.NoNilF.rerootIn k cs H [] ht.2 hH (by simp)
  | .strip _ _ _ c, H, ht, hH => CTree.NoNil.rerootIn k (t := c) _ ht hH
  | .decoder _ _, _, _, hH => hH
  | .leaf _, _, _, hH => hH

theorem CForest.NoNilF.rerootIn (k : ℕ) : ∀ (cs : CForest) (H : CTree) (pre : List CTree), cs.NoNilF → H.NoNil →
    (∀ u ∈ pre, u.NoNil) → (cs.rerootIn k H pre).NoNil
  | .nil, _, _, _, hH, _ => hH
  | .cons t rest, H, pre, h, hH, hpre => by
      simp only [CForest.rerootIn]
      split
      · refine CTree.NoNil.rerootIn k (t := t) _ h.1 ⟨CForest.ofList_ne_nil_of_ne (by simp), ?_⟩
        refine CForest.noNilF_ofList _ fun u hu => ?_
        simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hu
        rcases hu with hu | rfl | hu
        · exact CForest.noNil_toList rest h.2 u hu
        · exact hH
        · exact hpre u hu
      · exact CForest.NoNilF.rerootIn k rest H (t :: pre) h.2 hH fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact h.1
          · exact hpre u hu
end

mutual
/-- **A tree without ghost children and without strips over ghosts, other than the empty equality tensor, has no
empty equality tensor anywhere.** -/
theorem CTree.noNil_of : ∀ {t : CTree}, t.hasGhost = false → t.isGhost = false → t.NoNil
  | .copy .nil, _, h => by simp [CTree.isGhost] at h
  | .copy (.cons u rest), h, _ => ⟨by simp, CForest.noNilF_of (cs := .cons u rest) h⟩
  | .strip _ _ _ c, h, hg => CTree.noNil_of (t := c) h (by simpa [CTree.isGhost] using hg)
  | .decoder _ _, _, _ => trivial
  | .leaf _, _, _ => trivial

theorem CForest.noNilF_of : ∀ {cs : CForest}, cs.hasGhost = false → cs.NoNilF
  | .nil, _ => trivial
  | .cons t rest, h => by
      simp only [CForest.hasGhost, Bool.or_eq_false_iff] at h
      exact ⟨CTree.noNil_of h.1.2 h.1.1, CForest.noNilF_of h.2⟩
end

/-- A chain of strips over a leaf or a decoder. -/
def CTree.EndsLive (t : CTree) : Prop :=
  ∃ (ps : StripStack) (x : CTree), t = stackOn ps x ∧ ((∃ j, x = .leaf j) ∨ ∃ d a, x = .decoder d a)

mutual
/-- **The normal form of a tree without empty equality tensors is made of chains over leaves and decoders.** -/
theorem CTree.pushNF_ends (blk : StripStack → List ℕ → List (List ℕ × List ℕ)) :
    ∀ (t : CTree) (ps : StripStack) (u : List ℕ), t.NoNil → ∀ g ∈ (t.pushNF blk ps u).1, g.EndsLive
  | .leaf j, ps, _, _, g, hg => by
      simp only [CTree.pushNF, List.mem_singleton] at hg
      exact ⟨ps, _, hg, Or.inl ⟨j, rfl⟩⟩
  | .decoder d a, ps, _, _, g, hg => by
      simp only [CTree.pushNF, List.mem_singleton] at hg
      exact ⟨ps, _, hg, Or.inr ⟨d, a, rfl⟩⟩
  | .strip S a b c, ps, u, h, g, hg => CTree.pushNF_ends blk c (ps ++ [(S, a, b)]) u h g hg
  | .copy cs, ps, u, h, g, hg => CForest.pushNF_ends blk cs ps u h.1 h.2 g hg

theorem CForest.pushNF_ends (blk : StripStack → List ℕ → List (List ℕ × List ℕ)) :
    ∀ (cs : CForest) (ps : StripStack) (u : List ℕ), cs ≠ .nil → cs.NoNilF →
      ∀ g ∈ (CForest.pushNF blk cs ps u).1, g.EndsLive
  | .nil, _, _, hne, _, _, _ => absurd rfl hne
  | .cons c .nil, ps, u, _, h, g, hg => CTree.pushNF_ends blk c ps u h.1 g hg
  | .cons c (.cons c' cs), ps, u, _, h, g, hg => by
      rw [CForest.pushNF_cons_cons] at hg
      rcases List.mem_append.mp hg with hg | hg
      · exact CTree.pushNF_ends blk c _ _ h.1 g hg
      · exact CForest.pushNF_ends blk (.cons c' cs) _ _ (by simp) h.2 g hg
end

theorem isGhost_stackOn : ∀ (ps : StripStack) (x : CTree), (stackOn ps x).isGhost = x.isGhost
  | [], _ => rfl
  | _ :: ps, x => by simp only [stackOn, CTree.isGhost, isGhost_stackOn ps x]

theorem hasGhost_stackOn : ∀ (ps : StripStack) (x : CTree), (stackOn ps x).hasGhost = x.hasGhost
  | [], _ => rfl
  | _ :: ps, x => by simp only [stackOn, CTree.hasGhost, hasGhost_stackOn ps x]

/-- **A chain over a leaf or a decoder is no ghost and holds none.** -/
theorem CTree.EndsLive.noGhost {g : CTree} (h : g.EndsLive) : g.isGhost = false ∧ g.hasGhost = false := by
  obtain ⟨ps, x, rfl, hx⟩ := h
  rw [isGhost_stackOn, hasGhost_stackOn]
  rcases hx with ⟨j, rfl⟩ | ⟨d, a, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- **The normal form of a tree without empty equality tensors has no ghost.** -/
theorem CTree.pushNF_noGhost (blk : StripStack → List ℕ → List (List ℕ × List ℕ)) {t : CTree} (ps : StripStack)
    (u : List ℕ) (h : t.NoNil) : ∀ g ∈ (t.pushNF blk ps u).1, g.isGhost = false ∧ g.hasGhost = false :=
  fun g hg => (CTree.pushNF_ends blk t ps u h g hg).noGhost

end SymPlGH.Decision.Even.Open
