module

public import SymPlGH.Paper.Section14RecordPlusValueTrees
public import SymPlGH.Paper.Section14RecordPlusCovered
public import SymPlGH.Paper.Section14RecordPlusValueLaws

/-!
# The detached trees of a covered record spell their strings (Lemma 14.34)

In the expansion `D⁺` a readout leaf of a detached tree that has absorbed `d` crossings is written again as a listed
readout whose branch is crossed. Its string is then `X^∨ Z X` for the string `X` of the last crossing, down to the wire
of the listed readout. A covered record stores exactly this shape (`PlusCatalogue.ReadoutCovered`), on the words of the
program; read on the catalogue, the expansions of these words have the same shape (`flatW_append`, `flatW_dual`). So
the readout leaves of every detached tree of a covered record spell the strings of their nodes
(`Record.detachedSpells_of_covered`), on the side of the displacement wire of the tree, the map `φ_ψ` going from the
letter of that wire.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {wk : ℕ → Word}

/-- **A covered readout leaf spells the string of its node.** -/
theorem readSpell_of_readoutCovered (hwl : ∀ a, Cat.wl a = wholeWord wk a) (s : Bool) (k : ℕ) :
    ∀ (d p : ℕ), Cat.ReadoutCovered ws s k d p → Cat.ReadSpell ws s k d p
  | 0, p, h => by
      obtain ⟨-, hw⟩ := h
      show Cat.wl (Cat.readoutWire s k) = WordNode.dualWord (Cat.flatW (ws.word p))
      rw [hw]
      simp only [PlusCatalogue.flatW, List.flatMap_cons, List.flatMap_nil, List.append_nil, Cat.wl_dual]
      simp [WordNode.dualWord, List.map_reverse, Function.comp_def]
  | d + 1, p, h => by
      obtain ⟨x, z, hs, -, hw, hc⟩ := h
      intro xz hxz
      rw [hs, Option.some.injEq] at hxz
      subst hxz
      refine ⟨?_, readSpell_of_readoutCovered hwl s k d z hc⟩
      rw [hw, flatW_append, flatW_append, flatW_dual hwl, List.append_assoc]

mutual
/-- **The readout leaves of a covered tree spell the strings of their nodes.** -/
theorem spellsV_of_treeCovered (hwl : ∀ a, Cat.wl a = wholeWord wk a) (s : Bool) :
    ∀ t : RTree, Cat.TreeCovered ws s t → t.SpellsV Cat ws s
  | .equality cs, h => by
      simp only [PlusCatalogue.TreeCovered] at h
      simp only [RTree.SpellsV]
      exact spellsV_of_forestCovered hwl s cs h
  | .crossing _ _ _ c, h => by
      simp only [PlusCatalogue.TreeCovered] at h
      simp only [RTree.SpellsV]
      exact spellsV_of_treeCovered hwl s c h.2
  | .readout _ k p d, h => by
      simp only [PlusCatalogue.TreeCovered] at h
      simp only [RTree.SpellsV]
      exact readSpell_of_readoutCovered hwl s k d p h.2
  | .corner _, h => by
      simp only [PlusCatalogue.TreeCovered] at h

/-- The readout leaves of a covered forest spell the strings of their nodes. -/
theorem spellsV_of_forestCovered (hwl : ∀ a, Cat.wl a = wholeWord wk a) (s : Bool) :
    ∀ cs : RForest, Cat.ForestCovered ws s cs → cs.SpellsV Cat ws s
  | .nil, h => by
      simp only [PlusCatalogue.ForestCovered] at h
  | .cons t .nil, h => by
      simp only [PlusCatalogue.ForestCovered] at h
      simp only [RForest.SpellsV, and_true]
      exact spellsV_of_treeCovered hwl s t h
  | .cons t (.cons t' rest), h => by
      simp only [PlusCatalogue.ForestCovered] at h
      simp only [RForest.SpellsV]
      exact ⟨spellsV_of_treeCovered hwl s t h.2.1, spellsV_of_forestCovered hwl s (.cons t' rest) h.2.2⟩
end

/-- **The detached trees of a covered record spell the strings of their readout leaves** on the side of their
displacement wires: the map `φ_ψ` of the kit on the wire `w` goes from the letter `K.wire w` (`KitAtDetached`) and
the catalogue spells the letters of the kit as the strings of their wire types (`KitAtDims`). -/
theorem Record.detachedSpells_of_covered {K : RecordKit} {dimE : ℕ → ℕ}
    (hdims : KitAtDims Cat dimE K wk) (hdet : KitAtDetached Cat dimE K wk) {r : Record} (hcov : r.Covered Cat K) :
    ∀ e ∈ r.exprs, ∀ t w, e = .detached t w → t.SpellsV Cat r.program (Cat.side (K.wire w)) := by
  intro e he t w hew
  subst hew
  have h := hcov _ he
  simp only [PlusCatalogue.NodeCovered] at h
  obtain ⟨m, hm, -, -, -, htc⟩ := h
  rw [(hdet r.program t w).1, List.cons.injEq] at hm
  rw [hm.1]
  exact spellsV_of_treeCovered hdims.wl _ t htc

end SymPlGH.Paper.Section14Record
