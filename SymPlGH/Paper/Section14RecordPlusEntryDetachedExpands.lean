module

public import SymPlGH.Paper.Section14RecordPlusCovered

/-!
# A covered detached tree has its expansion (Section 14.10)

The tree map of a covered tree, the forest map of a covered forest and the map of a covered listed readout exist
(`isSome_treeMap`, `isSome_forestMap`, `isSome_readoutMap`), and so do the items of a covered tree; so a covered
detached node has its expansion `D⁺` (`isSome_nodePlus_detached`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

theorem isSome_readoutMap (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d node j : ℕ), Cat.ReadoutCovered ws s k d node → (Cat.readoutMap ws leg i s k d node j).isSome
  | 0, _, _, h => by
      simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt, PlusCatalogue.occAt, Option.isSome_map]
      exact h.1
  | d + 1, _, j, h => by
      obtain ⟨x, z, hs, -, -, hz⟩ := h
      simp only [PlusCatalogue.readoutMap, hs, Option.bind_some, Option.isSome_map]
      exact isSome_readoutMap i s k d z j hz

mutual
theorem isSome_treeMap (i : ℕ) (s : Bool) : ∀ (t : RTree) (j : ℕ), Cat.TreeCovered ws s t →
    (Cat.treeMap ws leg i s t j).isSome
  | .equality cs, j, h => by
      simp only [PlusCatalogue.treeMap]
      exact isSome_forestMap i s cs j h
  | .crossing _ _ _ c, j, h => by
      simp only [PlusCatalogue.treeMap, Option.isSome_map]
      exact isSome_treeMap i s c j h.2
  | .readout _ k node d, j, h => by
      simp only [PlusCatalogue.treeMap, Option.isSome_map]
      exact isSome_readoutMap Cat ws leg i s k d node j h.2
  | .corner _, _, h => h.elim

theorem isSome_forestMap (i : ℕ) (s : Bool) : ∀ (cs : RForest) (j : ℕ), Cat.ForestCovered ws s cs →
    (Cat.forestMap ws leg i s cs j).isSome
  | .nil, _, h => h.elim
  | .cons t .nil, j, h => by
      simp only [PlusCatalogue.forestMap]
      exact isSome_treeMap i s t j h
  | .cons t (.cons t' rest), j, h => by
      obtain ⟨hd, ht, hr⟩ := h
      obtain ⟨dk, hdk⟩ := Option.isSome_iff_exists.mp hd
      obtain ⟨tj, htj⟩ := Option.isSome_iff_exists.mp (isSome_treeMap i s t (j + 1) ht)
      have hrj := isSome_forestMap i s (.cons t' rest) tj.2 hr
      simp only [PlusCatalogue.forestMap, PlusCatalogue.occAt, hdk, Option.map_some, Option.bind_some, htj]
      simpa using hrj
end

mutual
theorem isSome_items_of_covered (s : Bool) : ∀ (t : RTree), Cat.TreeCovered ws s t → t.items.isSome
  | .equality cs, h => isSome_forest_items_of_covered s cs h
  | .crossing _ _ _ c, h => by
      simp only [RTree.items, Option.isSome_map]
      exact isSome_items_of_covered s c h.2
  | .readout _ _ _ _, _ => rfl
  | .corner _, h => h.elim

theorem isSome_forest_items_of_covered (s : Bool) : ∀ (cs : RForest), Cat.ForestCovered ws s cs → cs.items.isSome
  | .nil, h => h.elim
  | .cons t .nil, h => by
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (isSome_items_of_covered s t h)
      simp [RForest.items, hl]
  | .cons t (.cons t' rest), h => by
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (isSome_items_of_covered s t h.2.1)
      obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.mp (isSome_forest_items_of_covered s (.cons t' rest) h.2.2)
      rw [RForest.items, hl, Option.bind_some, hl']
      rfl
end

/-- **A covered detached node has its expansion `D⁺`.** -/
theorem isSome_nodePlus_detached (K : RecordKit) (legs : ℕ → Option (List Item × List Item))
    (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (t : RTree) (w : ℕ)
    (h : Cat.NodeCovered ws K (.detached t w)) : (Cat.nodePlus ws leg K legs env i (.detached t w)).isSome := by
  obtain ⟨m, hm, hinc, hone, htwo, ht⟩ := h
  obtain ⟨ki, hki⟩ := Option.isSome_iff_exists.mp hinc
  obtain ⟨ko, hko⟩ := Option.isSome_iff_exists.mp hone
  obtain ⟨kt, hkt⟩ := Option.isSome_iff_exists.mp htwo
  obtain ⟨tm, htm⟩ := Option.isSome_iff_exists.mp (isSome_treeMap Cat ws leg i (Cat.side m) t 2 ht)
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (isSome_items_of_covered Cat ws (Cat.side m) t ht)
  simp only [PlusCatalogue.nodePlus, hm, PlusCatalogue.occAt, hki, hko, hkt, htm, hl, Option.map_some,
    Option.bind_some, Option.isSome_some]

end SymPlGH.Paper.Section14Record
