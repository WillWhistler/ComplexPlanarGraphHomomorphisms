module

public import SymPlGH.Paper.Section14RecordMoveWLPDarts

/-!
# Renamed legs on records (Lemma 14.23)

The move at a doubled leaf gives the legs of the hanging trees of the leaf new names. On a record this is a renaming
of the naming of its legs (`Naming.comp`): the tree of the diagram of a tree of the record under the renamed naming is
the old tree with its legs renamed (`RTree.toCTree_comp`); a renaming that fixes the legs of a tree does not change
it (`CTree.mapLegs_of_fix`); and two trees that agree still agree after the same renaming (`CTree.Agrees.mapLegs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The naming read through a renaming** `σ` of the legs. -/
def Naming.comp (σ : ℕ → ℕ) (nm : Naming) : Naming := fun κ s i => σ (nm κ s i)

theorem names_comp (σ : ℕ → ℕ) (nm : Naming) (key side start len : ℕ) :
    names (Naming.comp σ nm) key side start len = (names nm key side start len).map σ := by
  simp [names, Naming.comp, List.map_map, Function.comp_def]

theorem readoutC_comp (σ : ℕ → ℕ) (nm : Naming) (key k : ℕ) :
    ∀ (Xs : List Word) (start len : ℕ),
      readoutC (Naming.comp σ nm) key k Xs start len = (readoutC nm key k Xs start len).mapLegs σ
  | [], start, len => by simp only [readoutC, CTree.mapLegs, names_comp]
  | X :: Xs, start, len => by
    simp only [readoutC, CTree.mapLegs, names_comp, readoutC_comp σ nm key k Xs]

mutual
/-- **The tree of the diagram under a renamed naming** is the tree with its legs renamed. -/
theorem RTree.toCTree_comp (ws : WordProgram) (σ : ℕ → ℕ) (nm : Naming) :
    ∀ t : RTree, t.toCTree ws (Naming.comp σ nm) = (t.toCTree ws nm).mapLegs σ
  | .equality cs => by simp only [RTree.toCTree, CTree.mapLegs, RForest.toCForest_comp ws σ nm cs]
  | .crossing key p inv c => by
    simp only [RTree.toCTree, CTree.mapLegs, names_comp, RTree.toCTree_comp ws σ nm c]
  | .readout key k p d => by simp only [RTree.toCTree, readoutC_comp]
  | .corner c => rfl

/-- The forest of the diagram under a renamed naming. -/
theorem RForest.toCForest_comp (ws : WordProgram) (σ : ℕ → ℕ) (nm : Naming) :
    ∀ cs : RForest, cs.toCForest ws (Naming.comp σ nm) = (cs.toCForest ws nm).mapLegs σ
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.toCForest, CForest.mapLegs, RTree.toCTree_comp ws σ nm t,
      RForest.toCForest_comp ws σ nm rest]
end

theorem map_of_fix {σ : ℕ → ℕ} {l : List ℕ} (h : ∀ x ∈ l, σ x = x) : l.map σ = l := by
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left h

mutual
/-- **A renaming that fixes the legs of a tree does not change it.** -/
theorem CTree.mapLegs_of_fix (σ : ℕ → ℕ) : ∀ t : CTree, (∀ x ∈ t.legs, σ x = x) → t.mapLegs σ = t
  | .copy cs, h => by
    simp only [CTree.legs] at h
    simp only [CTree.mapLegs, CForest.mapLegs_of_fix σ cs h]
  | .strip W a b c, h => by
    simp only [CTree.legs, List.mem_append] at h
    simp only [CTree.mapLegs, map_of_fix (fun x hx => h x (Or.inl hx)),
      map_of_fix (fun x hx => h x (Or.inr (Or.inr hx))),
      CTree.mapLegs_of_fix σ c (fun x hx => h x (Or.inr (Or.inl hx)))]
  | .decoder d a, h => by
    simp only [CTree.legs] at h
    simp only [CTree.mapLegs, map_of_fix h]
  | .leaf k, _ => rfl

/-- A renaming that fixes the legs of a forest does not change it. -/
theorem CForest.mapLegs_of_fix (σ : ℕ → ℕ) : ∀ cs : CForest, (∀ x ∈ cs.legs, σ x = x) → cs.mapLegs σ = cs
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [CForest.legs, List.mem_append] at h
    simp only [CForest.mapLegs, CTree.mapLegs_of_fix σ t (fun x hx => h x (Or.inl hx)),
      CForest.mapLegs_of_fix σ rest (fun x hx => h x (Or.inr hx))]
end

/-- **Two trees that agree agree after the same renaming of their legs.** -/
theorem CTree.Agrees.mapLegs {Kt : OpenKit} {s : Bool} {t t' : CTree} (h : CTree.Agrees Kt s t t') (σ : ℕ → ℕ) :
    CTree.Agrees Kt s (t.mapLegs σ) (t'.mapLegs σ) := by
  refine ⟨?_, ?_, fun p hp κ ℓ => ?_⟩
  · rw [CTree.items_mapLegs, CTree.items_mapLegs, h.1]
  · rw [CTree.word_mapLegs, CTree.word_mapLegs, h.2.1]
  · rw [CTree.val_mapLegs, CTree.val_mapLegs, h.2.2 p hp κ]

end SymPlGH.Paper.Section14Record
