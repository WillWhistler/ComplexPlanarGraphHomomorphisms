module

public import SymPlGH.Paper.Section14RecordMoveWLPTrees

/-!
# The naming after the move at an unshaded doubled leaf (Lemma 14.11)

After the move the legs of the hanging trees of the leaf have new names (the renaming `σ`), and the readout leaf of
(B2) with its new key reads the new legs of the decoder (`leafNaming`). A tree of the record whose key is not the new
one reads the renamed names (`toCTree_leafNaming`), and does not change when the renaming fixes its legs
(`toCTree_leafNaming_fix`); the new readout leaf reads the legs of the decoder (`toCTree_leafNaming_readout`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The naming after the move**: the legs of the readout leaf with the key `key` are the names `n`; every other
leg has its old name renamed by `σ`. -/
def leafNaming (nm : Naming) (key : ℕ) (n : List ℕ) (σ : ℕ → ℕ) : Naming := fun κ s i =>
  if κ = key then n.getD i 0 else σ (nm κ s i)

variable (nm : Naming) (key : ℕ) (n : List ℕ) (σ : ℕ → ℕ)

/-- **A tree without the new key reads the renamed names.** -/
theorem toCTree_leafNaming (ws more : WordProgram) (hB : Backward ws) (t : RTree) (hb : t.NodesBelow ws.length)
    (hk : key ∉ t.keys) : t.toCTree (ws ++ more) (leafNaming nm key n σ) = (t.toCTree ws nm).mapLegs σ := by
  rw [RTree.toCTree_append ws more hB (Naming.comp σ nm) _ t hb fun κ hκ s i => ?_, RTree.toCTree_comp]
  have : κ ≠ key := fun e => hk (e ▸ hκ)
  simp [leafNaming, Naming.comp, this]

/-- **A tree without the new key whose legs the renaming fixes does not change.** -/
theorem toCTree_leafNaming_fix (ws more : WordProgram) (hB : Backward ws) (t : RTree) (hb : t.NodesBelow ws.length)
    (hk : key ∉ t.keys) (hfix : ∀ x ∈ (t.toCTree ws nm).legs, σ x = x) :
    t.toCTree (ws ++ more) (leafNaming nm key n σ) = t.toCTree ws nm := by
  rw [toCTree_leafNaming nm key n σ ws more hB t hb hk, CTree.mapLegs_of_fix σ _ hfix]

/-- **The new readout leaf reads the legs of the decoder.** -/
theorem toCTree_leafNaming_readout (ws : WordProgram) (k p : ℕ) (hp : (ws.word p).length = n.length) :
    (RTree.readout key k p 0).toCTree ws (leafNaming nm key n σ) = .decoder k n := by
  simp only [RTree.toCTree, peel, readoutC, names, leafNaming, if_true]
  congr 1
  rw [hp]
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

/-- A renaming of the names `y` to `y'` fixes every other name. -/
theorem renameTo_of_not_mem : ∀ {y y' : List ℕ} {x : ℕ}, x ∉ y → renameTo y y' x = x
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | a :: y, _ :: y', x, h => by
    have hxa : x ≠ a := fun e => h (by rw [e]; exact List.mem_cons_self)
    rw [renameTo_cons_ne y y' hxa]
    exact renameTo_of_not_mem fun hx => h (List.mem_cons_of_mem _ hx)

end SymPlGH.Paper.Section14Record
