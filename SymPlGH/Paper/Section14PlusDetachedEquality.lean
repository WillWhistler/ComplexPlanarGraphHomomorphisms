module

public import SymPlGH.Paper.Section14PlusDetachedTree

/-!
# An equality tensor of a detached tree (proof of Lemma 14.36, with Lemma 14.43)

The disc, the tree map, the items and the keys of a subtree whose root is an equality tensor are those of its further
subtrees, so its disc simulates its bent tree map where theirs does (`equalityCase`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite

variable {d : ℕ} {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (Dt : PTData P.R.signature d)
  (X : CompressedExpansion P.R.signature) (i : ℕ) (s : Bool)

/-- **The case of an equality tensor**: its disc simulates its bent tree map where that of its further subtrees
does. -/
theorem equalityCase : EqualityCase Cat ws leg Dt X i s := by
  intro cs j h G Δ j' φ j'' l hD hφ hl hb hsp
  have hD' : detForest Cat ws leg i s cs j G = some (Δ, j') := by simpa only [detTree] using hD
  have hφ' : Cat.forestMap ws leg i s cs j = some (φ, j'') := by simpa only [PlusCatalogue.treeMap] using hφ
  have hl' : cs.items = some l := by simpa only [RTree.items] using hl
  have hk : (treeKeys Cat leg i s (.equality cs) j).1 = (forestKeys Cat leg i s cs j).1 := by
    rw [treeKeys]
  rw [hk]
  exact h G Δ j' φ j'' l hD' hφ' hl' (by simpa only [RTree.NodesBelow] using hb)
    (by simpa only [RTree.SpellsV] using hsp)

end SymPlGH.Paper.Section14Record
