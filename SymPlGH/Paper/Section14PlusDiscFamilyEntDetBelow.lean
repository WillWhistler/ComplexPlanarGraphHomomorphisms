module

public import SymPlGH.Paper.Section14CompositeTreeCutsTree
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameExpand

/-! # Port bounds at a detached tree -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {t : RTree} {l : List Item} {r : Record} {i w : ℕ}

/-- Every port of the reversed dual list lies in the initial part of the program. -/
theorem detEntPorts (hNB : t.NodesBelow ws.length) (hl : t.items = some l) :
    ∀ q ∈ (Cat.ports ws (dualItems l)).reverse, q.1 < Cat.n1 ws := by
  intro q hq
  exact PlusCatalogue.ports_low (Cat := Cat) _ (dualItems_inProgram' (rtree_items_inProgram t hNB l hl))
    q (List.mem_reverse.mp hq)

/-- Apply this with ValueHyps.below at a node or RunInv.exprsBelow at an outcome. -/
theorem detEntBelow (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (he : r.exprs[i]? = some (.detached t w)) : t.NodesBelow r.program.length :=
  hbelow _ (List.mem_of_getElem? he)


end SymPlGH.Paper.Section14Record
