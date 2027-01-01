module

public import SymPlGH.Paper.Section14PlusDiscNodeInv
public import SymPlGH.Paper.Section14PlusDiscTextGeometrySound

/-!
# The expansions of the composite nodes standing in `D⁺` (Section 14.10, Lemma 14.47)

For a node standing in `D⁺` the expansions of its children are the earlier expansions at the paths of the node:
an application and a composite of maps are composites of the expansions of their two nodes (`Record.xAt_comp_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

/-- **The expansion of an application standing in `D⁺`** is the composite of the expansions of its argument and its
map, both earlier nodes. -/
theorem Record.xAt_apply {i o m a : ℕ} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.apply m a)) :
    a < i ∧ m < i ∧ Record.xAt Cat K r i = .comp (Record.xAt Cat K r a) (Record.xAt Cat K r m) := by
  obtain ⟨c, hc, -⟩ := hw
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hc' := hc
  rw [plusAt_eq _ _ _ _ _ hi, he'] at hc'
  simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
  obtain ⟨x, hx, y, hy, rfl⟩ := hc'
  by_cases ha : a < i
  · by_cases hm : m < i
    · rw [if_pos ha] at hx
      rw [if_pos hm] at hy
      refine ⟨ha, hm, ?_⟩
      simp [Record.xAt, hc, hx, hy]
    · rw [if_neg hm] at hy; cases hy
  · rw [if_neg ha] at hx; cases hx

/-- **The expansion of a composite of maps standing in `D⁺`** is the composite of the expansions of its two nodes, both
earlier nodes. -/
theorem Record.xAt_mcomp {i o a b : ℕ} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.mcomp a b)) :
    a < i ∧ b < i ∧ Record.xAt Cat K r i = .comp (Record.xAt Cat K r a) (Record.xAt Cat K r b) := by
  obtain ⟨c, hc, -⟩ := hw
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hc' := hc
  rw [plusAt_eq _ _ _ _ _ hi, he'] at hc'
  simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
  obtain ⟨x, hx, y, hy, rfl⟩ := hc'
  by_cases ha : a < i
  · by_cases hb : b < i
    · rw [if_pos ha] at hx
      rw [if_pos hb] at hy
      refine ⟨ha, hb, ?_⟩
      simp [Record.xAt, hc, hx, hy]
    · rw [if_neg hb] at hy; cases hy
  · rw [if_neg ha] at hx; cases hx

end SymPlGH.Paper.Section14Record
