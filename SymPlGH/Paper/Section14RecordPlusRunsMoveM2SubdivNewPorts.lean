module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivYOccs
public import SymPlGH.Paper.Section14RecordPlusRunsTgtCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormFlat

/-!
# New nodes in the ports of old items (Lemma 14.8, Lemma 14.40, the new nodes)

A node of the program has no occurrence in the port of an earlier node, nor in the ports of items whose nodes are all
earlier (`portOccs_node_later`, `portOccs_ports_later`); so a new node of the subdivision occurs in no port of the old
items (`portOccs_ports_new`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P}

/-! ## New nodes in old ports -/

section New

variable (hF : Cat.FlatCat) {ws : WordProgram} (hB : Backward ws)
include hF hB

/-- **A node has no occurrence in the port of an earlier node.** -/
theorem portOccs_node_later {q p : ℕ} (hq : q < ws.length) (hpq : p < q) (b : Bool) :
    portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p, b) = [] :=
  portOccs_of_lt _ ((hF ws hB p (by omega) q hq).2.2 hpq)

/-- **A node has no occurrence in the ports of items of earlier nodes.** -/
theorem portOccs_ports_later {q : ℕ} (hq : q < ws.length) {l : List Item}
    (hl : ∀ i b, Item.node i b ∈ l → i < q) :
    ∀ w ∈ Cat.ports ws l, portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w = [] := by
  intro w hw
  simp only [PlusCatalogue.ports, List.mem_flatMap] at hw
  obtain ⟨it, hit, hw⟩ := hw
  cases it with
  | node i b =>
    simp only [PlusCatalogue.itemPorts, List.mem_singleton] at hw
    subst hw
    exact portOccs_node_later hF hB hq (hl i b hit) b
  | wire a =>
    simp only [PlusCatalogue.itemPorts, List.mem_map] at hw
    obtain ⟨l', hl', rfl⟩ := hw
    exact portOccs_leafAddr_nil (Cat.wl_listed a l' hl') (Cat.flatAddr_lt ws q hq) false

/-- **A new node has no occurrence in the ports of items of the old program.** -/
theorem portOccs_ports_new {n₀ q : ℕ} (hq : q < ws.length) (hnew : n₀ ≤ q) {l : List Item}
    {ws₀ : WordProgram} (hn : ws₀.length = n₀) (hl : ∀ it ∈ l, it.InProgram ws₀) :
    ∀ w ∈ Cat.ports ws l, portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w = [] := by
  refine portOccs_ports_later hF hB hq fun i b hi => ?_
  have := hl _ hi
  simp only [Item.InProgram] at this
  omega


end New

end SymPlGH.Paper.Section14Record
