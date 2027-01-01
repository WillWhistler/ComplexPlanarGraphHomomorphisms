module

public import SymPlGH.Even.Direct.DrawingMap
public import SymPlGH.Source.VertexRows

/-!
# The vertex rows of the map of a drawing

Lemma 14.23 (Section 14): the map of a drawing has one vertex per node, its
darts the ports of the node in their order. `Macro.nodeBlocks` lists, node by node, the first port
number and the number of ports; `Macro.toMap_vertexRows`: the blocks of consecutive port numbers
are vertex rows of `Macro.toMap`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.Rows

/-- The blocks of ports of the nodes from the offset `o`: (first port, number of ports). -/
def nodeBlocks : ℕ → List MacroVertex → List (ℕ × ℕ)
  | _, [] => []
  | o, v :: vs => (o,v.2.length) :: nodeBlocks (o + v.2.length) vs

/-- The ranges of the node blocks concatenate to the range of all ports. -/
theorem nodeBlocks_flatMap : ∀ (o : ℕ) (vs : List MacroVertex),
    (nodeBlocks o vs).flatMap (fun b => List.range' b.1 b.2) = List.range' o (vs.map fun v => v.2.length).sum
  | _, [] => rfl
  | o, v :: vs => by
      simp only [nodeBlocks,List.flatMap_cons,List.map_cons,List.sum_cons,nodeBlocks_flatMap (o + v.2.length) vs]
      simp

/-- Every node block lies between the offset and the offset plus the total ports. -/
theorem nodeBlocks_bound : ∀ (o : ℕ) (vs : List MacroVertex), ∀ b ∈ nodeBlocks o vs,
    o ≤ b.1 ∧ b.1 + b.2 ≤ o + (vs.map fun v => v.2.length).sum
  | _, [], b, hb => by simp [nodeBlocks] at hb
  | o, v :: vs, b, hb => by
      simp only [nodeBlocks,List.mem_cons] at hb
      rcases hb with rfl | hb
      · simp
      · have := nodeBlocks_bound (o + v.2.length) vs b hb
        simp only [List.map_cons,List.sum_cons]
        omega

/-- The rotation successor of the `i`-th port of a block. -/
theorem rotationTable_getD : ∀ (o : ℕ) (vs : List MacroVertex), ∀ b ∈ nodeBlocks o vs, ∀ i < b.2,
    (rotationTable o vs).getD (b.1 - o + i) 0 = b.1 + (i + 1) % b.2
  | _, [], b, hb, _, _ => by simp [nodeBlocks] at hb
  | o, v :: vs, b, hb, i, hi => by
      simp only [nodeBlocks,List.mem_cons] at hb
      rcases hb with rfl | hb
      · simp only [rotationTable,Nat.sub_self,Nat.zero_add]
        rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using hi)]
        simp [hi]
      · have bound := nodeBlocks_bound (o + v.2.length) vs b hb
        have := rotationTable_getD (o + v.2.length) vs b hb i hi
        simp only [rotationTable]
        rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp; omega)]
        rw [List.getD_eq_getElem?_getD] at this
        simp only [List.length_map,List.length_range]
        rw [← this]
        congr 2
        omega

/-- There is one port name per port of the nodes. -/
theorem portNames_length (m : Macro) : m.portNames.length = (m.2.2.map fun v => v.2.length).sum := by
  simp [Macro.portNames,List.length_flatMap]

/-- The row of a block, as darts of the map. -/
def blockRow (N : ℕ) (b : ℕ × ℕ) (h : b.1 + b.2 ≤ N) : List (Fin N) :=
  (List.finRange b.2).map fun k => ⟨b.1 + k.val,by omega⟩

/-- The vertex rows of the map of a drawing. -/
def Macro.toMapRows (m : Macro) : List (List (Fin m.toMap.dartCount)) :=
  (nodeBlocks 0 m.2.2).pmap (blockRow m.toMap.dartCount) fun b hb => by
    have := nodeBlocks_bound 0 m.2.2 b hb
    show b.1 + b.2 ≤ m.portNames.length
    rw [portNames_length]
    omega

/-- The flattened map rows are the darts of the map in order. -/
theorem toMapRows_val (m : Macro) :
    m.toMapRows.flatten.map Fin.val = List.range' 0 m.toMap.dartCount := by
  show _ = List.range' 0 m.portNames.length
  rw [portNames_length,← nodeBlocks_flatMap,Macro.toMapRows,List.map_flatten,List.map_pmap,List.flatMap]
  congr 1
  rw [List.pmap_eq_map_attach]
  conv_rhs => rw [← List.attach_map_subtype_val (nodeBlocks 0 m.2.2),List.map_map]
  refine List.map_congr_left fun b _ => ?_
  apply List.ext_getElem <;> simp [blockRow]

/-- **The vertex rows of a drawing's map**: the blocks of consecutive ports of the nodes. -/
theorem Macro.toMap_vertexRows (m : Macro) : VertexRows m.toMap.rotation m.toMapRows := by
  have hval := toMapRows_val m
  refine ⟨?_,fun d => ?_,fun row hrow d hd => ?_⟩
  · exact List.Nodup.of_map Fin.val (hval ▸ List.nodup_range' ..)
  · have : d.val ∈ m.toMapRows.flatten.map Fin.val := by rw [hval]; simp
    obtain ⟨e,he,hde⟩ := List.mem_map.mp this
    exact Fin.ext hde ▸ he
  · obtain ⟨b,hb,rfl⟩ := List.mem_pmap.mp hrow
    have hbound : b.1 + b.2 ≤ m.toMap.dartCount := by
      have := nodeBlocks_bound 0 m.2.2 b hb
      show b.1 + b.2 ≤ m.portNames.length
      rw [portNames_length]
      omega
    have nd : (blockRow m.toMap.dartCount b hbound).Nodup :=
      List.Nodup.map (fun x y h => Fin.ext (by simpa using h)) (List.nodup_finRange _)
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hd
    rw [List.formPerm_apply_getElem _ nd]
    have len : (blockRow m.toMap.dartCount b hbound).length = b.2 := by simp [blockRow]
    have hi' : i < b.2 := len ▸ hi
    apply Fin.ext
    have hlt : b.1 + (i + 1) % b.2 < m.toMap.dartCount := by
      have := Nat.mod_lt (i + 1) (by omega : 0 < b.2)
      omega
    have := rotationTable_getD 0 m.2.2 b hb i hi'
    simp only [Nat.sub_zero] at this
    have rot : (m.toMap.rotation ((blockRow m.toMap.dartCount b hbound)[i])).val = b.1 + (i + 1) % b.2 := by
      show (toDart ((rotationTable 0 m.2.2).getD _ 0) _).val = _
      simp only [blockRow,List.getElem_map,List.getElem_finRange,Fin.val_cast]
      rw [this]
      simp [toDart,hlt]
    rw [rot]
    simp [blockRow]

end SymPlGH.Record.Direct
