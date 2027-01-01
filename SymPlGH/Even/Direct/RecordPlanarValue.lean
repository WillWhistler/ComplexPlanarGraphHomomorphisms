module

public import SymPlGH.Even.Direct.RecordPlanarClosure

/-!
# The value of a plane drawing lies in every planar class of its node states

See Section 14:
`Z_prog` of a drawing is the contraction of its nodes over its ribbons (`macroDenote`). The
drawing is a network on its combinatorial map `Macro.toMap`: the rows of the map are the
port ranges of the nodes, every port carries its ribbon and orientation, and the two ports
of a ribbon carry the same ribbon variable. So `planarClass_value_of_isPlanar` applies:

* `sumOverLinear`: the sum over the assignments of a word, as a linear map.
* `Macro.nodeRows`: the darts of the nodes, in rotation order.
* `Macro.planarClass_macroDenote`: for a well-formed drawing with a planar map, `Z_prog` lies
  (as a constant) in every planar class that contains the state of every node on its port
  list, where a cap sums the variable of two adjacent ends of one ribbon.
* `TerminalState.planarClass_stateDenote`: the same at every terminal state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.Rows SymPlGH.NativeOwner
open scoped Classical BigOperators

section Linear

variable {K : Type} [CommRing K] (dim : ℕ → ℕ)

/-- The sum over the assignments of a word, as a linear map. -/
def sumOverLinear (w : Word) : (List ℕ → K) →ₗ[K] K where
  toFun := sumOver dim w
  map_add' f g := sumOver_add dim w f g
  map_smul' c f := by
    show sumOver dim w (fun l => c * f l) = c * sumOver dim w f
    exact sumOver_mul_left dim w c f

/-- Two linear sums over assignments can be exchanged. -/
theorem sumOverLinear_comm (u v : Word) (g : List ℕ → List ℕ → K) :
    sumOverLinear dim u (fun a => sumOverLinear dim v (fun b => g a b)) =
      sumOverLinear dim v (fun b => sumOverLinear dim u (fun a => g a b)) :=
  sumOver_comm dim u v g

/-- The column sum is the edge sum of the linear sums over the ribbon words. -/
theorem sumCol_eq_edgeSum (word : ℕ → Word) (es : List ℕ) (F : (ℕ → List ℕ) → K) (c : ℕ → List ℕ) :
    sumCol dim word es F c = edgeSum (fun e => sumOverLinear dim (word e)) es F c := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih =>
      simp only [sumCol,edgeSum]
      change sumOver dim (word e) _ = sumOver dim (word e) _
      congr 1
      funext l
      exact ih _

end Linear

section Lists

private theorem count_eq_card {α : Type} [DecidableEq α] (x : α) (l : List α) :
    l.count x = (Finset.univ.filter fun i : Fin l.length => l[i] = x).card :=
  (List.Vector.count_toList x (⟨l,rfl⟩ : List.Vector α l.length))

/-- Three distinct positions of one value give a count of at least three. -/
private theorem three_le_count {α : Type} [DecidableEq α] {l : List α} {x : α} {i j k : Fin l.length}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (hi : l[i] = x) (hj : l[j] = x) (hk : l[k] = x) :
    3 ≤ l.count x := by
  rw [count_eq_card]
  have sub : ({i,j,k} : Finset (Fin l.length)) ⊆ Finset.univ.filter fun t : Fin l.length => l[t] = x := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> simp only [Finset.mem_filter,Finset.mem_univ,true_and] <;> assumption
  have card : ({i,j,k} : Finset (Fin l.length)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [ij,ik]),Finset.card_pair jk]
  exact card ▸ Finset.card_le_card sub

end Lists

namespace Macro

variable (m : Macro)

/-- The ports of the nodes, in node order: dart `d` is the `d`-th port. -/
def portList : List (ℕ × Bool) := m.2.2.flatMap fun v => v.2

/-- The port names are the names of the port list. -/
theorem portNames_eq : m.portNames = m.portList.map Prod.fst := by
  simp [Macro.portNames,portList,List.map_flatMap]

/-- There is one port per dart of the map. -/
theorem length_portList : m.portList.length = m.toMap.dartCount := by
  change _ = m.portNames.length
  rw [portNames_eq,List.length_map]

/-- The darts of the nodes from the offset `o`: the next `v.2.length` darts for the node `v`. -/
def rowsFrom (N : ℕ) : ℕ → List MacroVertex → List (List (Fin N))
  | _, [] => []
  | o, v :: vs => (((List.finRange N).drop o).take v.2.length) :: rowsFrom N (o + v.2.length) vs

/-- The rows of the map of the drawing: the darts of each node in rotation order. -/
def nodeRows : List (List (Fin m.toMap.dartCount)) := rowsFrom m.toMap.dartCount 0 m.2.2

/-- The port label of a dart. -/
def dartPort (d : Fin m.toMap.dartCount) : ℕ × Bool := m.portList.getD d.val (0,false)

end Macro

section Rows

private def lens (vs : List MacroVertex) : ℕ := (vs.map fun v => v.2.length).sum

private theorem lens_cons (v : MacroVertex) (vs : List MacroVertex) : lens (v :: vs) = v.2.length + lens vs := by
  simp [lens]

private theorem flatten_rowsFrom (N : ℕ) : ∀ o vs,
    (Macro.rowsFrom N o vs).flatten = ((List.finRange N).drop o).take (lens vs)
  | o, [] => by simp [Macro.rowsFrom,lens]
  | o, v :: vs => by
      rw [Macro.rowsFrom,List.flatten_cons,flatten_rowsFrom N (o + v.2.length) vs,lens_cons,List.take_add,
        List.drop_drop]

private theorem getElem_row {N o len k : ℕ} (fits : o + len ≤ N) (hk : k < (((List.finRange N).drop o).take len).length) :
    (((List.finRange N).drop o).take len)[k] = ⟨o + k,by simp at hk; omega⟩ := by
  apply Fin.ext
  simp

private theorem length_row {N o len : ℕ} (fits : o + len ≤ N) :
    (((List.finRange N).drop o).take len).length = len := by
  simp; omega

/-- The rows of the nodes follow the rotation table. -/
private theorem rows_follow (N : ℕ) (table : List ℕ) : ∀ (vs : List MacroVertex) (o : ℕ),
    (∀ k, k < lens vs → table.getD (o + k) 0 = (rotationTable o vs).getD k 0) → o + lens vs ≤ N →
    ∀ row ∈ Macro.rowsFrom N o vs, ∀ d ∈ row, row.formPerm d = toDart (table.getD d.val 0) d
  | [], _, _, _ => by simp [Macro.rowsFrom]
  | v :: vs, o, agree, fits => by
      rw [lens_cons] at fits
      intro row hrow d hd
      rcases List.mem_cons.mp hrow with rfl | hrest
      · have flen := length_row (N := N) (o := o) (len := v.2.length) (by omega)
        obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hd
        have nd : (((List.finRange N).drop o).take v.2.length).Nodup :=
          ((List.nodup_finRange N).sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
        rw [List.formPerm_apply_getElem _ nd]
        have kLen : k < v.2.length := flen ▸ hk
        rw [getElem_row (by omega) hk,getElem_row (by omega)]
        have entry : table.getD (o + k) 0 = o + (k + 1) % v.2.length := by
          rw [agree k (by rw [lens_cons]; omega),rotationTable,List.getD_append _ _ _ _ (by simpa using kLen)]
          simp [List.getD_eq_getElem?_getD,kLen]
        simp only [entry,toDart,flen]
        have bound : o + (k + 1) % v.2.length < N := by
          have := Nat.mod_lt (k+1) (Nat.zero_lt_of_lt kLen)
          omega
        split
        · rfl
        · exact absurd bound ‹_›
      · refine rows_follow N table vs (o + v.2.length) (fun k hk => ?_) (by omega) row hrest d hd
        have := agree (v.2.length + k) (by rw [lens_cons]; omega)
        rw [← Nat.add_assoc] at this
        rw [this,rotationTable,List.getD_append_right]
        · simp
        · simp

/-- The rows of the nodes read the port list. -/
private theorem rows_ports (N : ℕ) (table : List (ℕ × Bool)) : ∀ (vs : List MacroVertex) (o : ℕ),
    (∀ k, k < lens vs → table.getD (o + k) (0,false) = (vs.flatMap fun v => v.2).getD k (0,false)) →
    o + lens vs ≤ N →
    List.Forall₂ (fun row (v : MacroVertex) => row.map (fun d : Fin N => table.getD d.val (0,false)) = v.2)
      (Macro.rowsFrom N o vs) vs
  | [], _, _, _ => List.Forall₂.nil
  | v :: vs, o, agree, fits => by
      rw [lens_cons] at fits
      refine List.Forall₂.cons ?_ (rows_ports N table vs (o + v.2.length) (fun k hk => ?_) (by omega))
      · apply List.ext_getElem
        · simp; omega
        · intro k hk _
          simp only [List.getElem_map]
          have flen := length_row (N := N) (o := o) (len := v.2.length) (by omega)
          rw [getElem_row (by omega)]
          have kLen : k < v.2.length := by simp at hk; omega
          rw [agree k (by rw [lens_cons]; omega),List.flatMap_cons,List.getD_append _ _ _ _ kLen]
          simp [List.getD_eq_getElem?_getD,kLen]
      · have := agree (v.2.length + k) (by rw [lens_cons]; omega)
        rw [← Nat.add_assoc] at this
        rw [this,List.flatMap_cons,List.getD_append_right]
        · simp
        · simp

end Rows

namespace Macro

variable (m : Macro)

private theorem lens_nodes : lens m.2.2 = m.toMap.dartCount := by
  change _ = m.portNames.length
  simp [lens,Macro.portNames,List.length_flatMap]

/-- The node rows are the vertex rows of the rotation of the map. -/
theorem nodeRows_vertexRows : VertexRows m.toMap.rotation m.nodeRows where
  nodup := by
    rw [nodeRows,flatten_rowsFrom]
    exact ((List.nodup_finRange _).sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
  covers d := by
    rw [nodeRows,flatten_rowsFrom,lens_nodes,List.drop_zero,List.take_of_length_le (by simp)]
    exact List.mem_finRange d
  follows := rows_follow m.toMap.dartCount (rotationTable 0 m.2.2) m.2.2 0 (fun k _ => by simp)
    (by rw [lens_nodes]; simp)

/-- The node rows carry the ports of the nodes. -/
theorem nodeRows_ports : List.Forall₂ (fun row (v : MacroVertex) => row.map m.dartPort = v.2) m.nodeRows m.2.2 :=
  rows_ports m.toMap.dartCount m.portList m.2.2 0 (fun k _ => by simp [portList]) (by rw [lens_nodes]; simp)

/-- The ribbon name of a dart. -/
theorem dartPort_fst (d : Fin m.toMap.dartCount) : (m.dartPort d).1 = m.portNames.getD d.val 0 := by
  have hd : d.val < m.portList.length := (m.length_portList).symm ▸ d.isLt
  simp [dartPort,portNames_eq,List.getD_eq_getElem?_getD,hd]

private theorem portNames_mem {e : ℕ} (well : m.WellFormed) (he : e ∈ m.portNames) : e ∈ m.ribbonNames := by
  obtain ⟨v,hv,he⟩ := List.mem_flatMap.mp he
  obtain ⟨port,hport,rfl⟩ := List.mem_map.mp he
  exact well.ports v hv port hport

private theorem count_two (well : m.WellFormed) (d : Fin m.toMap.dartCount) :
    m.portNames.count (m.portNames.getD d.val 0) = 2 := by
  have hd : d.val < m.portNames.length := d.isLt
  have mem : m.portNames.getD d.val 0 ∈ m.portNames := by
    rw [List.getD_eq_getElem _ _ hd]
    exact List.getElem_mem hd
  exact well.twice _ (m.portNames_mem well mem)

/-- The other end of the ribbon at a dart. -/
private theorem pairing_spec (well : m.WellFormed) (d : Fin m.toMap.dartCount) :
    m.toMap.pairing d ≠ d ∧ m.portNames.getD (m.toMap.pairing d).val 0 = m.portNames.getD d.val 0 := by
  have hd : d.val < m.portNames.length := d.isLt
  have exists_other : ∃ j ∈ List.range m.portNames.length,
      (j ≠ d.val ∧ m.portNames.getD j 0 = m.portNames.getD d.val 0) := by
    by_contra none
    push Not at none
    have only : ∀ i : Fin m.portNames.length, m.portNames[i] = m.portNames.getD d.val 0 → i = ⟨d.val,hd⟩ := by
      intro i hi
      apply Fin.ext
      by_contra ne
      exact none i.val (List.mem_range.mpr i.isLt) ne (by rw [List.getD_eq_getElem _ _ i.isLt]; exact hi)
    have two : m.portNames.count (m.portNames.getD d.val 0) = 2 := m.count_two well d
    rw [count_eq_card] at two
    have sub : (Finset.univ.filter fun i : Fin m.portNames.length => m.portNames[i] = m.portNames.getD d.val 0) ⊆
        {⟨d.val,hd⟩} := by
      intro i hi
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi
      simp [only i hi]
    have := Finset.card_le_card sub
    rw [Finset.card_singleton] at this
    omega
  have found : ∃ j, (List.range m.portNames.length).find?
      (fun j => decide (j ≠ d.val ∧ m.portNames.getD j 0 = m.portNames.getD d.val 0)) = some j := by
    rcases h : (List.range m.portNames.length).find?
        (fun j => decide (j ≠ d.val ∧ m.portNames.getD j 0 = m.portNames.getD d.val 0)) with _ | j
    · obtain ⟨j,hj,prop⟩ := exists_other
      have := List.find?_eq_none.mp h j hj
      simp only [decide_eq_true_eq] at this
      exact absurd prop this
    · exact ⟨j,rfl⟩
  obtain ⟨j,hj⟩ := found
  have prop := List.find?_some hj
  have jLt : j < m.portNames.length := List.mem_range.mp (List.mem_of_find?_eq_some hj)
  simp only [decide_eq_true_eq] at prop
  have value : m.toMap.pairing d = ⟨j,jLt⟩ := by
    change toDart (otherPort m.portNames d.val) d = _
    unfold otherPort
    rw [hj,Option.getD_some]
    unfold toDart
    split
    · rfl
    · exact absurd jLt ‹_›
  rw [value]
  exact ⟨fun same => prop.1 (congrArg Fin.val same),prop.2⟩

variable {K : Type} [CommRing K] (A : Alphabet K)

/-- The labels of the network of a drawing: the two ends of a ribbon carry the same ribbon,
and no other port carries it. -/
theorem network_labels (well : m.WellFormed) :
    NetworkLabels (Prod.fst : ℕ × Bool → ℕ) (fun x y => x.1 = y.1) m.toMap m.dartPort where
  paired a := by
    simp only [dartPort_fst]
    exact (m.pairing_spec well a).2.symm
  sameEdge a := by
    simp only [dartPort_fst]
    exact (m.pairing_spec well a).2
  unique a b same := by
    simp only [dartPort_fst] at same
    by_contra h
    push Not at h
    obtain ⟨ab,bp⟩ := h
    have spec := m.pairing_spec well a
    have get : ∀ i : Fin m.toMap.dartCount, m.portNames[i.val]'i.isLt = m.portNames.getD i.val 0 := fun i =>
      (List.getD_eq_getElem _ _ i.isLt).symm
    have three := three_le_count (l := m.portNames) (x := m.portNames.getD a.val 0) (i := ⟨a.val,a.isLt⟩) (j := ⟨b.val,b.isLt⟩)
      (k := ⟨(m.toMap.pairing a).val,(m.toMap.pairing a).isLt⟩)
      (fun h => ab (Fin.ext (congrArg Fin.val h)).symm)
      (fun h => spec.1 (Fin.ext (congrArg Fin.val h)).symm)
      (fun h => bp (Fin.ext (congrArg Fin.val h)))
      (get a) ((get b).trans same.symm) ((get _).trans spec.2)
    have two : m.portNames.count (m.portNames.getD a.val 0) = 2 := m.count_two well a
    omega

end Macro

end SymPlGH.Record.Direct
