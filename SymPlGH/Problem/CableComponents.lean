module

public import SymPlGH.Problem.CableRooted
public import SymPlGH.Problem.HolantRootedTargets

/-!
# Components of the cable of a code

The strands of one edge are joined in the variable graph of the cable, and a
path in the variable graph of the cable projects to a path between the edges
of its strands (`cable_reach_project`). The strand `s₀` of the edge of the
first strand of a part lies in that part (`cableTarget_in`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Cable

open PlanarHom PlanarHom.Complexity PlanarHom.GraphComponentCode SymPlGH.Statement SymPlGH.HolantNetwork

variable {w : ℕ}

/-- Consecutive ports of a row are joined in the variable graph. -/
theorem reach_consecutive (code : RawCode) (row : Row code.edgeCount) (hrow : row ∈ code.left ++ code.right)
    (k : ℕ) (hk : k + 1 < row.ports.length) :
    Reach (variableGraph code).edges row.ports[k].val row.ports[k + 1].val := by
  by_cases h : row.ports[k].val = row.ports[k + 1].val
  · rw [h]; exact Relation.ReflTransGen.refl
  · refine Relation.ReflTransGen.single ⟨h, (row.ports[k].val, row.ports[k + 1].val, 0), ?_, Or.inl ⟨rfl, rfl⟩⟩
    simp only [variableGraph, List.mem_flatMap, List.mem_map]
    refine ⟨row, hrow, (row.ports[k], row.ports[k + 1]), ?_, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨k, by simp; omega, by simp [List.getElem_zip, List.getElem_tail]⟩

/-- Reachability along an edge list is symmetric. -/
theorem reach_symm {es : List Edge} {u v : ℕ} (h : Reach es u v) : Reach es v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ st ih => exact Relation.ReflTransGen.head (adjacent_symm es st) ih

/-- Ports of a row between two positions are joined. -/
theorem reach_range (code : RawCode) (row : Row code.edgeCount) (hrow : row ∈ code.left ++ code.right)
    (i j : ℕ) (hij : i ≤ j) (hj : j < row.ports.length) :
    Reach (variableGraph code).edges row.ports[i].val row.ports[j].val := by
  induction j, hij using Nat.le_induction with
  | base => exact Relation.ReflTransGen.refl
  | succ j hij ih => exact (ih (by omega)).trans (reach_consecutive code row hrow j hj)

/-- **The strands of one edge are joined in the cable.** -/
theorem cable_strands_reach (code : RawCode)
    (leftCount : ∀ x : Fin code.edgeCount, (sidePorts code.left).count x = 1)
    (x : Fin code.edgeCount) (s t : Fin w) :
    Reach (variableGraph (cableCode w code)).edges (cableEdge x s).val (cableEdge x t).val := by
  obtain ⟨row, hrow, i, hi⟩ := exists_port code.left leftCount x
  have hrow' : cableRow w false row ∈ (cableCode w code).left ++ (cableCode w code).right :=
    List.mem_append_left _ (List.mem_map.mpr ⟨row, hrow, rfl⟩)
  have hlen : (cableRow w false row).ports.length = row.ports.length * w := length_cablePorts _ _
  have get : ∀ u : Fin w, (cableRow w false row).ports[i.val * w + u.val]'(by
      rw [hlen]; exact index_lt i.isLt u.isLt) = cableEdge x u := by
    intro u
    have := get_cableRow false row i u
    rw [hi] at this
    exact this
  have key : ∀ u v : Fin w, u.val ≤ v.val →
      Reach (variableGraph (cableCode w code)).edges (cableEdge x u).val (cableEdge x v).val := by
    intro u v huv
    rw [← get u, ← get v]
    exact reach_range _ _ hrow' _ _ (by omega) _
  rcases le_total s.val t.val with h | h
  · exact key s t h
  · exact reach_symm (key t s h)

/-- A step of the variable graph of the cable projects to a path between the
edges of its strands. -/
theorem cable_step_project (code : RawCode) {u v : ℕ}
    (h : Adjacent (variableGraph (cableCode w code)).edges u v) :
    Reach (variableGraph code).edges (u / w) (v / w) := by
  obtain ⟨_, e, he, hst⟩ := h
  simp only [variableGraph, List.mem_flatMap, List.mem_map] at he
  obtain ⟨row', hrow', pr, hpr, rfl⟩ := he
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hpr
  simp only [List.length_zip, List.length_tail] at hk
  have hk1 : k + 1 < row'.ports.length := by omega
  have pr1 : pr.1 = row'.ports[k] := by rw [← hkeq]; simp [List.getElem_zip]
  have pr2 : pr.2 = row'.ports[k + 1] := by rw [← hkeq]; simp [List.getElem_zip, List.getElem_tail]
  -- the row of the cable is the cable of a row
  have main : ∀ (side : Bool) (row : Row code.edgeCount), row ∈ code.left ++ code.right → row' = cableRow w side row →
      Reach (variableGraph code).edges (row'.ports[k].val / w) (row'.ports[k + 1].val / w) := by
    intro side row hrow hr
    subst hr
    have hlen : (cablePorts w side row.ports).length = row.ports.length * w := length_cablePorts _ _
    have hk1' : k + 1 < (cablePorts w side row.ports).length := hk1
    have hw : 0 < w := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · subst h0; rw [hlen, Nat.mul_zero] at hk1'; omega
      · exact h0
    show Reach _ (((cablePorts w side row.ports)[k]'(Nat.lt_of_succ_lt hk1')).val / w)
      (((cablePorts w side row.ports)[k + 1]'hk1').val / w)
    rw [getElem_cablePorts, getElem_cablePorts, cableEdge_val_div, cableEdge_val_div]
    have hk2 : (k + 1) / w < row.ports.length := by
      rw [hlen] at hk1'; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk1')
    by_cases hd : (k + 1) / w = k / w
    · simp only [hd]; exact Relation.ReflTransGen.refl
    · have hd' : (k + 1) / w = k / w + 1 := by
        have h1 : k / w ≤ (k + 1) / w := Nat.div_le_div_right (by omega)
        have h2 : (k + 1) / w ≤ k / w + 1 := by
          rw [Nat.div_le_iff_le_mul_add_pred hw]
          have := Nat.lt_div_mul_add (a := k) hw
          nlinarith [Nat.div_mul_le_self k w]
        omega
      have := reach_range code row hrow (k / w) ((k + 1) / w) (by omega) hk2
      simpa [hd'] using this
  have hside : (∃ row ∈ code.left, row' = cableRow w false row) ∨ (∃ row ∈ code.right, row' = cableRow w true row) := by
    rcases List.mem_append.mp hrow' with h | h
    · obtain ⟨row, hr, rfl⟩ := List.mem_map.mp h; exact Or.inl ⟨row, hr, rfl⟩
    · obtain ⟨row, hr, rfl⟩ := List.mem_map.mp h; exact Or.inr ⟨row, hr, rfl⟩
  have key : Reach (variableGraph code).edges (row'.ports[k].val / w) (row'.ports[k + 1].val / w) := by
    rcases hside with ⟨row, hr, h⟩ | ⟨row, hr, h⟩
    · exact main false row (List.mem_append_left _ hr) h
    · exact main true row (List.mem_append_right _ hr) h
  rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2
    rw [← h1, ← h2, pr1, pr2]; exact key
  · simp only at h1 h2
    rw [← h1, ← h2, pr1, pr2]; exact reach_symm key

/-- **A path of the cable projects to a path between the edges of its strands.** -/
theorem cable_reach_project (code : RawCode) {u v : ℕ} (h : Reach (variableGraph (cableCode w code)).edges u v) :
    Reach (variableGraph code).edges (u / w) (v / w) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih => exact ih.trans (cable_step_project code step)

/-- The strand `s₀` of the edge of the first strand of a part. -/
def cableTarget (w : ℕ) (s₀ : Fin w) (part : List ℕ) : ℕ := part.headD 0 / w * w + s₀.val

/-- **The chosen strand lies in its part.** -/
theorem cableTarget_in (code : RawCode)
    (leftCount : ∀ x : Fin code.edgeCount, (sidePorts code.left).count x = 1) (s₀ : Fin w) :
    TargetIn (cableCode w code) (cableTarget w s₀) := by
  intro j
  let P := (parts (variableGraph (cableCode w code)))[j]
  have hmem := head_mem_part (cableCode w code) j
  have hlt := head_lt (cableCode w code) j
  let q : Fin (code.edgeCount * w) := ⟨P.headD 0, hlt⟩
  have reach := cable_strands_reach code leftCount (strandEdge q) (strandIndex q) s₀
  rw [cableEdge_strand] at reach
  have eqt : (cableEdge (strandEdge q) s₀).val = cableTarget w s₀ P := rfl
  rw [eqt] at reach
  obtain ⟨xs, hxs, hq, ht⟩ := reach_together (variableGraph (cableCode w code)) (variableGraph_valid _)
    (by exact hlt) reach
  have := part_eq_of_common (variableGraph (cableCode w code)) _ _ hxs (List.getElem_mem _) _ hq hmem
  rw [this] at ht
  exact ht

end SymPlGH.Cable
