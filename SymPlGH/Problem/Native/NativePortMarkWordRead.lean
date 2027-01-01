module

public import SymPlGH.Problem.Native.NativePortMarkWordProgram

/-!
# Exact physical reads of a numbered mark append

The numeric writer uses the same local vertex as the marked port.
All other port currents and all local edge occurrences are retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open SymPlGH.TwoSorted.NativeRailPiece
open scoped Classical

variable {l r a : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {word : Fin a → Bool} (G : ResidueBoundaryGadget R word) (i : Fin a)

private theorem castBack {side other : Bool} (h : side = other) (marks : List (ShoreMark P side)) :
    (h.symm ▸ (h ▸ marks) : List (ShoreMark P side)) = marks := by
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Appending a mark word at port `i` appends it to the input at the socket number of that port. -/
theorem appendPortWord_input_at_number (side : Bool) (atSide : word i = side)
    (extra : List (ShoreMark P side)) :
    (G.appendPortWord i (atSide.symm ▸ extra)).input =
      G.input.appendMarkWordAt side (localSocketNumber (G.ports i)).2 extra := by
  have typed := G.typed i
  cases side with
  | false =>
    unfold appendPortWord
    split
    next actual =>
      rcases port : G.ports i with root | root
      · let appendLeft (more : List (Fin P.leftFields.length)) : FieldedInput P :=
          ⟨G.input.graph,
            (fun v => G.input.leftMarks v ++ if (Sum.inl v : G.OldVertex) = G.ports i then more else []),
            (fun v => G.input.rightMarks v ++ if (Sum.inr v : G.OldVertex) = G.ports i then [] else [])⟩
        let twice : List (ShoreMark P false) := actual ▸ (atSide.symm ▸ extra)
        change appendLeft twice = _
        have undone : twice = extra := by
          exact castBack atSide.symm extra
        rw [undone]
        unfold appendLeft FieldedInput.appendMarkWordAt
        congr 1
        · funext v
          simp only [port,Sum.inl.injEq,Fin.ext_iff,localSocketNumber,Sum.elim_inl]
        · funext v
          simp only [ite_self,List.append_nil]
      · rw [port,actual] at typed
        cases typed
    next actual =>
      exact (Bool.false_ne_true (atSide.symm.trans actual)).elim
  | true =>
    unfold appendPortWord
    split
    next actual =>
      exact (Bool.false_ne_true (actual.symm.trans atSide)).elim
    next actual =>
      rcases port : G.ports i with root | root
      · rw [port,actual] at typed
        cases typed
      · let appendRight (more : List (Fin P.rightFields.length)) : FieldedInput P :=
          ⟨G.input.graph,
            (fun v => G.input.leftMarks v ++ if (Sum.inl v : G.OldVertex) = G.ports i then [] else []),
            (fun v => G.input.rightMarks v ++ if (Sum.inr v : G.OldVertex) = G.ports i then more else [])⟩
        let twice : List (ShoreMark P true) := actual ▸ (atSide.symm ▸ extra)
        change appendRight twice = _
        have undone : twice = extra := by
          exact castBack atSide.symm extra
        rw [undone]
        unfold appendRight FieldedInput.appendMarkWordAt
        congr 1
        · funext v
          simp only [ite_self,List.append_nil]
        · funext v
          simp only [port,Sum.inr.injEq,Fin.ext_iff,localSocketNumber,Sum.elim_inr]

/-- Appending a mark word at a port does not change the socket numbers of the ports. -/
theorem appendPortWord_ports_numbered (extra : List (ShoreMark P (word i))) (j : Fin a) :
    localSocketNumber ((G.appendPortWord i extra).ports j) = localSocketNumber (G.ports j) := by
  unfold appendPortWord
  split <;> rfl

private theorem appendPortWord_port_at (extra : List (ShoreMark P (word i))) (j : Fin a) :
    HEq ((G.appendPortWord i extra).ports j) (G.ports j) := by
  unfold appendPortWord
  split <;> rfl

private theorem otherCurrent_of_left (input : FieldedInput P) (root : Fin input.graph.val.leftVertices)
    (v : ShoreVertices input.graph.val) (off : v ≠ .inl root) (marks : List (Fin P.leftFields.length)) :
    R.vertexCurrent (input.appendMarkWordAt false root.val marks) v = R.vertexCurrent input v := by
  rcases v with v | v
  · have notAt : v.val ≠ root.val := fun eq => off (congrArg Sum.inl (Fin.ext eq))
    simp only [FieldedInput.appendMarkWordAt,ResiduePalette.vertexCurrent,Sum.elim_inl]
    rw [ite_eq_right notAt,List.append_nil]
  · rfl

private theorem otherCurrent_of_right (input : FieldedInput P) (root : Fin input.graph.val.rightVertices)
    (v : ShoreVertices input.graph.val) (off : v ≠ .inr root) (marks : List (Fin P.rightFields.length)) :
    R.vertexCurrent (input.appendMarkWordAt true root.val marks) v = R.vertexCurrent input v := by
  rcases v with v | v
  · rfl
  · have notAt : v.val ≠ root.val := fun eq => off (congrArg Sum.inr (Fin.ext eq))
    simp only [FieldedInput.appendMarkWordAt,ResiduePalette.vertexCurrent,Sum.elim_inr]
    rw [ite_eq_right notAt,List.append_nil]

private theorem vertexCurrent_heq {first second : FieldedInput P} (same : first = second)
    {v : ShoreVertices first.graph.val} {w : ShoreVertices second.graph.val} (port : HEq v w) :
    R.vertexCurrent first v = R.vertexCurrent second w := by
  subst second
  cases port
  rfl

/-- Appending a mark word at port `i` does not change the current at any other port. -/
theorem appendPortWord_current_of_ne (extra : List (ShoreMark P (word i))) {j : Fin a} (off : j ≠ i) :
    (G.appendPortWord i extra).portCurrent j = G.portCurrent j := by
  have away : G.ports j ≠ G.ports i := fun hit => off (G.ports.injective hit)
  rcases root : G.ports i with left | right
  · have atSide : word i = false := (G.typed i).symm.trans (congrArg shoreSide root)
    let marks : List (ShoreMark P false) := atSide ▸ extra
    have back : atSide.symm ▸ marks = extra := by
      exact castBack atSide extra
    have input := G.appendPortWord_input_at_number i false atSide marks
    rw [back,root] at input
    exact (vertexCurrent_heq input (G.appendPortWord_port_at i extra j)).trans
      (otherCurrent_of_left G.input left (G.ports j) (fun eq => away (eq.trans root.symm)) marks)
  · have atSide : word i = true := (G.typed i).symm.trans (congrArg shoreSide root)
    let marks : List (ShoreMark P true) := atSide ▸ extra
    have back : atSide.symm ▸ marks = extra := by
      exact castBack atSide extra
    have input := G.appendPortWord_input_at_number i true atSide marks
    rw [back,root] at input
    exact (vertexCurrent_heq input (G.appendPortWord_port_at i extra j)).trans
      (otherCurrent_of_right G.input right (G.ports j) (fun eq => away (eq.trans root.symm)) marks)

end SymPlGH.TwoSorted.ResidueBoundaryGadget
