module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPairChordOriginalPortLift
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordSelectedOldLeft

/-!
# Original incidence row through one pair chord

Every old edge is injected into the enlarged code. Its unique left
incidence stays in the same numbered variable row, including either
of the two modified rows and ports after the insertion point.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

private theorem rowPort_cast_row_val {edgeCount : ℕ}
    {first second : List (Row edgeCount)}
    (h : first = second) (port : RowPort second) :
    ((h.symm ▸ port : RowPort first).1).val = port.1.val := by
  cases h
  rfl

private theorem rowPort_cast_edge {edgeCount : ℕ}
    {first second : List (Row edgeCount)}
    (h : first = second) (port : RowPort second) :
    edgeAt first (h.symm ▸ port : RowPort first) =
      edgeAt second port := by
  cases h
  rfl

/-- Lift any old left-port incidence to the same numbered row in
the enlarged physical source. -/
theorem PairChordSelectedRows.oldLeftPort_sameRow
    {base : RawCode} (sites : PairChordSelectedRows base)
    (old : RowPort base.left) :
    ∃ current : RowPort sites.rawCode.left,
      current.1.val = old.1.val ∧
      edgeAt sites.rawCode.left current =
        pairChordOldEdge base (edgeAt base.left old) := by
  rcases old with ⟨row, port⟩
  by_cases hfirst : row = sites.firstRow
  · subst row
    refine ⟨⟨sites.firstTargetRow, sites.firstOldMapPort port⟩,
      rfl, ?_⟩
    exact sites.firstOldMapPort_current port
  by_cases hsecond : row = sites.secondRow
  · subst row
    refine ⟨⟨sites.secondTargetRow, sites.secondOldMapPort port⟩,
      rfl, ?_⟩
    exact sites.secondOldMapPort_current port
  · refine ⟨⟨sites.otherLeftTargetRow row,
        sites.otherLeftTargetPort row hfirst hsecond port⟩,
      rfl, ?_⟩
    exact sites.otherLeftTargetPort_current row hfirst hsecond port

/-- Relabelling the appended right binary row leaves the left row of
each original right occurrence unchanged. The target unit-incidence
certificate is supplied by its fixed-language source record. -/
theorem caiFuPairChordLiftRightPort_leftRow_val
    (base : RawCode) (sites : PairChordSelectedRows base)
    (binaryLabel : ℕ)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hcurrent : ∀ edge : Fin
      (caiFuDoubleOnePairChordCode base sites binaryLabel).edgeCount,
      (sidePorts
        (caiFuDoubleOnePairChordCode base sites binaryLabel).left).count edge = 1)
    (position : RowPort base.right) :
    (caiFuLeftSiteOfRight
      (caiFuDoubleOnePairChordCode base sites binaryLabel)
      hcurrent
      (caiFuPairChordLiftRightPort base sites binaryLabel position)).1.val =
      (caiFuLeftSiteOfRight base hleft position).1.val := by
  let code := caiFuDoubleOnePairChordCode base sites binaryLabel
  let old : RowPort base.left := caiFuLeftSiteOfRight base hleft position
  obtain ⟨current, hrow, hedge⟩ := sites.oldLeftPort_sameRow old
  have hleftEq : code.left = sites.rawCode.left :=
    caiFuDoubleOnePairChordCode_left base sites binaryLabel
  let current' : RowPort code.left := hleftEq.symm ▸ current
  have hcurrentRow : current'.1.val = old.1.val := by
    exact (rowPort_cast_row_val hleftEq current).trans hrow
  have hcurrentEdge : edgeAt code.left current' =
      pairChordOldEdge base (edgeAt base.left old) := by
    exact (rowPort_cast_edge hleftEq current).trans hedge
  have hsite : caiFuLeftSiteOfRight code hcurrent
      (caiFuPairChordLiftRightPort base sites binaryLabel position) =
      current' := by
    apply (edgeAt_bijective code.left hcurrent).1
    rw [caiFuLeftSiteOfRight_edge, hcurrentEdge]
    rw [caiFuLeftSiteOfRight_edge base hleft position]
    exact caiFuPairChordLiftRightPort_edge
      base sites binaryLabel position
  rw [hsite]
  exact hcurrentRow

end SymPlGH.Bridge
