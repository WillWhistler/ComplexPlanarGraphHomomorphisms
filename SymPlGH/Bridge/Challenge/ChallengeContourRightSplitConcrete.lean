module

public import SymPlGH.Bridge.Challenge.ChallengeContourRightSplitPlane

/-!
# One literal consecutive raw right-row split

An ordered right row whose port word is two nonempty consecutive
blocks may be replaced by two separate right rows without changing
the planar embedding. This includes loops and parallel edges on the
left shore: only the complete right incidence and cyclic order matter.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

private def mapRightContourRow (code : RawCode)
    (row : Row code.edgeCount) : List (Fin (code.edgeCount * 2)) :=
  row.ports.map (fun edge => dartEquiv code (edge, true))

private def mapLeftContourRows (code : RawCode) :
    List (List (Fin (code.edgeCount * 2))) :=
  code.left.map (fun row =>
    row.ports.map (fun edge => dartEquiv code (edge, false)))

/-- Zero-port right rows do not occur in any rotation, face, or
edge-containing component. Any replacement that preserves the list
of nonempty right rows therefore preserves planarity. -/
theorem rawCode_isPlane_of_right_activeRows_eq
    (code : RawCode) (rows : List (Row code.edgeCount))
    (hrows : rows.filter (fun row => !row.ports.isEmpty) =
      code.right.filter (fun row => !row.ports.isEmpty))
    (hplane : code.IsPlane) :
    ({code with right := rows} : RawCode).IsPlane := by
  obtain ⟨rotation, hmatches, heuler⟩ := hplane
  refine ⟨rotation, ⟨hmatches.1, ?_⟩, ?_⟩
  · intro row hrow port
    have hactive : !row.ports.isEmpty = true := by
      have hn : row.ports ≠ [] := by
        intro he
        have hlt := port.isLt
        simp [he] at hlt
      simp [List.isEmpty_iff, hn]
    have hm : row ∈ rows.filter (fun row => !row.ports.isEmpty) :=
      List.mem_filter.mpr ⟨hrow, hactive⟩
    rw [hrows] at hm
    exact hmatches.2 row (List.mem_filter.mp hm).1 port
  · have hactive :
        activeVertexCount ({code with right := rows} : RawCode) =
          activeVertexCount code := by
      unfold activeVertexCount
      exact congrArg
        (fun n => (code.left.filter
          (fun row => !row.ports.isEmpty)).length + n)
        (congrArg List.length hrows)
    rw [hactive]
    exact heuler

/-- Splitting one zero-port right row creates one additional isolated
right vertex and does not change the planar embedding. -/
theorem rawRightEmptySplit_isPlane
    (code : RawCode) (hplane : code.IsPlane)
    (pre post : List (Row code.edgeCount)) (oldLabel newLabel : ℕ)
    (hrows : code.right =
      pre ++ (⟨oldLabel, []⟩ : Row code.edgeCount) :: post) :
    ({code with right :=
      pre ++ (⟨newLabel, []⟩ : Row code.edgeCount) ::
        (⟨newLabel, []⟩ : Row code.edgeCount) :: post} : RawCode).IsPlane := by
  apply rawCode_isPlane_of_right_activeRows_eq code _ ?_ hplane
  rw [hrows]
  simp [List.filter_append]

/-- The physical source row is split at one cut between two nonempty
consecutive port blocks. Every edge name and every other row remains
literal, so the target remains componentwise planar. -/
theorem rawRightConsecutiveSplit_isPlane
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (hplane : code.IsPlane)
    (pre post : List (Row code.edgeCount))
    (oldLabel newLabel : ℕ)
    (a b : Fin code.edgeCount)
    (first second : List (Fin code.edgeCount))
    (hrows : code.right =
      pre ++ (⟨oldLabel, (a :: first) ++ (b :: second)⟩ : Row code.edgeCount) :: post) :
    ({ code with right :=
      pre ++ (⟨newLabel, a :: first⟩ : Row code.edgeCount) ::
        (⟨newLabel, b :: second⟩ : Row code.edgeCount) :: post } : RawCode).IsPlane := by
  let newRows : List (Row code.edgeCount) :=
    pre ++ (⟨newLabel, a :: first⟩ : Row code.edgeCount) ::
      (⟨newLabel, b :: second⟩ : Row code.edgeCount) :: post
  have hports : sidePorts newRows = sidePorts code.right := by
    rw [hrows]
    simp [newRows, sidePorts, List.flatMap_append]
  have hrightNew : ∀ edge : Fin code.edgeCount,
      (sidePorts newRows).count edge = 1 := by
    intro edge
    rw [hports]
    exact hright edge
  let before : List (List (Fin (code.edgeCount * 2))) :=
    mapLeftContourRows code ++ pre.map (mapRightContourRow code)
  let after : List (List (Fin (code.edgeCount * 2))) :=
    post.map (mapRightContourRow code)
  let headA := dartEquiv code (a, true)
  let headB := dartEquiv code (b, true)
  let restA := first.map (fun edge => dartEquiv code (edge, true))
  let restB := second.map (fun edge => dartEquiv code (edge, true))
  have hOld : mapContourRows code =
      before ++ (headA :: restA ++ headB :: restB) :: after := by
    simp [mapContourRows, rawContourRows, before, after,
      mapLeftContourRows, headA, headB,
      restA, restB, hrows, List.map_append, List.map_map,
      Function.comp_def, List.append_assoc]
    rfl
  have hNew : mapContourRows ({code with right := newRows} : RawCode) =
      before ++ (headA :: restA) :: (headB :: restB) :: after := by
    simp [mapContourRows, rawContourRows, before, after,
      mapLeftContourRows, headA, headB,
      restA, restB, newRows, List.map_append, List.map_map,
      Function.comp_def, List.append_assoc]
    rfl
  exact rawRightConsecutiveSplit_isPlane_of_contourRows
    code hleft hright hplane newRows hrightNew
    before after headA headB restA restB hOld hNew

end SymPlGH.Bridge
