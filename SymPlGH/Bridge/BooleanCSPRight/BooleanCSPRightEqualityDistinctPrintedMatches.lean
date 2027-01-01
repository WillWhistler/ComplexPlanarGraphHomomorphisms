module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityDistinctFirstLeft

/-! The complete printed rotation after splicing two distinct equality variables. -/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement SymPlGH.Source SymPlGH.Source.Permutation

private theorem every_splice_left_row (base : RawCode) (start : ℕ) (inside : start + 1 < base.edgeCount)
    (first second : Fin base.left.length) (P : Row (base.edgeCount - 2) → Prop)
    (join : P ⟨(base.left.get first).label, rightEqualityJoinedPorts base start inside first second⟩)
    (vacant : P ⟨(base.left.get second).label, []⟩)
    (other : ∀ i, i ≠ first → i ≠ second →
      P (rightEqualitySurvivingRow base.edgeCount start inside (base.left.get i))) :
    ∀ row ∈ rightEqualitySpliceLeftRows base start inside first second, P row := by
  intro row mem
  unfold rightEqualitySpliceLeftRows at mem
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
  by_cases hfirst : i = first
  · simpa only [ite_eq_left hfirst, rightEqualityJoinedPorts, rightEqualityFirstEdge, rightEqualitySecondEdge]
      using join
  · by_cases hsecond : i = second
    · simpa only [ite_eq_right hfirst, ite_eq_left hsecond] using vacant
    · simpa only [ite_eq_right hfirst, ite_eq_right hsecond] using other i hfirst hsecond

private def RotWord {edges : ℕ} (rotation : Equiv.Perm (Fin edges × Bool)) (ports : List (Fin edges)) : Prop :=
  ∀ x ∈ ports.map (fun edge => (edge, false)), rotation x = (ports.map (fun edge => (edge, false))).formPerm x

private def RotRow {edges : ℕ} (rotation : Equiv.Perm (Fin edges × Bool)) (row : Row edges) : Prop :=
  ∀ port : Fin row.ports.length, rotation (row.ports.get port, false) = (row.nextPort port, false)

private theorem join_rot_word (base : RawCode) (start : ℕ) (inside : start + 1 < base.edgeCount)
    (chosen : Fin base.right.length) (first second : Fin base.left.length) (distinct : first ≠ second)
    (left : ∀ edge : Fin base.edgeCount, (sidePorts base.left).count edge = 1)
    (right : ∀ edge : Fin base.edgeCount, (sidePorts base.right).count edge = 1)
    (word : (base.right.get chosen).ports.map Fin.val = [start, start + 1])
    (firstPort : rightEqualityFirstEdge base.edgeCount start inside ∈ (base.left.get first).ports)
    (secondPort : rightEqualitySecondEdge base.edgeCount start inside ∈ (base.left.get second).ports) :
    RotWord
      (rightEqualityTwoNonloopPrintedRotation base start inside
        (rawPermutationSystem base (contourRowsRotation (rightEqualityRawDartRows base))))
      (rightEqualityJoinedPorts base start inside first second) :=
  rightEqualityTwoNonloopPrintedRotation_joinedWord base start inside chosen first second distinct
    left right word firstPort secondPort

private theorem rotRow_of_word {edges : ℕ} (rotation : Equiv.Perm (Fin edges × Bool))
    (row : Row edges) (nodup : row.ports.Nodup) (word : RotWord rotation row.ports) : RotRow rotation row :=
  rightEquality_joinedPortWord_matches row rotation nodup word

private theorem rightEqualityTwoNonloopPrintedRotation_leftMatches
    (base : RawCode) (start : ℕ) (inside : start + 1 < base.edgeCount)
    (chosen : Fin base.right.length) (first second : Fin base.left.length) (distinct : first ≠ second)
    (left : ∀ edge : Fin base.edgeCount, (sidePorts base.left).count edge = 1)
    (right : ∀ edge : Fin base.edgeCount, (sidePorts base.right).count edge = 1)
    (word : (base.right.get chosen).ports.map Fin.val = [start, start + 1])
    (firstPort : rightEqualityFirstEdge base.edgeCount start inside ∈ (base.left.get first).ports)
    (secondPort : rightEqualitySecondEdge base.edgeCount start inside ∈ (base.left.get second).ports) :
    ∀ row ∈ rightEqualitySpliceLeftRows base start inside first second,
      RotRow
        (rightEqualityTwoNonloopPrintedRotation base start inside
          (rawPermutationSystem base (contourRowsRotation (rightEqualityRawDartRows base))))
        row := by
  let source := contourRowsRotation (rightEqualityRawDartRows base)
  let printed := rightEqualityTwoNonloopPrintedRotation base start inside (rawPermutationSystem base source)
  let fused : Row (base.edgeCount - 2) :=
    ⟨(base.left.get first).label, rightEqualityJoinedPorts base start inside first second⟩
  have fusedNodup : fused.ports.Nodup :=
    rightEqualityJoinedPorts_nodup base start inside chosen first second distinct left
  have sourceMatches : RotationMatches base source :=
    rightEqualityRawDartRows_rotationMatches base left right
  have join : RotRow printed fused :=
    rotRow_of_word printed fused fusedNodup
      (join_rot_word base start inside chosen first second distinct left right word firstPort secondPort)
  have vacant : RotRow printed ⟨(base.left.get second).label, []⟩ := by
    exact fun port => Fin.elim0 port
  have other (i : Fin base.left.length) (hfirst : i ≠ first) (hsecond : i ≠ second) :
      RotRow printed (rightEqualitySurvivingRow base.edgeCount start inside (base.left.get i)) :=
    rightEqualityTwoNonloopPrintedRotation_otherLeft base start inside first second i
      hfirst hsecond left firstPort secondPort source sourceMatches
  exact every_splice_left_row base start inside first second (RotRow printed) join vacant other

private def RotRight {edges : ℕ} (rotation : Equiv.Perm (Fin edges × Bool)) (row : Row edges) : Prop :=
  ∀ port : Fin row.ports.length, rotation (row.ports.get port, true) = (row.nextPort port, true)

private theorem rotationMatches_of_ordered_rows {edges : ℕ}
    (left right : List (Row edges)) (rotation : Equiv.Perm (Fin edges × Bool))
    (leftMatches : ∀ row ∈ left, RotRow rotation row)
    (rightMatches : ∀ row ∈ right, RotRight rotation row) :
    RotationMatches ⟨edges, left, right⟩ rotation :=
  ⟨leftMatches, rightMatches⟩

private theorem everyRight_of_twoNonloop
    (base : RawCode) (start : ℕ) (inside : start + 1 < base.edgeCount)
    (chosen : Fin base.right.length)
    (rightWord : (sidePorts base.right).map Fin.val = List.range base.edgeCount)
    (word : (base.right.get chosen).ports.map Fin.val = [start, start + 1])
    (source : Equiv.Perm (Dart base)) (sourceMatches : RotationMatches base source) :
    ∀ row ∈ rightEqualitySpliceRightRows base start inside chosen,
      RotRight (rightEqualityTwoNonloopPrintedRotation base start inside (rawPermutationSystem base source)) row := by
  exact rightEqualityTwoNonloopTransportedRotation_rightMatches base start inside
    chosen rightWord word source sourceMatches

/-- The printed rotation for two distinct ends matches the code. -/
theorem rightEqualityTwoNonloopPrintedRotation_matches
    (base : RawCode) (start : ℕ) (inside : start + 1 < base.edgeCount)
    (chosen : Fin base.right.length) (first second : Fin base.left.length) (distinct : first ≠ second)
    (left : ∀ edge : Fin base.edgeCount, (sidePorts base.left).count edge = 1)
    (right : ∀ edge : Fin base.edgeCount, (sidePorts base.right).count edge = 1)
    (rightWord : (sidePorts base.right).map Fin.val = List.range base.edgeCount)
    (word : (base.right.get chosen).ports.map Fin.val = [start, start + 1])
    (firstPort : rightEqualityFirstEdge base.edgeCount start inside ∈ (base.left.get first).ports)
    (secondPort : rightEqualitySecondEdge base.edgeCount start inside ∈ (base.left.get second).ports) :
    RotationMatches (rightEqualityPhysicalSpliceCode base start inside chosen first second)
      (rightEqualityTwoNonloopPrintedRotation base start inside
        (rawPermutationSystem base (contourRowsRotation (rightEqualityRawDartRows base)))) := by
  let source := contourRowsRotation (rightEqualityRawDartRows base)
  have sourceMatches : RotationMatches base source :=
    rightEqualityRawDartRows_rotationMatches base left right
  let printed := rightEqualityTwoNonloopPrintedRotation base start inside (rawPermutationSystem base source)
  exact rotationMatches_of_ordered_rows
    (rightEqualitySpliceLeftRows base start inside first second)
    (rightEqualitySpliceRightRows base start inside chosen) printed
    (rightEqualityTwoNonloopPrintedRotation_leftMatches base start inside
      chosen first second distinct left right word firstPort secondPort)
    (everyRight_of_twoNonloop base start inside chosen rightWord word source sourceMatches)

end SymPlGH.Bridge
