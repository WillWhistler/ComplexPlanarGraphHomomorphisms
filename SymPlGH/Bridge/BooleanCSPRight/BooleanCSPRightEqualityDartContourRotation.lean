module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityTerminalRightRows
public import SymPlGH.Source.Permutation.PermutationContourRowsRotation

/-!
# Raw CSP rotation as an ordered contour-row product

The generic contour-head contraction theorem acts on disjoint cyclic
words. A complete raw incidence code supplies exactly those words:
each left and right physical row is tagged by its shore, and the
flattened word lists partition all darts once.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source.Permutation

/-- Literal tagged dart words of every ordered raw incidence row. -/
def rightEqualityRawDartRows (code : RawCode) :
    List (List (Dart code)) :=
  code.left.map (fun row => row.ports.map (fun edge => (edge, false))) ++
  code.right.map (fun row => row.ports.map (fun edge => (edge, true)))

/-- The dart rows of a code concatenate to the left darts followed by the right darts. -/
theorem rightEqualityRawDartRows_flatten (code : RawCode) :
    (rightEqualityRawDartRows code).flatten =
      (sidePorts code.left).map (fun edge => (edge, false)) ++
      (sidePorts code.right).map (fun edge => (edge, true)) := by
  simp [rightEqualityRawDartRows, sidePorts, List.map_flatten,
    List.map_map, List.flatMap_def, Function.comp_def]

/-- Unit incidence on each shore makes the two tagged word families
jointly duplicate-free, including arbitrary empty rows. -/
theorem rightEqualityRawDartRows_nodup (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    (rightEqualityRawDartRows code).flatten.Nodup := by
  rw [rightEqualityRawDartRows_flatten]
  have hnLeft : (sidePorts code.left).Nodup :=
    List.nodup_iff_count_eq_one.mpr (fun edge _ => hleft edge)
  have hnRight : (sidePorts code.right).Nodup :=
    List.nodup_iff_count_eq_one.mpr (fun edge _ => hright edge)
  apply List.Nodup.append
  · exact hnLeft.map (by intro a b h; exact congrArg Prod.fst h)
  · exact hnRight.map (by intro a b h; exact congrArg Prod.fst h)
  · intro dart hfirst hsecond
    obtain ⟨edge₀, _, h₀⟩ := List.mem_map.mp hfirst
    obtain ⟨edge₁, _, h₁⟩ := List.mem_map.mp hsecond
    have hbit := congrArg Prod.snd (h₀.trans h₁.symm)
    cases hbit

/-- The generic disjoint-contour rotation advances precisely in the
raw code's ordered left and right rows. -/
theorem rightEqualityRawDartRows_rotationMatches (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    RotationMatches code
      (contourRowsRotation (rightEqualityRawDartRows code)) := by
  have hn := rightEqualityRawDartRows_nodup code hleft hright
  constructor
  · intro row hrow port
    let tagged := row.ports.map (fun edge => (edge, false))
    have htagged : tagged ∈ rightEqualityRawDartRows code :=
      List.mem_append_left _ (List.mem_map_of_mem hrow)
    have htaggedN : tagged.Nodup :=
      (List.nodup_flatten.mp hn).1 tagged htagged
    have hportBound : port.val < tagged.length := by simp [tagged]
    have hpoint : (row.ports.get port, false) ∈ tagged := by
      simp [tagged, List.get_eq_getElem]
    have hrotation := contourRowsRotation_apply_of_mem_row hn htagged hpoint
    have hform := List.formPerm_apply_getElem tagged htaggedN
      port.val hportBound
    calc
      contourRowsRotation (rightEqualityRawDartRows code)
          (row.ports.get port, false) =
        tagged.formPerm (row.ports.get port, false) := hrotation
      _ = (row.nextPort port, false) := by
        simpa [tagged, Row.nextPort, List.get_eq_getElem]
          using hform
  · intro row hrow port
    let tagged := row.ports.map (fun edge => (edge, true))
    have htagged : tagged ∈ rightEqualityRawDartRows code :=
      List.mem_append_right _ (List.mem_map_of_mem hrow)
    have htaggedN : tagged.Nodup :=
      (List.nodup_flatten.mp hn).1 tagged htagged
    have hportBound : port.val < tagged.length := by simp [tagged]
    have hpoint : (row.ports.get port, true) ∈ tagged := by
      simp [tagged, List.get_eq_getElem]
    have hrotation := contourRowsRotation_apply_of_mem_row hn htagged hpoint
    have hform := List.formPerm_apply_getElem tagged htaggedN
      port.val hportBound
    calc
      contourRowsRotation (rightEqualityRawDartRows code)
          (row.ports.get port, true) =
        tagged.formPerm (row.ports.get port, true) := hrotation
      _ = (row.nextPort port, true) := by
        simpa [tagged, Row.nextPort, List.get_eq_getElem]
          using hform

/-- The canonical raw CSP rotation is exactly the product of cyclic
form permutations on its literal tagged dart rows. -/
theorem rightEqualityRawDartRows_eq_canonicalRotation (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    contourRowsRotation (rightEqualityRawDartRows code) =
      canonicalRotation code hleft hright :=
  rotationMatches_unique code hleft hright _
    (rightEqualityRawDartRows_rotationMatches code hleft hright)

end SymPlGH.Bridge
