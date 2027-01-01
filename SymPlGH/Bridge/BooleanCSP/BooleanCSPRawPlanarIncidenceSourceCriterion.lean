module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSource
public import SymPlGH.Bridge.Challenge.ChallengeVertexIncidencePlane

/-!
# A numeric criterion for certified planar CSP incidence sources

The physical base printer has a canonical numeric result. An encoded
complete-incidence code with that exact result, accepted CSP variable
rotations, and a plane Euler certificate is a valid source for the
fixed-language compiler. This isolates the endpoint scan needed by
component printers from the source's geometric and encoding obligations.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- An exact base-printer record plus the accepted physical scan and
planarity certifies the official full-incidence CSP source. -/
theorem rawPlanarIncidenceValid_of_baseNumeric
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (raw : RawCode)
    (hleft : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.left).count edge = 1)
    (hright : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.right).count edge = 1)
    (hnumeric : raw.toNumeric =
      physicalBooleanCSPBaseNumericProgram.run
        (code, raw.left.map (fun row => row.ports.map Fin.val)))
    (haccepted : physicalRawRotationValidityProgram.run
      (code, raw.left.map (fun row => row.ports.map Fin.val)) = true)
    (hplane : raw.IsPlane) :
    RawPlanarIncidenceValid P language (code, raw) := by
  let rows := (rawIncidenceCSPPhysicalWordProgram.run (code, raw)).2
  have hrows : rows = raw.left.map
      (fun row => row.ports.map Fin.val) := by
    simp [rows]
  have hnumeric' : raw.toNumeric =
      physicalBooleanCSPBaseNumericProgram.run (code, rows) := by
    rw [hrows]
    exact hnumeric
  have haccepted' : physicalRawRotationValidityProgram.run
      (code, rows) = true := by
    rw [hrows]
    exact haccepted
  have hword : physicalBooleanCSPBaseWordProgram.run
      (code, rows) = encodeRawCode raw := by
    change numericRawCodeStatementWord
      (physicalBooleanCSPBaseNumericProgram.run (code, rows)) =
        encodeRawCode raw
    rw [← hnumeric']
    exact numericRawCodeStatementWord_toNumeric raw
  have hexpected := physicalRawRotationValidityProgram_baseWord_exact
    language code hwell rows haccepted'
  have hcode : raw = rawIncidenceExpectedCode
      P language code hwell rows haccepted' := by
    apply encodeRawCode_injective
    exact hword.symm.trans hexpected
  refine {
    wellFormed := hwell
    rotationAccepted := ?_
    codeMatches := ?_
    planar := ?_ }
  · simpa [rows] using haccepted'
  · exact hcode
  · have hcanonical :=
      (isPlane_iff_canonicalMapIsPlanar_of_incidence
        raw hleft hright).mp hplane
    have hany :
        ∃ (hl : ∀ edge : Fin raw.edgeCount,
            (sidePorts raw.left).count edge = 1)
          (hr : ∀ edge : Fin raw.edgeCount,
            (sidePorts raw.right).count edge = 1),
          (toMapCode raw (canonicalRotation raw hl hr)).IsPlanar :=
      ⟨hleft, hright, hcanonical⟩
    rw [hcode] at hany
    obtain ⟨_, _, hmap⟩ := hany
    change (physicalRawAcceptedIncidenceMap
      language code hwell rows haccepted').IsPlanar
    rw [physicalRawAcceptedIncidenceMap_eq_numbering]
    simpa only [rawIncidenceExpectedCode] using hmap

private theorem splitLengths_flatten_map_length
    {α : Type*} (rows : List (List α)) :
    (rows.map List.length).splitLengths rows.flatten = rows := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
      simp only [List.map_cons, List.flatten_cons,
        List.splitLengths_cons]
      simp [ih]

/-- The numeric base-printer match follows from zero geometry labels,
right-major edge names, and ordered agreement of constraint arities. -/
theorem rawPlanarIncidenceValid_of_rightMajor
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (raw : RawCode)
    (hleft : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.left).count edge = 1)
    (hright : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.right).count edge = 1)
    (hzeroLeft : ∀ row ∈ raw.left, row.label = 0)
    (hzeroRight : ∀ row ∈ raw.right, row.label = 0)
    (hmajor : (sidePorts raw.right).map Fin.val =
      List.range raw.edgeCount)
    (harities : raw.right.map (fun row => row.ports.length) =
      code.constraints.map (fun item => item.scope.length))
    (haccepted : physicalRawRotationValidityProgram.run
      (code, raw.left.map (fun row => row.ports.map Fin.val)) = true)
    (hplane : raw.IsPlane) :
    RawPlanarIncidenceValid P language (code, raw) := by
  let leftRows := raw.left.map (fun row => row.ports.map Fin.val)
  let rightRows := raw.right.map (fun row => row.ports.map Fin.val)
  have hflat : rightRows.flatten = List.range raw.edgeCount := by
    simpa [rightRows, sidePorts, List.flatMap_def,
      List.map_flatten, List.map_map, Function.comp_def] using hmajor
  have hcount : code.scopeEntryCount = raw.edgeCount := by
    rw [RawInstance.scopeEntryCount, ← harities]
    calc
      _ = (rightRows.map List.length).sum := by
        simp [rightRows, List.map_map, Function.comp_def]
      _ = rightRows.flatten.length := by simp
      _ = raw.edgeCount := by rw [hflat]; simp
  have hsplit :
      (code.constraints.map (fun item => item.scope.length)).splitLengths
        (List.range code.scopeEntryCount) = rightRows := by
    calc
      _ = (rightRows.map List.length).splitLengths
          rightRows.flatten := by
        rw [hcount, ← hflat, ← harities]
        simp [rightRows, List.map_map, Function.comp_def]
      _ = rightRows := splitLengths_flatten_map_length rightRows
  have hleftNumeric : raw.left.map Row.toNumeric =
      leftRows.map (fun ports => (0, ports)) := by
    simp only [leftRows, List.map_map]
    apply List.map_congr_left
    intro row hrow
    simp [Row.toNumeric, hzeroLeft row hrow]
  have hrightNumeric : raw.right.map Row.toNumeric =
      rightRows.map (fun ports => (0, ports)) := by
    simp only [rightRows, List.map_map]
    apply List.map_congr_left
    intro row hrow
    simp [Row.toNumeric, hzeroRight row hrow]
  have hnumeric : raw.toNumeric =
      physicalBooleanCSPBaseNumericProgram.run (code, leftRows) := by
    rw [physicalBooleanCSPBaseNumericProgram_run]
    change (raw.edgeCount,
        (raw.left.map Row.toNumeric, raw.right.map Row.toNumeric)) = _
    rw [hleftNumeric, hrightNumeric, hsplit, hcount]
  exact rawPlanarIncidenceValid_of_baseNumeric
    P language code hwell raw hleft hright hnumeric
      haccepted hplane

end SymPlGH.Bridge
