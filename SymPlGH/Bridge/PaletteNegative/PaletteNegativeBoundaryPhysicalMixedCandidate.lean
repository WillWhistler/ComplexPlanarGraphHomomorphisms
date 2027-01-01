module

public import SymPlGH.Bridge.Numeric.NumericRawRowReorderProgram
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalLeftPerm
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalRightPerm
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuReverseIncidenceSource

/-!
# Concrete padded and permuted physical CSP incidence code

The final physical substitution is planar. We append one isolated
left row for each copied free circle, then reorder both shores to
the generic OpenCSP writer's numeric vertex order. This module keeps
the physical edge names; a later right-major normalization renames
them by the flattened right-port order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable (Q : Presentation 2)
  (table : (Fin 3 → Fin 2) → Q.K)
  (actual : PaletteFormalBoundary Q.palette
    (fun _ : Fin 3 => false))
  (scalar : Q.K) (hscalar : scalar ≠ 0)
  (htable : ∀ ports : Fin 3 → Fin 2,
    actual.sourceValue ports = scalar * table ports)
  (source : PlaneInput
    (Q.extend [] [caiFuActualTernarySignature table]))
  (selected : RawInstance.CheckedInstance (fixedTableFamily 3))
  (hcount : foreignVertexCount Q.palette
    (canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source).code =
      selected.val.constraints.length)

/-- The padded final raw code. -/
noncomputable def actualCanonicalPaddedRaw : RawCode :=
  actual.padCopiedCircles selected
    (actualCanonicalFinalRaw Q table actual scalar hscalar htable source)

/-- The padded physical code with source variable rows, copied
left/circle rows, and copied right constraints in the generic writer
order. -/
noncomputable def actualCanonicalMixedCandidate : RawCode := by
  let padded := actualCanonicalPaddedRaw Q table actual scalar hscalar
    htable source selected
  let left := actualCanonicalPaddedLeftPerm Q table actual scalar
    hscalar htable source selected hcount
  let right := actualCanonicalFinalRightPerm Q table actual scalar
    hscalar htable source
  exact padded.permuteWholeRows left right

/-- The source-paid indexed-row machine computes the exact numeric
image of the planar candidate from its padded physical numeric code
and the two inverse permutation tables. -/
theorem numericRawRowReorderProgram_actualCanonicalMixedCandidate :
    let padded := actualCanonicalPaddedRaw Q table actual scalar hscalar
      htable source selected
    let left := actualCanonicalPaddedLeftPerm Q table actual scalar
      hscalar htable source selected hcount
    let right := actualCanonicalFinalRightPerm Q table actual scalar
      hscalar htable source
    numericRawRowReorderProgram.run
      (padded.toNumeric,
        (List.ofFn fun target : Fin padded.left.length =>
          (left.symm target).val,
         List.ofFn fun target : Fin padded.right.length =>
          (right.symm target).val)) =
      (actualCanonicalMixedCandidate Q table actual scalar hscalar
        htable source selected hcount).toNumeric := by
  dsimp only
  exact numericRawRowReorderProgram_typed _ _ _

/-- The canonical mixed candidate is plane. -/
theorem actualCanonicalMixedCandidate_isPlane :
    (actualCanonicalMixedCandidate Q table actual scalar hscalar
      htable source selected hcount).IsPlane := by
  let final := (eliminateForeignLabels Q []
    [caiFuActualTernarySignature table]
    (caiFuActualTernaryPhysicalFamily Q table actual scalar
      hscalar htable)
    (canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source)).final
  have hplane : (actualCanonicalFinalRaw Q table actual scalar hscalar
      htable source).IsPlane := by
    exact (final.recoveredInput Q).property.2
  have hpad := actual.padCopiedCircles_isPlane selected
    (actualCanonicalFinalRaw Q table actual scalar hscalar htable source)
    hplane
  exact RawCode.permuteWholeRows_isPlane _ _ _ hpad

/-- Every edge occurs once among the left ports of the canonical mixed candidate. -/
theorem actualCanonicalMixedCandidate_leftOnce :
    ∀ edge : Fin (actualCanonicalMixedCandidate Q table actual scalar
      hscalar htable source selected hcount).edgeCount,
      (sidePorts (actualCanonicalMixedCandidate Q table actual scalar
        hscalar htable source selected hcount).left).count edge = 1 := by
  let padded := actualCanonicalPaddedRaw Q table actual scalar hscalar
    htable source selected
  let left : Equiv.Perm (Fin padded.left.length) :=
    actualCanonicalPaddedLeftPerm Q table actual scalar hscalar
      htable source selected hcount
  let right : Equiv.Perm (Fin padded.right.length) :=
    actualCanonicalFinalRightPerm Q table actual scalar hscalar
      htable source
  let final := (eliminateForeignLabels Q []
    [caiFuActualTernarySignature table]
    (caiFuActualTernaryPhysicalFamily Q table actual scalar
      hscalar htable)
    (canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source)).final
  have hfinal := (final.recoveredInput Q).property.1.2.2.1
  have hpadded : ∀ edge : Fin padded.edgeCount,
      (sidePorts padded.left).count edge = 1 := by
    intro edge
    change (sidePorts (appendIsolatedLeftRows
      (actualCanonicalFinalRaw Q table actual scalar hscalar htable source)
      (selected.val.constraints.length * actual.gadget.shape.circles)
        ).left).count edge = 1
    rw [appendIsolatedLeftRows_sidePorts]
    exact hfinal edge
  intro edge
  change (sidePorts (padded.permuteWholeRows left right).left).count
    edge = 1
  exact (padded.permuteWholeRows_left_count left right edge).trans
    (hpadded edge)

/-- Every edge of the canonical mixed candidate occurs exactly once on the right side. -/
theorem actualCanonicalMixedCandidate_rightOnce :
    ∀ edge : Fin (actualCanonicalMixedCandidate Q table actual scalar
      hscalar htable source selected hcount).edgeCount,
      (sidePorts (actualCanonicalMixedCandidate Q table actual scalar
        hscalar htable source selected hcount).right).count edge = 1 := by
  let padded := actualCanonicalPaddedRaw Q table actual scalar hscalar
    htable source selected
  let left : Equiv.Perm (Fin padded.left.length) :=
    actualCanonicalPaddedLeftPerm Q table actual scalar hscalar
      htable source selected hcount
  let right : Equiv.Perm (Fin padded.right.length) :=
    actualCanonicalFinalRightPerm Q table actual scalar hscalar
      htable source
  let final := (eliminateForeignLabels Q []
    [caiFuActualTernarySignature table]
    (caiFuActualTernaryPhysicalFamily Q table actual scalar
      hscalar htable)
    (canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source)).final
  have hfinal := (final.recoveredInput Q).property.1.2.2.2
  have hpadded : ∀ edge : Fin padded.edgeCount,
      (sidePorts padded.right).count edge = 1 := hfinal
  intro edge
  change (sidePorts (padded.permuteWholeRows left right).right).count
    edge = 1
  exact (padded.permuteWholeRows_right_count left right edge).trans
    (hpadded edge)

/-- Every right row of the canonical mixed candidate is valid. -/
theorem actualCanonicalMixedCandidate_rightValid :
    ∀ row ∈ (actualCanonicalMixedCandidate Q table actual scalar
      hscalar htable source selected hcount).right,
      row.Valid Q.palette.right := by
  let padded := actualCanonicalPaddedRaw Q table actual scalar hscalar
    htable source selected
  let left : Equiv.Perm (Fin padded.left.length) :=
    actualCanonicalPaddedLeftPerm Q table actual scalar hscalar
      htable source selected hcount
  let right : Equiv.Perm (Fin padded.right.length) :=
    actualCanonicalFinalRightPerm Q table actual scalar hscalar
      htable source
  let final := (eliminateForeignLabels Q []
    [caiFuActualTernarySignature table]
    (caiFuActualTernaryPhysicalFamily Q table actual scalar
      hscalar htable)
    (canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source)).final
  have hfinal := (final.recoveredInput Q).property.1.2.1
  have hpadded : ∀ row ∈ padded.right,
      row.Valid Q.palette.right := hfinal
  intro row hrow
  change row ∈ (padded.permuteWholeRows left right).right at hrow
  exact hpadded row
    ((padded.permuteWholeRows_right_perm left right).mem_iff.mp hrow)

/-- Physically rename every edge by its flattened right-port
position, the convention used by the generic numeric CSP writer. -/
noncomputable def actualCanonicalMixedRightMajor : RawCode :=
  let candidate := actualCanonicalMixedCandidate Q table actual scalar
    hscalar htable source selected hcount
  candidate.renameEdges
    (rawCodeRightMajorPermutation candidate
      (actualCanonicalMixedCandidate_rightOnce Q table actual scalar
        hscalar htable source selected hcount))

/-- The right ports of the canonical mixed right-major code are `0, 1, ..., edgeCount - 1` in
    order. -/
theorem actualCanonicalMixedRightMajor_rightPorts :
    (sidePorts (actualCanonicalMixedRightMajor Q table actual scalar
      hscalar htable source selected hcount).right).map Fin.val =
      List.range (actualCanonicalMixedRightMajor Q table actual scalar
        hscalar htable source selected hcount).edgeCount := by
  exact rawCodeRightMajor_rightPorts _
    (actualCanonicalMixedCandidate_rightOnce Q table actual scalar
      hscalar htable source selected hcount)

/-- The canonical mixed construction is plane. -/
theorem actualCanonicalMixedRightMajor_isPlane :
    (actualCanonicalMixedRightMajor Q table actual scalar hscalar
      htable source selected hcount).IsPlane := by
  exact rawCodeRightMajor_isPlane _
    (actualCanonicalMixedCandidate_rightOnce Q table actual scalar
      hscalar htable source selected hcount)
    (actualCanonicalMixedCandidate_isPlane Q table actual scalar
      hscalar htable source selected hcount)

/-- The canonical mixed construction uses each edge once on the left. -/
theorem actualCanonicalMixedRightMajor_leftOnce :
    ∀ edge : Fin (actualCanonicalMixedRightMajor Q table actual scalar
      hscalar htable source selected hcount).edgeCount,
      (sidePorts (actualCanonicalMixedRightMajor Q table actual scalar
        hscalar htable source selected hcount).left).count edge = 1 := by
  exact (rawCodeComplete_renameEdges _
    (actualCanonicalMixedCandidate_leftOnce Q table actual scalar
      hscalar htable source selected hcount)
    (actualCanonicalMixedCandidate_rightOnce Q table actual scalar
      hscalar htable source selected hcount) _).1

/-- The canonical mixed construction uses each edge once on the right. -/
theorem actualCanonicalMixedRightMajor_rightOnce :
    ∀ edge : Fin (actualCanonicalMixedRightMajor Q table actual scalar
      hscalar htable source selected hcount).edgeCount,
      (sidePorts (actualCanonicalMixedRightMajor Q table actual scalar
        hscalar htable source selected hcount).right).count edge = 1 := by
  exact (rawCodeComplete_renameEdges _
    (actualCanonicalMixedCandidate_leftOnce Q table actual scalar
      hscalar htable source selected hcount)
    (actualCanonicalMixedCandidate_rightOnce Q table actual scalar
      hscalar htable source selected hcount) _).2

/-- Every right row of the canonical mixed construction is valid. -/
theorem actualCanonicalMixedRightMajor_rightValid :
    ∀ row ∈ (actualCanonicalMixedRightMajor Q table actual scalar
      hscalar htable source selected hcount).right,
      row.Valid Q.palette.right := by
  intro row hrow
  let candidate := actualCanonicalMixedCandidate Q table actual scalar
    hscalar htable source selected hcount
  let rename := rawCodeRightMajorPermutation candidate
    (actualCanonicalMixedCandidate_rightOnce Q table actual scalar
      hscalar htable source selected hcount)
  change row ∈ candidate.right.map (Row.mapEdges rename) at hrow
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
  exact (Row.valid_mapEdges _ _ _).2
    (actualCanonicalMixedCandidate_rightValid Q table actual scalar
      hscalar htable source selected hcount old hold)

end SymPlGH.Bridge
