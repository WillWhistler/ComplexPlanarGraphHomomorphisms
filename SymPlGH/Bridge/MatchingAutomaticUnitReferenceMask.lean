module

public import SymPlGH.Bridge.MatchingReferenceSelectorCorrect
public import SymPlGH.Bridge.MatchingAutomaticOrientationPfaffian
public import SymPlGH.Bridge.MatchingUnitWeightRequestProgram

/-!
# A paid unit-weight reference mask

The automatic planar orientation and the fixed-scan Pfaffian selector
are composed after replacing all edge weights by one.  The output
stays aligned with the original right-row positions, even for an
empty code.  The selected mask is perfect once the source shows that the
unit-weight Pfaffian is nonzero.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured
open scoped Classical

/-- One standard-TM2 program pays for automatic orientation,
unitization, and every deletion query of the matching selector. -/
noncomputable def automaticUnitReferenceMaskProgram
    {d : ℕ} (P : Presentation d) (degrees : List ℕ) :
    Program (ValidEvenMatchingWeightedCode P degrees) (List Bool)
      (validEvenMatchingWeightedCodeEncoding P degrees)
      (listBitEncoding boolBitEncoding) :=
  (validEvenMatchingReferenceMaskProgram P degrees).comp
    ((unitWeightMatchingRequestProgram P degrees).comp
      (automaticMatchingRequestProgram P degrees))

/-- The unit reference mask program runs the even matching reference mask program. -/
@[simp] theorem automaticUnitReferenceMaskProgram_run
    {d : ℕ} (P : Presentation d) (degrees : List ℕ)
    (input : ValidEvenMatchingWeightedCode P degrees) :
    (automaticUnitReferenceMaskProgram P degrees).run input =
      (validEvenMatchingReferenceMaskProgram P degrees).run
        (unitWeightMatchingRequest P degrees
          (automaticMatchingRequest P degrees input)) := rfl

/-- Nonzero unit-weight Pfaffian makes the paid mask a perfect
selection in exactly the input's original edge-row indexing. -/
theorem automaticUnitReferenceMaskProgram_perfect_of_nonzero
    {d : ℕ} (P : Presentation d) (degrees : List ℕ)
    (input : ValidEvenMatchingWeightedCode P degrees)
    {m : ℕ} (hvertices : input.val.1.left.length = 2 * m)
    (hnonzero :
      (validEvenMatchingPfaffianProgram P degrees).run
        (unitWeightMatchingRequest P degrees
          (automaticMatchingRequest P degrees input)) ≠ 0) :
    IsPerfectSelection
      (allMatchingGraphEdges degrees (unitWeights input.val.2)
        input.val.1
        (rawCodeWellFormed_unitWeights degrees input.val.2
          input.val.1 input.property.1) hvertices)
      (bitKeepFinset
        ((automaticUnitReferenceMaskProgram P degrees).run input)) := by
  let request := unitWeightMatchingRequest P degrees
    (automaticMatchingRequest P degrees input)
  have hselected :=
    (validEvenMatchingReferenceMaskProgram_perfect_of_nonzero
      P degrees request hvertices hnonzero).1
  rw [automaticUnitReferenceMaskProgram_run]
  exact (isPerfectSelection_reorient_iff _ _ _).mp hselected

end SymPlGH.Bridge
