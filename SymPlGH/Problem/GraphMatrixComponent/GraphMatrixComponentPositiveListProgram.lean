module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentRawListProgram
public import SymPlGH.Encoding.Subtype

/-!
# Positive public codes for every printed component

The raw writer always produces well-formed binary graph words. On a
checked source's canonical root row, every selected root has itself
as an origin, so each output is a positive public graph code. The
proof-erased list encoding is the raw writer's exact byte output.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- The positive public code of the component at a root. -/
def positiveCodeAtFixedRoot
    (code : Code)
    (root : { root : Fin code.val.variableCount //
      root ∈ fixedComponentRoots (edgesOfCode code) }) :
    PositiveCode := by
  let origins := (compactFiberVertices
    (edgesOfCode code) root.val).map Fin.val
  have hactive : root.val ∈
      activeComponentRoots (edgesOfCode code) :=
    (mem_fixedComponentRoots_iff (edgesOfCode code) root.val).mp
      root.prop
  have hpositive : 0 < origins.length := by
    simpa [origins] using
      compactFiberVertices_pos_of_active
        (edgesOfCode code) root.val hactive
  exact compactPositiveCode origins code.val.constraints hpositive

/-- The finite ordered list of positive connected-component source
codes, using the physical sorted-origin numbering. -/
def compactPositiveComponentList (code : Code) :
    List PositiveCode :=
  (fixedComponentRoots (edgesOfCode code)).attach.map
    (positiveCodeAtFixedRoot code)

/-- Erasing the checked proofs from the positive list gives exactly
the total raw writer's output list. -/
theorem rawCompactComponentList_eq_positive_erase
    (code : Code) :
    rawCompactComponentList code =
      (compactPositiveComponentList code).map
        (fun positive => positive.val.val) := by
  unfold rawCompactComponentList compactPositiveComponentList
  rw [← repeatedComponentLabelsProgram_run,
    repeatedComponentLabelsProgram_eq_componentRoots,
    fixedRootIndices_componentRoots]
  simp only [List.map_map]
  rw [← List.attach_map_val]
  apply List.map_congr_left
  intro root _
  simp [positiveCodeAtFixedRoot, compactPositiveCode,
    compactCheckedCode, rawCompactCodeForRoot,
    fiberOriginIndices_componentRoots]

/-- The public positive-code list is a standard TM2 output by exact
encoding transport from the checked raw-list writer. -/
noncomputable def compactPositiveComponentListProgram :
    Program Code (List PositiveCode) bitEncoding
      (listBitEncoding positiveBitEncoding) := by
  have hpoly : PolytimeComputable bitEncoding
      (listBitEncoding positiveBitEncoding)
      compactPositiveComponentList := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := compactPositiveComponentList)
      (raw := rawCompactComponentListProgram.polytime)
    · intro _; rfl
    · intro code
      rw [rawCompactComponentListProgram_run]
      rw [rawCompactComponentList_eq_positive_erase]
      exact (listBitEncoding_encode_map_of_encode_eq
        positiveBitEncoding RawInstance.complexityBitEncoding
        (fun positive : PositiveCode => positive.val.val)
        (by intro positive; rfl)
        (compactPositiveComponentList code))
  exact Program.ofPolytime bitEncoding
    (listBitEncoding positiveBitEncoding)
    compactPositiveComponentList hpoly

/-- The positive component list program lists the components. -/
@[simp] theorem compactPositiveComponentListProgram_run
    (code : Code) :
    compactPositiveComponentListProgram.run code =
      compactPositiveComponentList code := rfl

end SymPlGH.Problem.GraphMatrix
