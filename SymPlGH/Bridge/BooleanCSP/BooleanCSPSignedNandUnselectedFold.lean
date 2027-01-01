module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandSelectedTargetRotation

/-!
# Unselected old binary darts in the signed-NAND leaf schedule

If no unary insertion selects a given old binary left dart, every
physical marker step preserves its LR base successor. The premise is
about actual source-paid sites rather than arbitrary control words.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Complexity.TM2ThreadedListFold
open PlanarHom.Complexity

/-- The final physical schedule preserves an old binary left-dart
successor when no unary at its variable selects that old site. -/
theorem caiFuSignedNandBinarySchedule_oldUnselected
    (input : CaiFuSignedNandPlanarSource)
    (edge : Fin (2 * input.val.edges.length))
    (hunselected : ∀ index : Fin input.val.unaries.length,
      caiFuSignedNandUnaryLeafSite
        input.val input.property.1 index ≠
          some edge.val) :
    (markerMapNumericTables
      ((caiFuSignedNandUnaryLeafSchedule
        input.val input.property.1).build
          input.val.unaries.length
          (binaryLRComputedIncidenceMap
            input.val input.property.1))).1[2 * edge.val]? =
      (markerMapNumericTables
        (binaryLRComputedIncidenceMap
          input.val input.property.1)).1[2 * edge.val]? := by
  let g := input.val
  let base := binaryLRComputedIncidenceMap g input.property.1
  let controls : List (Bool × ℕ) :=
    List.ofFn fun index : Fin g.unaries.length =>
      match caiFuSignedNandUnaryLeafSite g input.property.1 index with
      | none => (false, 0)
      | some site => (true, 2 * site)
  have havoid : MarkerControlsAvoid controls (2 * edge.val) := by
    intro control hmem
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hmem
    cases hsite : caiFuSignedNandUnaryLeafSite
      g input.property.1 index with
    | none =>
        exact Or.inl rfl
    | some site =>
        right
        have hne : site ≠ edge.val := by
          intro heq
          exact hunselected index (by simpa only [heq] using hsite)
        change 2 * site ≠ 2 * edge.val
        omega
  have hbaseBound : 2 * edge.val <
      (markerMapNumericTables base).1.length := by
    have hlen : (markerMapNumericTables base).1.length =
        base.dartCount := by simp [markerMapNumericTables]
    rw [hlen, binaryLRComputedIncidenceMap_dartCount]
    change 2 * edge.val < 4 * input.val.edges.length
    omega
  have hpreserved := markerLeafNumericFold_oldOther
    (markerMapNumericTables base) controls
      (2 * edge.val) hbaseBound havoid
  have hfold := caiFuSignedNandUnaryLeafSchedule_numericFold
    g input.property.1 base
      (binaryLRComputedIncidenceMap_dartCount g input.property.1)
      (binaryLRComputedIncidenceMap_isPlanar g input.property)
  have hfoldRead := congrArg
    (fun tables : List ℕ × List ℕ => tables.1[2 * edge.val]?) hfold
  exact hfoldRead.symm.trans hpreserved

end SymPlGH.Bridge
