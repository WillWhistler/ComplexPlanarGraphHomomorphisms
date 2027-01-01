module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandPrefixCycle
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandFinalTargetRotation

/-!
# Last unary port in the printed and physical signed-NAND maps

The final unary at a source variable closes its cyclic row by
pointing to the first port. The physical marker leaf schedule does
the same, whether the first unary starts an isolated component or
attaches after an existing binary/unary port.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open SymPlGH.Statement
open PlanarHom.Complexity
open SymPlGH.GHStatement

/-- The final physical unary near dart points to the first public
scope port at its source variable, including isolated variables. -/
theorem caiFuSignedNandBinarySchedule_finalUnary
    (input : CaiFuSignedNandPlanarSource)
    (index : Fin input.val.unaries.length)
    (hlast : ∀ later : Fin input.val.unaries.length,
      index.val < later.val →
        input.val.unaries[later.val].1 ≠
          input.val.unaries[index.val].1)
    (first : ℕ)
    (hfirst :
      ((caiFuSignedNandPlanarCandidateRows input.val)[
        (caiFuSignedNandUnaryVertex
          input.val input.property.1 index).val]'(by
        rw [caiFuSignedNandPlanarCandidateRows_length]
        exact (caiFuSignedNandUnaryVertex
          input.val input.property.1 index).isLt)).head? =
        some first) :
    (markerMapNumericTables
      ((caiFuSignedNandUnaryLeafSchedule
        input.val input.property.1).build
          input.val.unaries.length
          (binaryLRComputedIncidenceMap
            input.val input.property.1))).1[
              2 * (2 * input.val.edges.length + index.val)]? =
      some (2 * first) := by
  let g := input.val
  let hg := input.property.1
  let vertex := caiFuSignedNandUnaryVertex g hg index
  have hrow := caiFuSignedNandCandidateRow_finalUnary
    g hg index hlast
  cases hsite : caiFuSignedNandUnaryLeafSite g hg index with
  | none =>
      have hprior : caiFuSignedNandUnaryPriorPorts g hg index = [] :=
        (caiFuSignedNandUnaryLeafSite_eq_none_iff
          g hg index).mp hsite
      have hfirstID : first =
          2 * g.edges.length + index.val := by
        rw [hrow, hprior] at hfirst
        simpa using hfirst.symm
      rw [hfirstID]
      exact caiFuSignedNandBinarySchedule_finalIsolatedNear
        input index hsite hlast
  | some site =>
      have hpriorLast :
          (caiFuSignedNandUnaryPriorPorts g hg index).getLast? =
            some site := hsite
      have hpriorNonempty :
          caiFuSignedNandUnaryPriorPorts g hg index ≠ [] := by
        intro heq
        simp [heq] at hpriorLast
      have hfirstPrior :
          (caiFuSignedNandUnaryPriorPorts g hg index).head? =
            some first := by
        rw [hrow] at hfirst
        rw [List.head?_append_of_ne_nil _ hpriorNonempty]
          at hfirst
        exact hfirst
      have hprefix :=
        caiFuSignedNandCandidateRow_prefix_lastToFirst
          input index.val (Nat.le_of_lt index.isLt)
          vertex site first hpriorLast hfirstPrior
      have hnear := caiFuSignedNandBinarySchedule_finalAttachedNear
        input index site hsite hlast
      exact hnear.trans hprefix

/-- The public printed map and the actual plane unary-leaf schedule
agree at the final near dart of each variable's unary suffix. -/
theorem caiFuSignedNandCandidateMap_finalUnary_eq_schedule
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (index : Fin input.val.unaries.length)
    (hlast : ∀ later : Fin input.val.unaries.length,
      index.val < later.val →
        input.val.unaries[later.val].1 ≠
          input.val.unaries[index.val].1)
    (first : ℕ)
    (hfirst :
      ((caiFuSignedNandPlanarCandidateRows input.val)[
        (caiFuSignedNandUnaryVertex
          input.val input.property.1 index).val]'(by
        rw [caiFuSignedNandPlanarCandidateRows_length]
        exact (caiFuSignedNandUnaryVertex
          input.val input.property.1 index).isLt)).head? =
        some first) :
    (markerMapNumericTables
      (caiFuSignedNandCandidateMap input)).1[
        2 * (2 * input.val.edges.length + index.val)]? =
    (markerMapNumericTables
      ((caiFuSignedNandUnaryLeafSchedule
        input.val input.property.1).build
          input.val.unaries.length
          (binaryLRComputedIncidenceMap
            input.val input.property.1))).1[
              2 * (2 * input.val.edges.length + index.val)]? :=
  (caiFuSignedNandCandidateMap_finalUnary
    palette input index hlast first hfirst).trans
      (caiFuSignedNandBinarySchedule_finalUnary
        input index hlast first hfirst).symm

end SymPlGH.Bridge
