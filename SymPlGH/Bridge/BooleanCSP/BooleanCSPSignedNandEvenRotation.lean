module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandUnarySuccessorSite

/-!
# Complete even-dart rotation of the signed-NAND incidence map

Every public CSP scope edge has one left even dart. Binary scopes use
the LR base or an actual selected site. Unary scopes use the next
same-variable attachment or close their variable's final cycle.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open SymPlGH.Statement
open PlanarHom.Complexity
open SymPlGH.GHStatement

/-- The printed RawCode and the certified planar marker-leaf schedule
have identical numeric rotations at every left (even) dart. -/
theorem caiFuSignedNandCandidateMap_evenRotation_eq_schedule
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource)
    (edge : Fin (2 * input.val.edges.length +
      input.val.unaries.length)) :
    (markerMapNumericTables
      (caiFuSignedNandCandidateMap input)).1[2 * edge.val]? =
    (markerMapNumericTables
      ((caiFuSignedNandUnaryLeafSchedule
        input.val input.property.1).build
          input.val.unaries.length
          (binaryLRComputedIncidenceMap
            input.val input.property.1))).1[2 * edge.val]? := by
  let g := input.val
  let hg := input.property.1
  by_cases hbinary : edge.val < 2 * g.edges.length
  · let old : Fin (2 * g.edges.length) := ⟨edge.val, hbinary⟩
    by_cases hselected : ∃ index : Fin g.unaries.length,
        caiFuSignedNandUnaryLeafSite g hg index =
          some edge.val
    · obtain ⟨index, hsite⟩ := hselected
      exact caiFuSignedNandCandidateMap_selectedSite_eq_schedule
        palette input index edge.val hsite
    · have hunselected : ∀ index : Fin g.unaries.length,
          caiFuSignedNandUnaryLeafSite g hg index ≠
            some edge.val := by
        intro index hsite
        exact hselected ⟨index, hsite⟩
      exact caiFuSignedNandCandidateMap_oldUnselected_eq_schedule
        palette input old hunselected
  · let index : Fin g.unaries.length :=
      ⟨edge.val - 2 * g.edges.length, by
        have hbound : edge.val <
            2 * g.edges.length + g.unaries.length := by
          simpa only [g] using edge.isLt
        omega⟩
    have hedge : edge.val =
        2 * g.edges.length + index.val := by
      dsimp [index]
      omega
    rw [hedge]
    by_cases hfinal : ∀ later : Fin g.unaries.length,
        index.val < later.val →
          g.unaries[later.val].1 ≠ g.unaries[index.val].1
    · let vertex := caiFuSignedNandUnaryVertex g hg index
      let row := (caiFuSignedNandPlanarCandidateRows g)[
        vertex.val]'(by
          rw [caiFuSignedNandPlanarCandidateRows_length]
          exact vertex.isLt)
      have hrowFinal := caiFuSignedNandCandidateRow_finalUnary
        g hg index hfinal
      have hnonempty : row ≠ [] := by
        change (caiFuSignedNandPlanarCandidateRows g)[
          vertex.val]'(by
            rw [caiFuSignedNandPlanarCandidateRows_length]
            exact vertex.isLt) ≠ []
        rw [hrowFinal]
        simp
      obtain ⟨first, tail, hrow⟩ :=
        List.exists_cons_of_ne_nil hnonempty
      have hfirst : row.head? = some first := by
        rw [hrow]
        rfl
      exact caiFuSignedNandCandidateMap_finalUnary_eq_schedule
        palette input index hfinal first hfirst
    · have hnotfinal : ∃ later : Fin g.unaries.length,
          index.val < later.val ∧
            g.unaries[later.val].1 =
              g.unaries[index.val].1 := by
        push Not at hfinal
        exact hfinal
      obtain ⟨later, hsite⟩ :=
        caiFuSignedNandUnaryPort_nextSite
          g hg index hnotfinal
      exact caiFuSignedNandCandidateMap_selectedSite_eq_schedule
        palette input later
          (2 * g.edges.length + index.val) hsite

end SymPlGH.Bridge
