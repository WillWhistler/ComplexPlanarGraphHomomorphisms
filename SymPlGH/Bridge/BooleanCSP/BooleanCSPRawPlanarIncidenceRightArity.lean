module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordRawRoundtrip
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceRowCounts

/-!
# Right incidence arities and source CSP scopes

The physically printed right port counts equal the ordered scope
lengths of the original numeric CSP constraints. Consequently the
positive-edge right rows are exactly the nonnullary constraint
occurrences, with original positions unchanged.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- The full ordered right shore has the source constraints' scope
lengths in the same occurrence order. -/
theorem FixedLanguageRawPlanarIncidenceSource.rightPortCounts_eq_scopeLengths
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    input.val.2.right.map (fun row => row.ports.length) =
      input.val.1.constraints.map (fun item => item.scope.length) := by
  let lengths := input.val.1.constraints.map
    (fun item => item.scope.length)
  have hsize : lengths.sum ≤
      (List.range input.val.1.scopeEntryCount).length := by
    simp [lengths, RawInstance.scopeEntryCount]
  have hsplit := List.map_splitLengths_length
    (List.range input.val.1.scopeEntryCount) lengths hsize
  have hrows := congrArg (List.map List.length)
    (input.rightRows_scopeIDs P language)
  simpa [lengths, List.map_map, Function.comp_def]
    using hrows.trans hsplit

/-- The right row at one source constraint position has precisely that
constraint's ordered arity. -/
theorem FixedLanguageRawPlanarIncidenceSource.rightRow_arity
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (c : Fin input.val.1.constraints.length) :
    (input.val.2.right[c.val]'(by
      rw [(input.rowCounts P language).2]
      exact c.isLt)).ports.length =
      (input.val.1.constraintAt c).scope.length := by
  have hcount := (input.rowCounts P language).2
  have hc : c.val < input.val.2.right.length := by
    rw [hcount]
    exact c.isLt
  have hget := congrArg (fun values : List ℕ => values[c.val]?)
    (input.rightPortCounts_eq_scopeLengths P language)
  simp only [List.getElem?_map,
    List.getElem?_eq_getElem hc,
    List.getElem?_eq_getElem c.isLt] at hget
  simpa [RawInstance.constraintAt, SymPlGH.Encoding.Table.entry]
    using hget

end SymPlGH.Bridge
