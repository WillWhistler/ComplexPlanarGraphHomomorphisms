module

public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedValue

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Numeric shore-tag code

The two shore counts determine one reserved unary domain label for every
vertex of the ordinary shifted graph. This is the exact mixed code used by
the intrinsic-tag component theorem.
-/

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.PrescribedDomains

/-- The two-sorted numeric graph with a binary edge label and one shore
label at each consecutively numbered vertex. -/
def GraphCode.numericMarkedCode (g : GraphCode) : MixedCode :=
  ⟨g.leftVertices + g.rightVertices,
    g.toOrdinaryCode.edges.map (fun ends =>
      (ends.1, (ends.2, 0))),
    (List.range (g.leftVertices + g.rightVertices)).map
      (fun vertex =>
        (vertex, if vertex < g.leftVertices then 0 else 1))⟩

/-- The numeric writer's target is precisely the intrinsic-domain code,
including its record order and all isolated vertices. -/
theorem PlaneInput.numericMarkedCode_eq_markedMixedCode
    (input : PlaneInput) :
    input.val.numericMarkedCode = input.markedMixedCode := by
  unfold GraphCode.numericMarkedCode PlaneInput.markedMixedCode
    withDomains
  dsimp only [PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode,
    List.nil_append]
  congr 1
  apply List.ext_getElem
  · simp [domainOccurrences, PlaneInput.toOrdinaryInput,
      GraphCode.toOrdinaryCode]
  · intro i hi hj
    simp only [List.length_map, List.length_range] at hi
    have hside :
        input.val.vertexSide ⟨i, hi⟩ = false ↔
          i < input.val.leftVertices :=
      colourSide_eq_false_iff_lt _
    by_cases hleft : i < input.val.leftVertices
    · have hfalse := hside.mpr hleft
      simp [domainOccurrences, PlaneInput.declaredTag,
        hleft, hfalse]
    · have htrue : input.val.vertexSide ⟨i, hi⟩ = true := by
        cases h : input.val.vertexSide ⟨i, hi⟩
        · exact False.elim (hleft (hside.mp h))
        · rfl
      simp [domainOccurrences, PlaneInput.declaredTag,
        hleft, htrue]

end SymPlGH.TwoSorted
