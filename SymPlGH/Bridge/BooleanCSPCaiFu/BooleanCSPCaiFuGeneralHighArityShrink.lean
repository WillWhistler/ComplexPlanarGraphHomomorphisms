module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuIncompatibleGeometryHighArity

/-!
# General incompatible-type shrink above arity three

The compatible-geometry and incompatible-geometry source branches
combine to one semantic arity-lowering theorem. The three-port case
is a separate boundary because an incompatible-geometry witness may
occupy every physical port there.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- Above arity three, two nonzero primitive signatures of
incompatible Cai–Fu type admit a common unary contraction from any
three distinct normalized weights. Both contractions remain nonzero
and incompatible. -/
theorem CaiFuCompatibleType.failure_highArity_threeWeightShrink
    {K Port : Type} [Field K] [Fintype Port]
    {firstTable secondTable : (Port → Fin 2) → K}
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hfirstNonzero : ∃ bits, firstTable bits ≠ 0)
    (hsecondNonzero : ∃ bits, secondTable bits ≠ 0)
    (hfailure : ¬ CaiFuCompatibleType
      firstTable secondTable)
    (hcard : 3 < Fintype.card Port)
    (first second third : K)
    (hfirstSecond : first ≠ second)
    (hfirstThird : first ≠ third)
    (hsecondThird : second ≠ third) :
    ∃ removed : Port, ∃ weight : K,
      (weight = first ∨ weight = second ∨
        weight = third) ∧
      (∃ bits, caiFuDeletePortUnary firstTable removed
        weight bits ≠ 0) ∧
      (∃ bits, caiFuDeletePortUnary secondTable removed
        weight bits ≠ 0) ∧
      ¬ CaiFuCompatibleType
        (caiFuDeletePortUnary firstTable removed weight)
        (caiFuDeletePortUnary secondTable removed weight) := by
  by_cases hgeometry : CaiFuPrimitivePartitionsCompatible
      firstP.partition secondP.partition
  · exact CaiFuCompatibleType.failure_threeWeightShrink
      firstP secondP hfirstNonzero hsecondNonzero
      hgeometry hfailure (by omega)
      first second third hfirstSecond hfirstThird
      hsecondThird
  · exact caiFuIncompatibleGeometry_highArity_threeWeight
      firstP secondP hfirstNonzero hsecondNonzero
      hgeometry hcard first second third
      hfirstSecond hfirstThird hsecondThird

end SymPlGH.Bridge
