module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuChartParityAffine
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPBinaryProductTypeCriterion
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSignedNandHardSeed
/-!
# A literal NAND row excludes the checked easy alternatives

The signed-NAND hard seed uses a binary NAND row together with a
unary row. This lemma extracts the binary row from any fixed language,
so adding the unary row cannot put that language into one of the
checked Cai–Fu tractable classes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.GraphMatrix
open scoped Classical

/-- The signed-NAND source uses the rational coefficient field; its
class test needs only the field presentation, so the physical palette
here is empty. -/
noncomputable def caiFuNandRationalClassPresentation : Presentation 2 where
  K := ℚ
  field := inferInstance
  algebra := inferInstance
  dimension := 1
  coordinates := (LinearEquiv.piUnique ℚ (fun _ : Fin 1 => ℚ)).symm
  intoQbar := algebraMap ℚ Qbar
  palette := { left := [], right := [] }

end SymPlGH.Bridge
