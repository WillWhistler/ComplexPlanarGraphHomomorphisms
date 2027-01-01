module

public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural

/-!
# Costed numeric row for one signed charge gate

The retained template table supplies a fixed-language gate label and
its support-variable scope for each charge vertex. The generated
index supplies a fresh pair of consecutive chain variables. An
inverse letter exchanges the final two probe ports.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericSignedChargeGateRowProgram.N := natBitEncoding
open NumericSignedChargeGateRowProgram
abbrev NumericSignedChargeGateRowProgram.B := boolBitEncoding
abbrev NumericSignedChargeGateRowProgram.LN := listBitEncoding N
abbrev NumericSignedChargeGateRowProgram.Template := ℕ × List ℕ
abbrev NumericSignedChargeGateRowProgram.T := prodBitEncoding N LN
abbrev LT_numericSignedChargeGateRowProgram := listBitEncoding T
abbrev NumericSignedChargeGateRowProgram.Letter := ℕ × Bool
abbrev NumericSignedChargeGateRowProgram.L := prodBitEncoding N B
abbrev NumericSignedChargeGateRowProgram.Retained := List Template × ℕ
abbrev NumericSignedChargeGateRowProgram.R := prodBitEncoding LT_numericSignedChargeGateRowProgram N
abbrev NumericSignedChargeGateRowProgram.Input := Retained × (ℕ × Letter)
abbrev NumericSignedChargeGateRowProgram.I := prodBitEncoding R (prodBitEncoding N L)

/-- Print the numeric label and ordered scope for one signed gate
occurrence. The source word supplies each letter and its physical
zero-based position. -/
noncomputable def numericSignedChargeGateRowProgram :
    Program Input Template I T := by
  let retained : Program _ _ I R :=
    projectFirst R (prodBitEncoding N L)
  let indexed : Program _ _ I (prodBitEncoding N L) :=
    projectSecond R (prodBitEncoding N L)
  let templates : Program _ _ I LT_numericSignedChargeGateRowProgram :=
    (projectFirst LT_numericSignedChargeGateRowProgram N).comp retained
  let fresh : Program _ _ I N :=
    (projectSecond LT_numericSignedChargeGateRowProgram N).comp retained
  let index : Program _ _ I N :=
    (projectFirst N L).comp indexed
  let letter : Program _ _ I L :=
    (projectSecond N L).comp indexed
  let vertex : Program _ _ I N :=
    (projectFirst N B).comp letter
  let inverse : Program _ _ I B :=
    (projectSecond N B).comp letter
  let template : Program _ _ I T :=
    (selectFramedListGetD T (0, [])).comp
      (vertex.fanout templates)
  let label : Program _ _ I N :=
    (projectFirst N LN).comp template
  let supportScope : Program _ _ I LN :=
    (projectSecond N LN).comp template
  let current : Program _ _ I N :=
    add.comp (fresh.fanout index)
  let next : Program _ _ I N :=
    successor.comp current
  let forward : Program _ _ I LN :=
    (appendSingletonFramedList N).comp
      (((singletonFramedList N).comp current).fanout next)
  let backward : Program _ _ I LN :=
    (appendSingletonFramedList N).comp
      (((singletonFramedList N).comp next).fanout current)
  let probes : Program _ _ I LN :=
    (selectByBool LN).comp
      (inverse.fanout (backward.fanout forward))
  let scope : Program _ _ I LN :=
    (appendFramedList N).comp
      (supportScope.fanout probes)
  exact label.fanout scope

/-- A gate row reads the template of its letter and appends the fresh vertex according to the sign. -/
@[simp] theorem numericSignedChargeGateRowProgram_run
    (templates : List Template) (fresh index : ℕ)
    (letter : Letter) :
    numericSignedChargeGateRowProgram.run
      ((templates, fresh), (index, letter)) =
      let template := templates.getD letter.1 (0, [])
      (template.1, template.2 ++
        if letter.2 then
          [fresh + index + 1, fresh + index]
        else
          [fresh + index, fresh + index + 1]) := by
  simp [numericSignedChargeGateRowProgram]

end SymPlGH.Source
