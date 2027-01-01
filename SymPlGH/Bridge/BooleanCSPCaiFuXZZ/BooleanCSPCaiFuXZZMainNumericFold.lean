module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZMainNumericBound
public import SymPlGH.Complexity.Structured.UnaryFixedPowerOfTwo

/-! Source-paid all-length XZZ Fig. 3 main-chain graph printer. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.Complexity
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev U_booleanCSPCaiFuXZZMainNumericFold := SymPlGH.unaryNatBitEncoding
abbrev BooleanCSPCaiFuXZZMainNumericFold.Markers := SymPlGH.listBitEncoding SymPlGH.unitBitEncoding
open BooleanCSPCaiFuXZZMainNumericFold
abbrev BooleanCSPCaiFuXZZMainNumericFold.Graph := xzzCapNumericGraphEncoding

noncomputable def xzzMainStepWithMarkerProgram :
    Program (GraphCode × Unit) GraphCode
      (SymPlGH.prodBitEncoding Graph SymPlGH.unitBitEncoding)
      Graph :=
  xzzMainStepNumericCodeProgram.comp
    (projectFirst Graph SymPlGH.unitBitEncoding)

private theorem xzzMainStepWithMarkerProgram_run
    (graph : GraphCode) (marker : Unit) :
    xzzMainStepWithMarkerProgram.run (graph, marker) =
      xzzMainStepNumericCode graph := rfl

/-- The cap is printed in unary from the actual framed marker count. -/
noncomputable def xzzMainNumericCapProgram :
    Program (List Unit) ℕ Markers U_booleanCSPCaiFuXZZMainNumericFold := by
  let length := framedListLengthUnary SymPlGH.unitBitEncoding
  let plusOne := addUnary.comp
    (length.fanout (constant Markers U_booleanCSPCaiFuXZZMainNumericFold 1))
  let square := mulUnary.comp (plusOne.fanout plusOne)
  exact (fixedPowerOfTwoUnary 11).comp square

@[simp] theorem xzzMainNumericCapProgram_run
    (markers : List Unit) :
    xzzMainNumericCapProgram.run markers =
      2048 * (markers.length + 1) * (markers.length + 1) := by
  simp only [xzzMainNumericCapProgram, Program.comp_run,
    fixedPowerOfTwoUnary_run, mulUnary_run,
    Program.fanout_run, constant_run,
    addUnary_run, framedListLengthUnary_run]
  ring

private theorem xzzMainStep_stateAfter (markers : List Unit) :
    stateAfter xzzMainStepWithMarkerProgram.run
      (xzzFig3MainNumericCode 0) markers =
      xzzFig3MainNumericCode markers.length := by
  induction markers using List.reverseRecOn with
  | nil => rfl
  | append_singleton prior marker ih =>
      cases marker
      rw [stateAfter_append_singleton,
        ih, xzzMainStepWithMarkerProgram_run,
        xzzMainStepNumericCode_eq_semantic]
      simp

/-- One total standard-TM2 program prints the exact `n`-copy main
chain from `n` physical unit frames. Each intermediate word fits a
quadratic unary cap derived from those same frames. -/
noncomputable def xzzFig3MainNumericCodeProgram :
    Program (List Unit) GraphCode Markers Graph := by
  let cap := xzzMainNumericCapProgram
  let base := constant Markers Graph (xzzFig3MainNumericCode 0)
  let foldInput := (cap.fanout base).fanout (Program.identity Markers)
  let folded := cappedThreadFold Graph SymPlGH.unitBitEncoding
    xzzMainStepWithMarkerProgram (xzzFig3MainNumericCode 0)
  exact (projectSecond U_booleanCSPCaiFuXZZMainNumericFold Graph).comp (folded.comp foldInput)

/-- The main numeric code program builds the main part with one step per marker. -/
theorem xzzFig3MainNumericCodeProgram_run
    (markers : List Unit) :
    xzzFig3MainNumericCodeProgram.run markers =
      xzzFig3MainNumericCode markers.length := by
  have hprefix : ∀ consumed remaining,
      markers = consumed ++ remaining →
      Graph.size
        (stateAfter xzzMainStepWithMarkerProgram.run
          (xzzFig3MainNumericCode 0) consumed) ≤
        xzzMainNumericCapProgram.run markers := by
    intro consumed remaining hsplit
    rw [xzzMainStep_stateAfter,
      xzzMainNumericCapProgram_run]
    have hlength : consumed.length ≤ markers.length := by
      rw [hsplit]
      simp
    exact (xzzFig3MainNumericCode_size_le consumed.length).trans
      (by gcongr)
  have hfold := cappedThreadFold_run_of_prefixBound
    Graph SymPlGH.unitBitEncoding
    xzzMainStepWithMarkerProgram (xzzFig3MainNumericCode 0)
    (xzzFig3MainNumericCode 0)
    (xzzMainNumericCapProgram.run markers) markers hprefix
  change ((cappedThreadFold Graph SymPlGH.unitBitEncoding
      xzzMainStepWithMarkerProgram
      (xzzFig3MainNumericCode 0)).run
      ((xzzMainNumericCapProgram.run markers,
          xzzFig3MainNumericCode 0), markers)).2 = _
  rw [hfold]
  rw [foldWords_eq_stateAfter, xzzMainStep_stateAfter]

/-- The all-length standard-TM2 block printer appends the fixed cap
after the paid Fig. 3 chain fold. -/
noncomputable def xzzFig3SBlockNumericCodeProgram :
    Program (List Unit) GraphCode Markers Graph :=
  xzzCapNumericGraphCodeProgram.comp xzzFig3MainNumericCodeProgram

/-- The `S` block program writes the numeric code of the `S` block. -/
theorem xzzFig3SBlockNumericCodeProgram_run
    (markers : List Unit) :
    xzzFig3SBlockNumericCodeProgram.run markers =
      xzzCapNumericGraphCode
        (xzzFig3MainNumericCode markers.length) := by
  rw [xzzFig3SBlockNumericCodeProgram, Program.comp_run,
    xzzFig3MainNumericCodeProgram_run,
    xzzCapNumericGraphCodeProgram_run]

end SymPlGH.Bridge
