module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedPhysicalStep

/-!
# Exact word trace for an ordered adjacent physical path

Each emitted binary control is certified against its *current*
planar source. The trace records the successive exact writer
equations without claiming that the control-selection function is
itself a costed TM2 program.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- A chronological sequence of fixed-label pair-chord writer
equations between certified unrestricted EQc sources. -/
inductive CaiFuOrderedPairChordWordTrace
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (binaryLabel : Fin right.length) :
    CaiFuEQcRawSource right → List PairChordRowControls →
      CaiFuEQcRawSource right → Prop where
  | nil (input : CaiFuEQcRawSource right) :
      CaiFuOrderedPairChordWordTrace right binaryLabel input [] input
  | append {start middle final : CaiFuEQcRawSource right}
      {controls : List PairChordRowControls}
      (trace : CaiFuOrderedPairChordWordTrace right binaryLabel
        start controls middle)
      (control : PairChordRowControls)
      (hword :
        (caiFuDoubleOnePairChordWordProgram binaryLabel.val).run
          (middle.val, control) = encodeRawCode final.val) :
      CaiFuOrderedPairChordWordTrace right binaryLabel
        start (controls ++ [control]) final

end SymPlGH.Bridge
