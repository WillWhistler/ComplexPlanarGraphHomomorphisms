module

public import SymPlGH.Bridge.Challenge.ChallengeOfficialPrintedFaceGaugePublicProgram
public import SymPlGH.Bridge.Challenge.ChallengeOfficialRootedMapFields
public import SymPlGH.Statement.NullaryFactor
public import SymPlGH.Bridge.Challenge.ChallengeNullaryFactorProgram
public import SymPlGH.Statement.DisjointUnion

/-!
# Multiplicative assembly of connected face-gauge values

A supplied decomposition into connected positive-edge plane inputs
and one zero-edge nullary code has an exact product formula. The
connected parts use the public face-gauge writer; the nullary code
uses the source-paid nullary-factor scanner.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source

/-- A plane input whose map is connected. -/
structure ConnectedPositivePlanePiece
    {d : ℕ} (P : Presentation d) where
  input : PlaneInput P
  connected :
    (toMapCode input.val
      (canonicalRotation input.val input.property.1.2.2.1
        input.property.1.2.2.2)).Connected
  positive : 0 < input.val.edgeCount

end SymPlGH.Bridge
