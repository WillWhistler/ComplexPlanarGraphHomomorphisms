module

public import SymPlGH.Complexity.Structured.FramedListPrefixRange
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Bridge.Challenge.ChallengeClosedPortTableUniform
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Core.AppendDartPhase
public import SymPlGH.Source.BipartiteDegreeTwoCompression
public import SymPlGH.Bridge.Challenge.ChallengeSystem
public import SymPlGH.Complexity.Structured.FramedListOptionalLookup
public import SymPlGH.Core.PortOrder

/-!
# Input-paid sort row for every edge of a strict public code

The left port/sort table contains one physical entry per edge on a
well-formed input. Its frames pay for a prefix of edge indices, which
are looked up one by one in the retained table. Malformed inputs are
total: the prefix is truncated to the table length and absent keys
receive sort number zero. The standard TM2 program prints the entire
edge-major sort row used by the mixed-network encoding.
-/

@[expose] public section

namespace SymPlGH.Bridge.SidePortSort

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Bridge.ClosedPortTableUniform

variable {d : ℕ} {Γ : Grading d}
variable {K : Type} [CommRing K]

/-- Read the physical edge count from the byte-identical flat code. -/
noncomputable def rawEdgeCountProgram :
    Program RawCode ℕ rawCodeBitEncoding natBitEncoding where
  run := RawCode.edgeCount
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (inputMap := flattenCode)
      (function := RawCode.edgeCount)
      flattenCode_encode_eq
      (fun _ => rfl)
      (projectFirst natBitEncoding flatSidesEncoding).outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (inputMap := flattenCode)
      (function := RawCode.edgeCount)
      flattenCode_encode_eq
      (fun _ => rfl)
      (projectFirst natBitEncoding flatSidesEncoding).polytime

end SymPlGH.Bridge.SidePortSort
