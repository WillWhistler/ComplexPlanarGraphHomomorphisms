module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryWireSignCharacter
public import SymPlGH.Algorithm.Pfaffian.GaussianPartialCupPhysicalMasks
public import SymPlGH.Algorithm.Pfaffian.GaussianPartialCanonicalWireRecords

/-!
# Exact mask expansion of the costed ordinary signed packet

The concrete ordinary compiler uses two modes per public edge,
followed by auxiliary modes and a possible zero-coupled dummy. Signed
wire records connect only the physical pair for each edge. The
partial-canonical-cup Pfaffian theorem therefore expands the
compiled matrix over physical wire masks, with all auxiliary modes
retained in each local principal minor. This is the exact matrix-side
expansion; identifying each local minor with the product of supplied
bordered chart coefficients remains a separate obligation.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian


open SymPlGH.Statement
open SymPlGH.Core
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Problem.Matching
open SymPlGH.Complexity.Structured

variable {P : Presentation 2}

/-- Number of canonical pairs in the padded auxiliary suffix. -/
noncomputable def ordinaryAuxiliaryPairCount
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode) : ℕ :=
  let a := (rawCodeOrdinaryAuxiliaryTokensProgram tables).run code |>.length
  (a + a % 2) / 2

/-- The compiler's mode list has an explicit physical-plus-auxiliary
pair count. -/
theorem rawCodeOrdinaryEvenModeRange_explicit
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hwell : code.WellFormed P.palette) :
    (rawCodeOrdinaryEvenModeRangeProgram tables).run code =
      List.range
        (2 * (code.edgeCount +
          ordinaryAuxiliaryPairCount tables code)) := by
  rw [rawCodeOrdinaryEvenModeRangeProgram_run,
    rawCodeOrdinaryEdgeTokensProgram_length code hwell]
  unfold ordinaryAuxiliaryPairCount
  dsimp only
  congr 1
  omega

end SymPlGH.Bridge.Gaussian
