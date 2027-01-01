module

public import SymPlGH.Source.Numeric.NumericPhysicalSignedWordReindexProgram
public import SymPlGH.Source.Numeric.NumericPhysicalTemplateChargeWordProgram
public import SymPlGH.Bridge.Map.MapPhysicalFaceGaugeVariables
public import SymPlGH.Source.Map.MapCanonicalOrbitAttachment
public import SymPlGH.Source.Numeric.NumericFaceGaugeVariableIdsProgram
public import SymPlGH.Bridge.Map.MapPrimalChargeWordCappedSweep
public import SymPlGH.Source.Numeric.NumericChargeWordPhysicalCapProgram
public import SymPlGH.Bridge.Map.MapPrimalLocalPrefixPacket
public import SymPlGH.Bridge.Map.MapPrimalChildSelectedDart
public import SymPlGH.Source.Numeric.NumericPrefixChargeWordProgram
public import SymPlGH.Bridge.Map.MapPrimalFrontRowSource
public import SymPlGH.Source.Numeric.NumericPhysicalPrefixChargeWordProgram
public import SymPlGH.Source.Numeric.NumericPhysicalRootChargeWordProgram
public import SymPlGH.Bridge.Map.MapPhysicalFaceGaugeHostScope

/-!
# Typed physical signed-charge requests

Each nonfinal local prefix has a request from the face after its last
slot to its prefix variable. The root charge has a request from the
root-face identity pin to the root vertex's charge variable. Letters
use canonical template-list indices, as required by the packet
compiler. This module constructs and bounds those typed requests.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

variable {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapTreeCotreeCertificate code hwell)

private abbrev Request := (ℕ × ℕ) × List (ℕ × Bool)

/-- The last slot of a positive nonfinal physical prefix. -/
noncomputable def MapTreeCotreeCertificate.physicalLocalPrefixLastSlot
    (site : {site : NumericMapVertex code × ℕ //
      site ∈ certificate.primalLocalPrefixSites}) :
    Fin (certificate.primalLocalFrontRow site.1.1).length :=
  ⟨site.1.2 - 1, by
    have hbounds := (certificate.primalLocalPrefixSites_mem_iff
      site.1.1 site.1.2).mp site.2
    omega⟩

/-- The face after the last slot is the start state of this local
prefix's signed-charge chain. -/
noncomputable def MapTreeCotreeCertificate.physicalLocalPrefixStartFace
    (site : {site : NumericMapVertex code × ℕ //
      site ∈ certificate.primalLocalPrefixSites}) :
    NumericFace code :=
  numericFaceAfter code hwell
    ((certificate.primalLocalFrontRow site.1.1).get
      (certificate.physicalLocalPrefixLastSlot site))

end SymPlGH.Bridge
