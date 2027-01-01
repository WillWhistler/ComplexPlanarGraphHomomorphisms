module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkReducedDomainsRawFinite
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Exact physical validation of per-occurrence reduced domains

The flat raw validator checks shape incidence, every printed tuple row,
and positive-label self-loop agreement. A separate source-paid test
compares the outer domain-frame length with the encoded vertex count.
Together these tests recognize the local reduced-domain validity
predicate exactly.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkReducedDomainsExactCheck := natBitEncoding
abbrev FiniteNetworkReducedDomainsExactCheck.LN := listBitEncoding N_finiteNetworkReducedDomainsExactCheck
open FiniteNetworkReducedDomainsExactCheck
abbrev FiniteNetworkReducedDomainsExactCheck.LLN := listBitEncoding LN
abbrev FiniteNetworkReducedDomainsExactCheck.LLLN := listBitEncoding LLN
abbrev U_finiteNetworkReducedDomainsExactCheck := listBitEncoding unitBitEncoding
abbrev FiniteNetworkReducedDomainsExactCheck.Tail := prodBitEncoding U_finiteNetworkReducedDomainsExactCheck LLLN
abbrev Source_finiteNetworkReducedDomainsExactCheck := finiteNetworkReducedDomainsInputEncoding

/-- Compare the physically framed number of domain blocks with the
shape header's vertex count. -/
noncomputable def finiteNetworkReducedDomainsCountProgram :
    Program FiniteNetworkReducedDomainsInput Bool Source_finiteNetworkReducedDomainsExactCheck
      boolBitEncoding := by
  let shape : Program _ ShapeCode Source_finiteNetworkReducedDomainsExactCheck ShapeCode.rawBackedBitEncoding :=
    projectFirst ShapeCode.rawBackedBitEncoding Tail
  let tail : Program _ (List Unit × List (List (List ℕ))) Source_finiteNetworkReducedDomainsExactCheck Tail :=
    projectSecond ShapeCode.rawBackedBitEncoding Tail
  let domains : Program _ (List (List (List ℕ))) Source_finiteNetworkReducedDomainsExactCheck LLLN :=
    (projectSecond U_finiteNetworkReducedDomainsExactCheck LLLN).comp tail
  let domainCount : Program _ ℕ Source_finiteNetworkReducedDomainsExactCheck N_finiteNetworkReducedDomainsExactCheck :=
    (lengthFramedList LLN).comp domains
  let vertexCount : Program _ ℕ Source_finiteNetworkReducedDomainsExactCheck N_finiteNetworkReducedDomainsExactCheck :=
    finiteNetworkShapeVertexCountProgram.comp shape
  exact equal.comp (domainCount.fanout vertexCount)

/-- The count check tests that there is one domain per vertex. -/
@[simp] theorem finiteNetworkReducedDomainsCountProgram_run
    (source : FiniteNetworkReducedDomainsInput) :
    finiteNetworkReducedDomainsCountProgram.run source =
      decide (source.2.2.length = source.1.vertexCount) := by
  simp [finiteNetworkReducedDomainsCountProgram]

/-- The costed exact validator adds the one outer-frame check to the
previous source-paid flat-row validity test. -/
noncomputable def finiteNetworkReducedDomainsExactCheckProgram :
    Program FiniteNetworkReducedDomainsInput Bool Source_finiteNetworkReducedDomainsExactCheck
      boolBitEncoding :=
  andBoolProgram.comp
    (finiteNetworkReducedDomainsCountProgram.fanout
      finiteNetworkReducedDomainsCheckProgram)

/-- The exact check tests the domain count and the domain rows. -/
@[simp] theorem finiteNetworkReducedDomainsExactCheckProgram_run
    (source : FiniteNetworkReducedDomainsInput) :
    finiteNetworkReducedDomainsExactCheckProgram.run source =
      (decide (source.2.2.length = source.1.vertexCount) &&
        finiteNetworkReducedDomainsCheckProgram.run source) := by
  simp [finiteNetworkReducedDomainsExactCheckProgram]

end SymPlGH.Bridge
