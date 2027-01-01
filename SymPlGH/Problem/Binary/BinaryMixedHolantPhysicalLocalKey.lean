module

public import SymPlGH.Problem.Binary.BinaryLowDegreePhysicalLocalIndex
public import SymPlGH.Problem.Binary.BinaryMixedHolantCanonicalPublicProgram
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Paid fixed-roster lookup key at a public physical port

An interaction packet needs the input's vertex label and the port's
canonical ordered local position. Both are extracted from the literal
public plane graph and its vertex-label row. This key will address a
fixed finite table of unary and binary case-one factors.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev N_binaryMixedHolantPhysicalLocalKey := SymPlGH.natBitEncoding
abbrev BinaryMixedHolantPhysicalLocalKey.NN := SymPlGH.prodBitEncoding N_binaryMixedHolantPhysicalLocalKey N_binaryMixedHolantPhysicalLocalKey
open BinaryMixedHolantPhysicalLocalKey
abbrev BinaryMixedHolantPhysicalLocalKey.Edges := SymPlGH.listBitEncoding NN
abbrev BinaryMixedHolantPhysicalLocalKey.Labels := SymPlGH.listBitEncoding N_binaryMixedHolantPhysicalLocalKey
noncomputable abbrev BinaryMixedHolantPhysicalLocalKey.RawPort :=
  SymPlGH.prodBitEncoding binaryMixedHolantRawBits N_binaryMixedHolantPhysicalLocalKey

/-- The total numeric key used to select a fixed roster factor. -/
def binaryMixedPhysicalLocalKey
    (raw : BinaryMixedHolantRaw) (port : ℕ) : ℕ × ℕ :=
  let edges := raw.1.val.edges
  let vertex := binaryLowDegreeNumericEndpoint edges port
  ((raw.2[vertex]?).getD 0,
    binaryLowDegreeNumericLocalPortIndex edges port)

/-- Standard-TM2 extraction of the literal roster label and the
source-before-target local port position. -/
noncomputable def binaryMixedPhysicalLocalKeyProgram :
    Program (BinaryMixedHolantRaw × ℕ) (ℕ × ℕ)
      RawPort NN := by
  let raw : Program _ _ RawPort binaryMixedHolantRawBits :=
    projectFirst binaryMixedHolantRawBits N_binaryMixedHolantPhysicalLocalKey
  let port : Program _ _ RawPort N_binaryMixedHolantPhysicalLocalKey :=
    projectSecond binaryMixedHolantRawBits N_binaryMixedHolantPhysicalLocalKey
  let graph : Program _ _ RawPort ghBits :=
    (projectFirst ghBits Labels).comp raw
  let labels : Program _ _ RawPort Labels :=
    (projectSecond ghBits Labels).comp raw
  let edges : Program _ _ RawPort Edges :=
    SymPlGH.Medial.numericIsingGraphEdgesProgram.comp
      (binaryMixedPublicGraphNumericProgram.comp graph)
  let vertex := binaryLowDegreeNumericEndpointProgram.comp
    (edges.fanout port)
  let label := (selectFramedListGetD N_binaryMixedHolantPhysicalLocalKey 0).comp
    (vertex.fanout labels)
  let rank := binaryLowDegreeNumericLocalPortIndexProgram.comp
    (edges.fanout port)
  exact label.fanout rank

/-- Running `binaryMixedPhysicalLocalKeyProgram` on `(raw, port)` returns
    `binaryMixedPhysicalLocalKey raw port`. -/
@[simp] theorem binaryMixedPhysicalLocalKeyProgram_run
    (raw : BinaryMixedHolantRaw) (port : ℕ) :
    binaryMixedPhysicalLocalKeyProgram.run (raw, port) =
      binaryMixedPhysicalLocalKey raw port := by
  have hgraph :
      ((projectFirst ghBits Labels).comp
        (projectFirst binaryMixedHolantRawBits N_binaryMixedHolantPhysicalLocalKey)).run
          (raw, port) = raw.1 := by
    rfl
  have hlabels :
      ((projectSecond ghBits Labels).comp
        (projectFirst binaryMixedHolantRawBits N_binaryMixedHolantPhysicalLocalKey)).run
          (raw, port) = raw.2 := by
    rfl
  simp [binaryMixedPhysicalLocalKeyProgram,
    binaryMixedPhysicalLocalKey, hgraph, hlabels]

end SymPlGH.GHStatement
