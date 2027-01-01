module

public import SymPlGH.Problem.TwoSorted.TwoSortedPublicGraphWriter
public import SymPlGH.Problem.Planar.PlanarHomReverseGraphWriter
public import PlanarHom.SourceListRecode
public import PlanarHom.SourceUnaryRecode
public import PlanarHom.ListMapMachines

/-!
# Numeric ordinary graph codes in the public GH word

The shore-shift circuit produces a numeric ordinary graph record. Checked
source recoders write its unary count and edge list in PlanarHom's binary
graph format. The public GH writer then emits the exact public
bracketed word.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured

noncomputable section

private abbrev U := SymPlGH.unaryNatBitEncoding
abbrev TwoSortedOrdinaryPublicWriter.N := SymPlGH.natBitEncoding
open TwoSortedOrdinaryPublicWriter
abbrev TwoSortedOrdinaryPublicWriter.NN := SymPlGH.prodBitEncoding N N
abbrev TwoSortedOrdinaryPublicWriter.LNN := SymPlGH.listBitEncoding NN
private abbrev TargetBits := SymPlGH.prodBitEncoding U LNN
abbrev TwoSortedOrdinaryPublicWriter.sourcePair := BitEncoding.nat.prod BitEncoding.nat

/-- Recode one locally framed pair of endpoints into PlanarHom's
binary pair word. -/
theorem numericPair_to_source :
    FP (BitEncoding.ofLocal NN) sourcePair
      (id : (ℕ × ℕ) → (ℕ × ℕ)) := by
  let E := BitEncoding.ofLocal NN
  have hfirst : FP E BitEncoding.nat Prod.fst :=
    (FP.ofLocalProgram (projectFirst N N)).transportOutput
      (by intro pair; rfl)
  have hsecond : FP E BitEncoding.nat Prod.snd :=
    (FP.ofLocalProgram (projectSecond N N)).transportOutput
      (by intro pair; rfl)
  exact (hfirst.pair hsecond).congr (by
    intro pair
    cases pair
    rfl)

/-- Recode a locally framed edge row into PlanarHom's escaped list
word, preserving edge occurrence order. -/
theorem numericEdgeList_to_source :
    FP (BitEncoding.ofLocal LNN) sourcePair.list
      (id : List (ℕ × ℕ) → List (ℕ × ℕ)) := by
  let localPair := BitEncoding.ofLocal NN
  have hlocal : FP (BitEncoding.ofLocal LNN) localPair.list
      (id : List (ℕ × ℕ) → List (ℕ × ℕ)) := by
    have h := PlanarHom.SourceListRecode.fp_recode localPair
    exact (FP.transportInput id (by intro edges; rfl) h).congr
      (by intro edges; rfl)
  have hentries := PlanarHom.ListMapMachines.fp_map
    localPair sourcePair id numericPair_to_source
  have h := hlocal.comp hentries
  exact h.congr (by intro edges; simp)

/-- The numeric ordinary GH graph code is converted to the source
PlanarHom graph code by a standard polynomial-time TM2. -/
theorem ordinaryNumeric_to_planarHom_polytime :
    FP (BitEncoding.ofLocal ordinaryGraphNumericEncoding)
      PlanarHom.Complexity.GraphCode.encoding
      PlanarCounting.Statement.GraphCode.toPlanarHomCode := by
  let I := BitEncoding.ofLocal TargetBits
  have hvertices : FP I BitEncoding.unaryNat Prod.fst :=
    (FP.ofLocalProgram (projectFirst U LNN)).comp
      PlanarHom.SourceUnaryRecode.fp_recode
  have hedges : FP I sourcePair.list Prod.snd :=
    (FP.ofLocalProgram (projectSecond U LNN)).comp
      numericEdgeList_to_source
  have htuple := hvertices.pair hedges
  have hgraph : FP I PlanarHom.Complexity.GraphCode.encoding
      (fun payload : ℕ × List (ℕ × ℕ) =>
        (⟨payload.1, payload.2⟩ : PlanarHom.Complexity.GraphCode)) :=
    htuple.transportOutput (by intro payload; rfl)
  have h : FP (BitEncoding.ofLocal ordinaryGraphNumericEncoding)
      PlanarHom.Complexity.GraphCode.encoding
      ((fun payload : ℕ × List (ℕ × ℕ) =>
        (⟨payload.1, payload.2⟩ : PlanarHom.Complexity.GraphCode)) ∘
        (fun graph : PlanarCounting.Statement.GraphCode =>
          (graph.vertices, graph.edges))) := FP.transportInput
    (ea := BitEncoding.ofLocal ordinaryGraphNumericEncoding)
    (fun graph : PlanarCounting.Statement.GraphCode =>
      (graph.vertices, graph.edges))
    (by intro graph; rfl) hgraph
  exact h.congr (by intro graph; cases graph; rfl)

/-- Numeric ordinary graph bits write the literal public GH graph word. -/
theorem ordinaryNumeric_to_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      ordinaryGraphNumericEncoding.encode
      PlanarCounting.Statement.encodeGraphCode
      (id : PlanarCounting.Statement.GraphCode →
        PlanarCounting.Statement.GraphCode)) := by
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ordinaryNumeric_to_planarHom_polytime
    PlanarCounting.Statement.planarHomGraph_to_public_polytime
  change Nonempty (Turing.TM2ComputableInPolyTime
    ordinaryGraphNumericEncoding.encode
    PlanarCounting.Statement.encodeGraphCode
    (PlanarCounting.Statement.GraphCode.ofPlanarHomCode ∘
      PlanarCounting.Statement.GraphCode.toPlanarHomCode)) at h
  have hfun :
      (PlanarCounting.Statement.GraphCode.ofPlanarHomCode ∘
        PlanarCounting.Statement.GraphCode.toPlanarHomCode) =
      (id : PlanarCounting.Statement.GraphCode →
        PlanarCounting.Statement.GraphCode) := by
    funext graph
    exact PlanarCounting.Statement.GraphCode.of_toPlanarHomCode graph
  simpa only [hfun] using h

/-- The public two-sorted word writes the public ordinary GH word of
the shifted graph at polynomial bit cost. -/
theorem GraphCode.public_to_ordinaryPublic_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodeGraphCode
      PlanarCounting.Statement.encodeGraphCode
      GraphCode.toOrdinaryCode) := by
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    GraphCode.public_to_ordinaryNumeric_polytime
    ordinaryNumeric_to_public_polytime
  simpa only [Function.id_comp] using h

/-- The promised two-sorted plane input writes the exact public word
of its promised ordinary plane graph. The drawing proofs add no bits. -/
theorem PlaneInput.public_to_ordinaryPlane_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneInput
      PlanarCounting.Statement.encodePlaneGraphInput
      PlaneInput.toOrdinaryInput) := by
  obtain ⟨machine⟩ := GraphCode.public_to_ordinaryPublic_polytime
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro input
  simpa only [encodePlaneInput,
    PlanarCounting.Statement.encodePlaneGraphInput,
    PlaneInput.toOrdinaryInput] using machine.outputsFun input.val

end
end SymPlGH.TwoSorted
