module

public import SymPlGH.Source.Numeric.NumericChordCutProgram
public import SymPlGH.Source.Numeric.NumericChordSeparatorProgram
public import SymPlGH.Source.Fixed.FixedPairingChordAddressMates
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Read the four switch positions in both printed numberings

First undo their cyclic cut. Then look up the four original port
positions in the stored physical flag row.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open SymPlGH.Complexity.Structured

abbrev NumericChordSwitchOriginalEndpoints.N := natBitEncoding
open NumericChordSwitchOriginalEndpoints
abbrev NumericChordSwitchOriginalEndpoints.NN := prodBitEncoding N N
abbrev NumericChordSwitchOriginalEndpoints.LN := listBitEncoding N
abbrev NumericChordSwitchOriginalEndpoints.Ends := numericChordEndpointsBits

noncomputable def mapSwitchEndpoints {A : Type} (bits : BitEncoding A)
    (client : Program (A × ℕ) ℕ (prodBitEncoding bits N) N) :
    Program (A × NumericChordEndpoints) NumericChordEndpoints (prodBitEncoding bits Ends) Ends := by
  let data := projectFirst bits Ends
  let endpoints := projectSecond bits Ends
  let first := (projectFirst NN NN).comp endpoints
  let second := (projectSecond NN NN).comp endpoints
  let a := client.comp (data.fanout ((projectFirst N N).comp first))
  let b := client.comp (data.fanout ((projectSecond N N).comp first))
  let c := client.comp (data.fanout ((projectFirst N N).comp second))
  let d := client.comp (data.fanout ((projectSecond N N).comp second))
  exact (a.fanout b).fanout (c.fanout d)

@[simp] theorem mapSwitchEndpoints_run {A : Type} (bits : BitEncoding A)
    (client : Program (A × ℕ) ℕ (prodBitEncoding bits N) N) (data : A) (a b c d : ℕ) :
    (mapSwitchEndpoints bits client).run (data,((a,b),(c,d))) =
      ((client.run (data,a),client.run (data,b)),(client.run (data,c),client.run (data,d))) := by
  simp [mapSwitchEndpoints]

/-- Return all four cut endpoints to the same original port row. -/
noncomputable def numericOriginalChordEndpointsProgram :
    Program ((ℕ × ℕ) × NumericChordEndpoints) NumericChordEndpoints (prodBitEncoding NN Ends) Ends :=
  mapSwitchEndpoints NN (numericPortFromCutProgram.comp (associateRightProduct N N N))

/-- Look up the four selected physical flags at the original positions. -/
noncomputable def numericPhysicalChordEndpointsProgram :
    Program (List ℕ × NumericChordEndpoints) NumericChordEndpoints (prodBitEncoding LN Ends) Ends :=
  mapSwitchEndpoints LN ((selectFramedListGetD N 0).comp (swapProduct LN N))

end SymPlGH.Source
