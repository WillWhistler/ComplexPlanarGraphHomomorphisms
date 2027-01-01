module

public import SymPlGH.Bridge.Rational.RationalNetworkBasicLPCompactCupWitnessProgram
public import SymPlGH.Complexity.Structured.RationalCoboundaryAugmentedSourceProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Compact CBLP witness check from a physical triangle presentation

The input supplies framed edge markers, ordered triangle triples,
variable markers and signed triangle annotations. The program prints
the zero-RHS coboundary matrix and coefficient-column schedule from
those frames, projects the two cup edges from each triple, and runs
the exact compact CBLP candidate checker.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

abbrev N_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram := natBitEncoding
abbrev NL_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram := listBitEncoding N_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram
abbrev U_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram := unitBitEncoding
abbrev UL_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram := listBitEncoding U_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram
private abbrev Q := ratBitEncoding
private abbrev QL := listBitEncoding Q
abbrev EndPair_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram := prodBitEncoding N_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram N_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram
abbrev TripleEncoding_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram := prodBitEncoding EndPair_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram N_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram
abbrev Triples_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram := listBitEncoding TripleEncoding_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram
private abbrev WireEncoding := prodBitEncoding EndPair_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram Triples_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram
private abbrev Wires := listBitEncoding WireEncoding
private abbrev OccurrencePart := prodBitEncoding UL_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram NL_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram
private abbrev MarginalPart := prodBitEncoding UL_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram Wires
private abbrev Compact := prodBitEncoding OccurrencePart MarginalPart
private abbrev Topology := prodBitEncoding UL_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram Triples_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram
private abbrev TopologyWithVariables := prodBitEncoding Topology UL_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram
private abbrev Data := prodBitEncoding Compact TopologyWithVariables
private abbrev Annotation := prodBitEncoding N_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram Q
private abbrev Annotations := listBitEncoding Annotation
private abbrev Annotated := prodBitEncoding Data Annotations
private abbrev Input := prodBitEncoding Annotated QL

/-- Retain the ordered `01` and `12` edge indices needed by the cup
printer from each full triangle triple. -/
noncomputable def rationalCupPairsFromTrianglesProgram :
    Program (List ((ℕ × ℕ) × ℕ)) (List (ℕ × ℕ))
      Triples_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram (listBitEncoding EndPair_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram) :=
  mapFramedList (projectFirst EndPair_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram N_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram)

/-- The cup pairs program reads the first component of each triangle. -/
@[simp] theorem rationalCupPairsFromTrianglesProgram_run
    (triangles : List ((ℕ × ℕ) × ℕ)) :
    rationalCupPairsFromTrianglesProgram.run triangles =
      triangles.map Prod.fst := rfl

/-- Source-paid binary coefficient-column indices of a framed
edge-marker list. -/
noncomputable def rationalCoboundaryColumnScheduleProgram :
    Program (List Unit) (List ℕ) UL_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram NL_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram :=
  (mapFramedList (projectFirst N_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram U_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram)).comp
    (enumerateFramedList U_rationalNetworkBasicLPCompactCupWitnessFromTrianglesProgram)

/-- The column schedule lists the indices of the markers. -/
@[simp] theorem rationalCoboundaryColumnScheduleProgram_run
    (markers : List Unit) :
    rationalCoboundaryColumnScheduleProgram.run markers =
      List.range markers.length := by
  simp [rationalCoboundaryColumnScheduleProgram,
    List.mapIdx_eq_ofFn, List.ofFn_eq_map,
    List.map_coe_finRange_eq_range, Function.comp_def]

end SymPlGH.Bridge
