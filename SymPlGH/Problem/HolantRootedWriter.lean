module

public import SymPlGH.Problem.HolantRootNetwork
public import SymPlGH.Problem.HolantNetworkWriter
public import PlanarHom.GraphComponentMachines
public import PlanarHom.NatWordComparisonMachines
public import PlanarHom.ListDecompositionMachines
public import PlanarHom.BinaryAdditionMachine
public import PlanarHom.ListFlattenMachines

/-!
# The writer of the gate network with the free root is polynomial time

The network with the free root `0` is printed from the numeric form of a code:
the variable graph joins consecutive ports of every row, its components are
computed by the component machine, the root is joined to the first variable of
every component, and every port is shifted by one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.HolantNetwork

open PlanarHom PlanarHom.Complexity PlanarHom.FixedGadgetNetwork PlanarHom.GraphComponentCode
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH SymPlGH.Statement SymPlGH.Complexity.Structured
open scoped Classical

/-- The edges between consecutive ports of a numeric row. -/
def numericRowEdges (r : NumericRow) : List (ℕ × ℕ × ℕ) :=
  (r.2.zip r.2.tail).map fun p => (p.1, p.2, 0)

/-- The variable graph of the numeric form of a code. -/
def numericVariableGraph (code : NumericCode) : MixedCode :=
  ⟨numericVertices code, (code.2.1 ++ code.2.2).flatMap numericRowEdges, []⟩

/-- The root edges of the numeric form of a code. -/
def numericRootEdges (tie : ℕ) (code : NumericCode) : List (ℕ × ℕ × ℕ) :=
  (parts (numericVariableGraph code)).map fun part => (0, 1 + part.headD 0, tie)

/-- The network with the free root printed from the numeric form of a code. -/
def numericRootNetwork (L tie : ℕ) (code : NumericCode) : Network where
  base := ⟨1 + numericVertices code, numericRootEdges tie code, []⟩
  gates := (numericGates L code).map (NumericRow.shift 1)

abbrev HolantRootedWriter.NC := numericCodeBitEncoding
open HolantRootedWriter

/-- Listing all rows of a numeric code is polynomial-time computable. -/
theorem fp_numericRows :
    FP (BitEncoding.ofLocal NC) gateEncoding.list (fun code : NumericCode => code.2.1 ++ code.2.2) := by
  have rows : FP (BitEncoding.ofLocal NC) (BitEncoding.ofLocal numericRowBitEncoding).list (numericGates 0) :=
    ((FP.ofLocalProgram (numericGatesProgram 0)).comp
      (PlanarHom.SourceListRecode.fp_recode (BitEncoding.ofLocal numericRowBitEncoding))).congr
      (fun code => numericGatesProgram_run 0 code)
  exact (rows.comp (PlanarHom.ListMapMachines.fp_map _ gateEncoding _ fp_row)).congr (fun code => by
    simp [numericGates])

/-- Listing the edges of a numeric row is polynomial-time computable. -/
theorem fp_numericRowEdges : FP gateEncoding edgeItemEncoding.list numericRowEdges := by
  have ports := fp_snd BitEncoding.nat BitEncoding.nat.list
  have zipped := (ports.pair (ports.comp (ListDecompositionMachines.fp_tail BitEncoding.nat 0))).comp
    NatWordComparisonMachines.fp_zip
  have item : FP NatWordComparisonMachines.pairCode edgeItemEncoding
      (fun p : ℕ × ℕ => (p.1, p.2, 0)) :=
    ((fp_fst BitEncoding.nat BitEncoding.nat).pair ((fp_snd BitEncoding.nat BitEncoding.nat).pair
      (fp_const _ BitEncoding.nat 0))).transportOutput (fun _ => rfl)
  exact (zipped.comp (PlanarHom.ListMapMachines.fp_map _ _ _ item)).congr (fun _ => rfl)

/-- The vertex count of a numeric code is polynomial-time computable. -/
theorem fp_numericVertices : FP (BitEncoding.ofLocal NC) BitEncoding.unaryNat numericVertices :=
  ((FP.ofLocalProgram numericVerticesProgram).comp PlanarHom.SourceUnaryRecode.fp_recode).congr
    (fun code => numericVerticesProgram_run code)

/-- The variable graph of a numeric code is polynomial-time computable. -/
theorem fp_numericVariableGraph : FP (BitEncoding.ofLocal NC) MixedCode.encoding numericVariableGraph := by
  have edges : FP (BitEncoding.ofLocal NC) edgeItemEncoding.list
      (fun code : NumericCode => (code.2.1 ++ code.2.2).flatMap numericRowEdges) :=
    ((fp_numericRows.comp (PlanarHom.ListMapMachines.fp_map _ _ _ fp_numericRowEdges)).comp
      (ListFlattenMachines.fp_flatten _)).congr (fun code => by simp [List.flatMap_def])
  exact (fp_numericVertices.pair (edges.pair
    (fp_const _ unaryItemEncoding.list []))).transportOutput (fun _ => rfl)

/-- The map `x ↦ 1 + x` is computable in polynomial time. -/
theorem fp_onePlus : FP BitEncoding.nat BitEncoding.nat (fun x => 1 + x) :=
  ((fp_const _ BitEncoding.nat 1).pair (fp_id BitEncoding.nat)).comp BinaryArithmetic.fp_addition

/-- The root edges of a numeric code are polynomial-time computable. -/
theorem fp_numericRootEdges (tie : ℕ) :
    FP (BitEncoding.ofLocal NC) edgeItemEncoding.list (numericRootEdges tie) := by
  have item : FP BitEncoding.nat.list edgeItemEncoding
      (fun part : List ℕ => (0, 1 + part.headD 0, tie)) :=
    ((fp_const _ BitEncoding.nat 0).pair (((ListDecompositionMachines.fp_headD BitEncoding.nat 0).comp
      fp_onePlus).pair (fp_const _ BitEncoding.nat tie))).transportOutput (fun _ => rfl)
  exact ((fp_numericVariableGraph.comp GraphComponentMachines.fp_parts).comp
    (PlanarHom.ListMapMachines.fp_map _ _ _ item)).congr (fun _ => rfl)

/-- Shifting a numeric row by `1` is computable in polynomial time. -/
theorem fp_shiftRow : FP gateEncoding gateEncoding (NumericRow.shift 1) :=
  ((fp_fst BitEncoding.nat BitEncoding.nat.list).pair ((fp_snd BitEncoding.nat BitEncoding.nat.list).comp
    (PlanarHom.ListMapMachines.fp_map _ _ _ fp_onePlus))).transportOutput (fun _ => rfl)

/-- **The writer of the network with the free root is polynomial time.** -/
theorem fp_numericRootNetwork (L tie : ℕ) :
    FP (BitEncoding.ofLocal NC) networkEncoding (numericRootNetwork L tie) := by
  have vertices : FP (BitEncoding.ofLocal NC) BitEncoding.unaryNat (fun code => 1 + numericVertices code) :=
    (fp_numericVertices.comp UnaryArithmeticMachines.fp_succ).congr (fun _ => by simp [Nat.add_comm])
  have rows : FP (BitEncoding.ofLocal NC) (BitEncoding.ofLocal numericRowBitEncoding).list (numericGates L) :=
    ((FP.ofLocalProgram (numericGatesProgram L)).comp
      (PlanarHom.SourceListRecode.fp_recode (BitEncoding.ofLocal numericRowBitEncoding))).congr
      (fun code => numericGatesProgram_run L code)
  have gates : FP (BitEncoding.ofLocal NC) gateEncoding.list (fun code => (numericGates L code).map (NumericRow.shift 1)) :=
    ((rows.comp (PlanarHom.ListMapMachines.fp_map _ gateEncoding _ fp_row)).comp
      (PlanarHom.ListMapMachines.fp_map _ _ _ fp_shiftRow)).congr (fun _ => by simp)
  have base : FP (BitEncoding.ofLocal NC) MixedCode.encoding
      (fun code => (⟨1 + numericVertices code, numericRootEdges tie code, []⟩ : MixedCode)) :=
    (vertices.pair ((fp_numericRootEdges tie).pair
      (fp_const _ unaryItemEncoding.list []))).transportOutput (fun _ => rfl)
  exact (base.pair gates).transportOutput (fun _ => rfl)

/-- If every edge occurs exactly once among the left ports, the numeric variable graph of the code
    is its variable graph. -/
theorem numericVariableGraph_eq (code : RawCode)
    (leftCount : ∀ x : Fin code.edgeCount, (sidePorts code.left).count x = 1) :
    numericVariableGraph code.toNumeric = variableGraph code := by
  simp only [numericVariableGraph, variableGraph, numericVertices_eq code leftCount]
  congr 1
  simp only [RawCode.toNumeric, ← List.map_append, List.flatMap_map]
  apply List.flatMap_congr
  intro row _
  simp [numericRowEdges, Row.toNumeric, List.zip_map, ← List.map_tail]

/-- On a code with each edge once on the left, the numeric root network is the
network with the free root. -/
theorem numericRootNetwork_eq (L tie : ℕ) (code : RawCode)
    (leftCount : ∀ x : Fin code.edgeCount, (sidePorts code.left).count x = 1) :
    numericRootNetwork L tie code.toNumeric = rootNetwork L tie code := by
  show (⟨⟨1 + numericVertices code.toNumeric, numericRootEdges tie code.toNumeric, []⟩,
      (numericGates L code.toNumeric).map (NumericRow.shift 1)⟩ : Network) =
    ⟨⟨1 + code.edgeCount, rootEdges tie code, []⟩, code.left.map (rowGate 0 1) ++ code.right.map (rowGate L 1)⟩
  rw [numericVertices_eq code leftCount]
  have redges : numericRootEdges tie code.toNumeric = rootEdges tie code := by
    simp only [numericRootEdges, rootEdges, rootEdgesBy, numericVariableGraph_eq code leftCount]
  rw [redges]
  simp only [numericGates, RawCode.toNumeric, List.map_map, List.map_append]
  congr 2
  · apply List.map_congr_left
    intro row _
    simp [rowGate, Row.toNumeric, NumericRow.shift]
  · apply List.map_congr_left
    intro row _
    simp [rowGate, Row.toNumeric, NumericRow.shift]

end SymPlGH.HolantNetwork
