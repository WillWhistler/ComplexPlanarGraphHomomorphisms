module

public import SymPlGH.Problem.HolantNetwork
public import SymPlGH.Statement.DisjointUnionMachine
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.ProductRouting
public import PlanarHom.FixedGadgetNetworkMachines
public import PlanarHom.LocalProgramBridge
public import PlanarHom.MachineOutputTransport
public import PlanarHom.SourceListRecode
public import PlanarHom.SourceUnaryRecode
public import PlanarHom.ListMapMachines
public import PlanarHom.PairProjectionMachines

/-!
# The writer of the gate network of a code is polynomial time

The gate network without extra edges and with no shifted vertices is printed
from the numeric form of a code: the base vertex count is the edge count
(bounded by the number of left ports), the gates are the left rows followed
by the right rows with their labels shifted. Every step is a standard
program of the structured library or a source machine.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.HolantNetwork

open PlanarHom.Complexity PlanarHom.FixedGadgetNetwork
open SymPlGH SymPlGH.Statement SymPlGH.Complexity.Structured
open scoped Classical

/-- The gates of the numeric form of a code. -/
def numericGates (L : ℕ) (code : NumericCode) : List NumericRow :=
  code.2.1 ++ code.2.2.map fun r => (L + r.1, r.2)

/-- The base vertex count of the numeric form of a code: its edge count,
bounded by its number of left ports. -/
def numericVertices (code : NumericCode) : ℕ :=
  min code.1 (code.2.1.map fun r => r.2).flatten.length

/-- The gate network printed from the numeric form of a code. -/
def numericNetwork (L : ℕ) (code : NumericCode) : Network where
  base := ⟨numericVertices code, [], []⟩
  gates := numericGates L code

abbrev HolantNetworkWriter.NR := numericRowBitEncoding
open HolantNetworkWriter
abbrev HolantNetworkWriter.NC := numericCodeBitEncoding
abbrev HolantNetworkWriter.NN := natBitEncoding
abbrev HolantNetworkWriter.NL := listBitEncoding natBitEncoding
abbrev HolantNetworkWriter.LR := listBitEncoding numericRowBitEncoding

/-- Shift the label of a row by `L`. -/
def shiftRowProgram (L : ℕ) : Program NumericRow NumericRow NR NR :=
  (add.comp ((constant NR NN L).fanout (projectFirst NN NL))).fanout (projectSecond NN NL)

/-- Running `shiftRowProgram` on `r` returns `(L + r.1, r.2)`. -/
theorem shiftRowProgram_run (L : ℕ) (r : NumericRow) : (shiftRowProgram L).run r = (L + r.1, r.2) := by
  simp [shiftRowProgram]

/-- The projection to the left rows. -/
def leftRowsProgram : Program NumericCode (List NumericRow) NC LR :=
  (projectFirst LR LR).comp (projectSecond NN (prodBitEncoding LR LR))

/-- The projection to the right rows. -/
def rightRowsProgram : Program NumericCode (List NumericRow) NC LR :=
  (projectSecond LR LR).comp (projectSecond NN (prodBitEncoding LR LR))

/-- The numeric gates. -/
def numericGatesProgram (L : ℕ) : Program NumericCode (List NumericRow) NC LR :=
  (appendFramedList NR).comp (leftRowsProgram.fanout ((mapFramedList (shiftRowProgram L)).comp rightRowsProgram))

/-- The program computes `numericGates L code`. -/
theorem numericGatesProgram_run (L : ℕ) (code : NumericCode) :
    (numericGatesProgram L).run code = numericGates L code := by
  simp [numericGatesProgram, leftRowsProgram, rightRowsProgram, numericGates, shiftRowProgram_run]

/-- The base vertex count in unary. -/
def numericVerticesProgram : Program NumericCode ℕ NC unaryNatBitEncoding :=
  boundedBinaryToUnary.comp ((projectFirst NN (prodBitEncoding LR LR)).fanout
    ((framedListLengthUnary NN).comp ((flattenFramedList NN).comp
      ((mapFramedList (projectSecond NN NL)).comp leftRowsProgram))))

/-- The vertices program lists the numeric vertices of the code. -/
theorem numericVerticesProgram_run (code : NumericCode) :
    numericVerticesProgram.run code = numericVertices code := by
  simp [numericVerticesProgram, leftRowsProgram, numericVertices, projectSecond_run, Function.comp_def]

/-- Rows are polynomial-time transferable to gate encodings. -/
theorem fp_row : FP (BitEncoding.ofLocal NR) gateEncoding (fun r : NumericRow => r) := by
  have label : FP (BitEncoding.ofLocal NR) BitEncoding.nat Prod.fst :=
    (FP.ofLocalProgram (projectFirst NN NL)).transportOutput (fun _ => rfl)
  have ports : FP (BitEncoding.ofLocal NR) BitEncoding.nat.list Prod.snd :=
    ((FP.ofLocalProgram (projectSecond NN NL)).comp (PlanarHom.SourceListRecode.fp_recode BitEncoding.nat)).congr
      (fun _ => rfl)
  exact (label.pair ports).transportOutput (fun _ => rfl)

/-- **The numeric network writer is polynomial time.** -/
theorem fp_numericNetwork (L : ℕ) :
    FP (BitEncoding.ofLocal NC) networkEncoding (numericNetwork L) := by
  have vertices : FP (BitEncoding.ofLocal NC) BitEncoding.unaryNat numericVertices :=
    ((FP.ofLocalProgram numericVerticesProgram).comp PlanarHom.SourceUnaryRecode.fp_recode).congr
      (fun code => numericVerticesProgram_run code)
  have rows : FP (BitEncoding.ofLocal NC) (BitEncoding.ofLocal NR).list (numericGates L) :=
    ((FP.ofLocalProgram (numericGatesProgram L)).comp
      (PlanarHom.SourceListRecode.fp_recode (BitEncoding.ofLocal NR))).congr
      (fun code => numericGatesProgram_run L code)
  have gates : FP (BitEncoding.ofLocal NC) gateEncoding.list (numericGates L) :=
    (rows.comp (PlanarHom.ListMapMachines.fp_map _ gateEncoding _ fp_row)).congr (fun _ => List.map_id _)
  have base : FP (BitEncoding.ofLocal NC) MixedCode.encoding
      (fun code => (⟨numericVertices code, [], []⟩ : MixedCode)) :=
    (vertices.pair ((fp_const _ edgeItemEncoding.list []).pair (fp_const _ unaryItemEncoding.list [])))
      |>.transportOutput (fun _ => rfl)
  exact (base.pair gates).transportOutput (fun _ => rfl)

/-- For a code in which every edge occurs once on the left, the numeric vertex count of the code is
    its number of edges. -/
theorem numericVertices_eq (code : RawCode)
    (leftCount : ∀ x : Fin code.edgeCount, (sidePorts code.left).count x = 1) :
    numericVertices code.toNumeric = code.edgeCount := by
  apply min_eq_left
  have hlen : ((code.toNumeric.2.1.map fun r => r.2).flatten).length = (sidePorts code.left).length := by
    simp only [RawCode.toNumeric, sidePorts, List.length_flatten, List.length_flatMap, List.map_map]
    congr 1
    apply List.map_congr_left
    intro r _
    simp [Row.toNumeric]
  rw [hlen]
  have hsub : (Finset.univ : Finset (Fin code.edgeCount)) ⊆ (sidePorts code.left).toFinset := by
    intro x _
    rw [List.mem_toFinset]
    exact List.count_pos_iff.mp (by rw [leftCount x]; omega)
  calc code.edgeCount = (Finset.univ : Finset (Fin code.edgeCount)).card := by simp
    _ ≤ (sidePorts code.left).toFinset.card := Finset.card_le_card hsub
    _ ≤ (sidePorts code.left).length := List.toFinset_card_le _

/-- On a code with each edge once on the left, the numeric network is the
gate network without extra edges. -/
theorem numericNetwork_eq (L : ℕ) (code : RawCode)
    (leftCount : ∀ x : Fin code.edgeCount, (sidePorts code.left).count x = 1) :
    numericNetwork L code.toNumeric = network L 0 [] code := by
  show (⟨⟨numericVertices code.toNumeric, [], []⟩, numericGates L code.toNumeric⟩ : Network) =
    ⟨⟨0 + code.edgeCount, [], []⟩, code.left.map (rowGate 0 0) ++ code.right.map (rowGate L 0)⟩
  rw [numericVertices_eq code leftCount, zero_add]
  simp only [numericGates, RawCode.toNumeric, List.map_map]
  congr 2
  · apply List.map_congr_left
    intro row _
    simp [rowGate, Row.toNumeric]
  · apply List.map_congr_left
    intro row _
    simp [rowGate, Row.toNumeric]

end SymPlGH.HolantNetwork
