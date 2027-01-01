module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerOutputProgram
public import SymPlGH.Paper.Witnesses.OneFaceEmbedProgram

/-!
# The record of the sorted graph with pins at the ports in polynomial time

The record `Double.rawOutRecord` of the graph code, the ports and the pins is computed in
polynomial time (`Double.fp_rawOutRecord`), and so is its statement word
(`Double.writesWord_rawOutInput`). The apex code is written from the graph code and the ports,
the rows of the left-right planarity test of the apex code are computed, the rows of the vertices
of the graph are kept with the darts of the spokes deleted, and the face dart is the first dart of
the graph after a spoke in the row of the first port. The ordinary graph code of a two-sorted plane
input is read from its public bits (`Double.fp_sortedOrdinaryCode`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines

namespace Double

abbrev N_ordinaryEulerOutputProgramFP := PlanarHom.Complexity.BitEncoding.nat
abbrev B_ordinaryEulerOutputProgramFP := PlanarHom.Complexity.BitEncoding.bool
abbrev OrdinaryEulerOutputProgramFP.U := PlanarHom.Complexity.BitEncoding.unaryNat
open OrdinaryEulerOutputProgramFP
abbrev OrdinaryEulerOutputProgramFP.D := N_ordinaryEulerOutputProgramFP.prod B_ordinaryEulerOutputProgramFP

/-- The inputs of the record: the graph code, the ports and the pins. -/
abbrev outRecordInputBits :
    PlanarHom.Complexity.BitEncoding (PlanarCounting.Statement.GraphCode ×
        (List ℕ × List (ℕ × ℕ))) :=
  pinGraphBits.prod (N_ordinaryEulerOutputProgramFP.list.prod (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP).list)

/-! ### Zip with the rotated row -/

theorem zip_eq_zipIdx_map {α : Type*} (L R : List α) (d : α) (hl : L.length ≤ R.length) :
    L.zip R = L.zipIdx.map fun q => (q.1, R[q.2]?.getD d) := by
  apply List.ext_getElem
  · simp only [List.length_zip, List.length_map, List.length_zipIdx]
    omega
  · intro i h1 h2
    have hi : i < L.length := by simpa using h2
    simp only [List.getElem_zip, List.getElem_map, List.getElem_zipIdx, zero_add]
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem rotate_one_eq {α : Type*} (L : List α) : L.rotate 1 = L.drop 1 ++ L.take 1 := by
  cases L with
  | nil => rfl
  | cons a t => exact List.rotate_eq_drop_append_take (by simp)

theorem spokeKeptPairs_eq (m : ℕ) (L : List (ℕ × Bool)) :
    spokeKeptPairs m L = (L.zipIdx.map fun q =>
        (q.1, (L.drop 1 ++ L.take 1)[q.2]?.getD (0, false))).filter
      fun ab => !decide (ab.1.1 < m) && decide (ab.2.1 < m) := by
  unfold spokeKeptPairs
  rw [← rotate_one_eq, zip_eq_zipIdx_map L (L.rotate 1) (0, false) (by simp)]

/-! ### The face dart -/

theorem fp_rawNext : FP (N_ordinaryEulerOutputProgramFP.prod D.list) D (fun p => rawNext p.1 p.2) := by
  have hm := fp_fst N_ordinaryEulerOutputProgramFP D.list
  have hL := fp_snd N_ordinaryEulerOutputProgramFP D.list
  have hone := fp_const (N_ordinaryEulerOutputProgramFP.prod D.list) N_ordinaryEulerOutputProgramFP 1
  have hdrop := (hone.pair hL).comp (PlanarHom.ListDropMachines.fp_drop D (0, false))
  have htake := (hone.pair hL).comp (PlanarHom.PositiveBlockProgram.fp_take D (0, false))
  have hR := (hdrop.pair htake).comp (PlanarHom.ListMutationMachines.fp_append D)
  -- one pair of the zip: the dart and the dart at the same index in the rotated row
  have hf : FP (D.list.prod (D.prod N_ordinaryEulerOutputProgramFP)) (D.prod D)
      (fun p : List (ℕ × Bool) × ((ℕ × Bool) × ℕ) => (p.2.1, p.1[p.2.2]?.getD (0, false))) :=
    ((fp_snd D.list (D.prod N_ordinaryEulerOutputProgramFP)).comp (fp_fst D N_ordinaryEulerOutputProgramFP)).pair
      (((fp_fst D.list (D.prod N_ordinaryEulerOutputProgramFP)).pair ((fp_snd D.list (D.prod N_ordinaryEulerOutputProgramFP)).comp (fp_snd D N_ordinaryEulerOutputProgramFP))).comp
        (PlanarHom.ColoringEmitter.fp_getD D (0, false)))
  have hzip := (hR.pair (hL.comp (PlanarHom.ListIndexMachines.fp_zipIdx D))).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext D.list (D.prod N_ordinaryEulerOutputProgramFP) (D.prod D) _ hf)
  -- the test: a dart of an edge `≥ m` followed by a dart of an edge `< m`
  have ht1 : FP (N_ordinaryEulerOutputProgramFP.prod (D.prod D)) B_ordinaryEulerOutputProgramFP (fun p : ℕ × ((ℕ × Bool) × (ℕ × Bool)) => decide
      (p.2.1.1 < p.1)) :=
    PlanarHom.RadialPotts.Numeric.fp_lt
      (((fp_snd N_ordinaryEulerOutputProgramFP (D.prod D)).comp (fp_fst D D)).comp (fp_fst N_ordinaryEulerOutputProgramFP B_ordinaryEulerOutputProgramFP)) (fp_fst N_ordinaryEulerOutputProgramFP (D.prod D))
  have ht2 : FP (N_ordinaryEulerOutputProgramFP.prod (D.prod D)) B_ordinaryEulerOutputProgramFP (fun p : ℕ × ((ℕ × Bool) × (ℕ × Bool)) => decide
      (p.2.2.1 < p.1)) :=
    PlanarHom.RadialPotts.Numeric.fp_lt
      (((fp_snd N_ordinaryEulerOutputProgramFP (D.prod D)).comp (fp_snd D D)).comp (fp_fst N_ordinaryEulerOutputProgramFP B_ordinaryEulerOutputProgramFP)) (fp_fst N_ordinaryEulerOutputProgramFP (D.prod D))
  have ht : FP (N_ordinaryEulerOutputProgramFP.prod (D.prod D)) B_ordinaryEulerOutputProgramFP
      (fun p : ℕ × ((ℕ × Bool) × (ℕ × Bool)) => !decide (p.2.1.1 < p.1) && decide
          (p.2.2.1 < p.1)) :=
    ((ht1.pair ht2).comp (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_gate fun b => !b.1 &&
        b.2)).congr fun _ => rfl
  have hfilt := (hm.pair hzip).comp
    (PlanarHom.ListContextFilterMachines.fp_filterWithContext N_ordinaryEulerOutputProgramFP (D.prod D) _ ht)
  have hhead := hfilt.comp (PlanarHom.ListDecompositionMachines.fp_headD (D.prod D)
      ((0, false), (0, false)))
  refine (hhead.comp (fp_snd D D)).congr fun p => ?_
  simp only [Function.comp_apply]
  unfold rawNext
  rw [spokeKeptPairs_eq]

/-! ### The apex code -/

theorem fp_graphVertices : FP pinGraphBits U PlanarCounting.Statement.GraphCode.vertices :=
  (FP.transportInput (ea := pinGraphBits) (fun g : PlanarCounting.Statement.GraphCode =>
      (g.vertices, g.edges))
    (fun _ => rfl)
    (fp_fst U (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP).list)).congr fun _ => rfl

theorem fp_graphEdges : FP pinGraphBits (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP).list PlanarCounting.Statement.GraphCode.edges :=
  (FP.transportInput (ea := pinGraphBits) (fun g : PlanarCounting.Statement.GraphCode =>
      (g.vertices, g.edges))
    (fun _ => rfl)
    (fp_snd U (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP).list)).congr fun _ => rfl

theorem fp_rawApexMixed : FP outRecordInputBits MixedCode.encoding
    (fun x => (rawApex x.1 x.2.1).toPlanarHomMixedCode) := by
  let I := outRecordInputBits
  have hg := fp_fst pinGraphBits (N_ordinaryEulerOutputProgramFP.list.prod (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP).list)
  have hV := hg.comp fp_graphVertices
  have hVn := hV.comp PlanarHom.UnaryNatConversionMachine.fp_conversion
  have hE := hg.comp fp_graphEdges
  have hP := (fp_snd pinGraphBits (N_ordinaryEulerOutputProgramFP.list.prod (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP).list)).comp
      (fp_fst N_ordinaryEulerOutputProgramFP.list (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP).list)
  have hhead := hP.comp (PlanarHom.ListDecompositionMachines.fp_headD N_ordinaryEulerOutputProgramFP 0)
  have hsingle := (hhead.pair (fp_const I N_ordinaryEulerOutputProgramFP.list [])).comp
      (PlanarHom.ListMutationMachines.fp_cons N_ordinaryEulerOutputProgramFP)
  have hports := (hP.pair hsingle).comp (PlanarHom.ListMutationMachines.fp_append N_ordinaryEulerOutputProgramFP)
  -- mixed edges carry the label `0`
  have hlab : FP (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP) (N_ordinaryEulerOutputProgramFP.prod (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP)) (fun e : ℕ × ℕ => (e.1, (e.2, 0))) :=
    (fp_fst N_ordinaryEulerOutputProgramFP N_ordinaryEulerOutputProgramFP).pair ((fp_snd N_ordinaryEulerOutputProgramFP N_ordinaryEulerOutputProgramFP).pair (fp_const (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP) N_ordinaryEulerOutputProgramFP 0))
  have hspoke : FP (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP) (N_ordinaryEulerOutputProgramFP.prod (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP)) (fun p : ℕ × ℕ => (p.2, (p.1, 0))) :=
    (fp_snd N_ordinaryEulerOutputProgramFP N_ordinaryEulerOutputProgramFP).pair ((fp_fst N_ordinaryEulerOutputProgramFP N_ordinaryEulerOutputProgramFP).pair (fp_const (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP) N_ordinaryEulerOutputProgramFP 0))
  have hold := hE.comp (PlanarHom.ListMapMachines.fp_map (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP) (N_ordinaryEulerOutputProgramFP.prod (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP)) _ hlab)
  have hnew := (hVn.pair hports).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext N_ordinaryEulerOutputProgramFP N_ordinaryEulerOutputProgramFP (N_ordinaryEulerOutputProgramFP.prod (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP)) _ hspoke)
  have hedges := (hold.pair hnew).comp (PlanarHom.ListMutationMachines.fp_append
      (N_ordinaryEulerOutputProgramFP.prod (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP)))
  have hvert := hV.comp PlanarHom.UnaryArithmeticMachines.fp_succ
  have htuple := hvert.pair (hedges.pair (fp_const I (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP).list []))
  refine htuple.transportOutput fun x => ?_
  change _ = (U.prod ((N_ordinaryEulerOutputProgramFP.prod (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP)).list.prod (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP).list)).encode
    ((rawApex x.1 x.2.1).toPlanarHomMixedCode.vertices,
      ((rawApex x.1 x.2.1).toPlanarHomMixedCode.edges,
          (rawApex x.1 x.2.1).toPlanarHomMixedCode.unaries))
  congr 2
  simp [rawApex, PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode, List.map_append]

/-! ### The record -/

/-- **The record of the sorted graph with pins at the ports is computed in polynomial time** from
the graph code, the ports and the pins. -/
theorem fp_rawOutRecord : FP outRecordInputBits pinRecordBits
    (fun x => rawOutRecord x.1 x.2.1 x.2.2) := by
  have hg := fp_fst pinGraphBits (N_ordinaryEulerOutputProgramFP.list.prod (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP).list)
  have hV := (hg.comp fp_graphVertices).comp PlanarHom.UnaryNatConversionMachine.fp_conversion
  have hm := (hg.comp fp_graphEdges).comp (PlanarHom.Complexity.ListCodecMachines.fp_length
      (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP))
  have hP := (fp_snd pinGraphBits (N_ordinaryEulerOutputProgramFP.list.prod (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP).list)).comp
      (fp_fst N_ordinaryEulerOutputProgramFP.list (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP).list)
  have hpins := (fp_snd pinGraphBits (N_ordinaryEulerOutputProgramFP.list.prod (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP).list)).comp
      (fp_snd N_ordinaryEulerOutputProgramFP.list (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP).list)
  have hhead := hP.comp (PlanarHom.ListDecompositionMachines.fp_headD N_ordinaryEulerOutputProgramFP 0)
  have hR := fp_rawApexMixed.comp fp_embedRows
  -- the rows of the vertices of the graph, without the darts of the spokes
  have hkeep : FP (N_ordinaryEulerOutputProgramFP.prod D) B_ordinaryEulerOutputProgramFP (fun p : ℕ × (ℕ × Bool) => decide (p.2.1 < p.1)) :=
    PlanarHom.RadialPotts.Numeric.fp_lt ((fp_snd N_ordinaryEulerOutputProgramFP D).comp (fp_fst N_ordinaryEulerOutputProgramFP B_ordinaryEulerOutputProgramFP)) (fp_fst N_ordinaryEulerOutputProgramFP D)
  have hrow := PlanarHom.ListContextFilterMachines.fp_filterWithContext N_ordinaryEulerOutputProgramFP D _ hkeep
  have htake := (hV.pair hR).comp (PlanarHom.PositiveBlockProgram.fp_take D.list [])
  have hrows := (hm.pair htake).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext N_ordinaryEulerOutputProgramFP D.list D.list _ hrow)
  -- the face dart
  have hL := (hR.pair hhead).comp (PlanarHom.ColoringEmitter.fp_getD D.list [])
  have hface := (hm.pair hL).comp fp_rawNext
  refine (hg.pair (hrows.pair (hface.pair hpins))).congr fun x => ?_
  unfold rawOutRecord
  simp only [List.getD_eq_getElem?_getD]
  rfl

/-- **The statement word of the sorted graph with pins at the ports is written in polynomial time**
from the graph code, the ports and the pins. -/
theorem writesWord_rawOutInput :
    FP outRecordInputBits wordBits (fun x => rawOutInput x.1 x.2.1 x.2.2) :=
  fp_rawOutRecord.comp writesWord_pinRecord

/-! ### The graph code of a two-sorted plane input -/

/-- **The graph code of the bipartite double of a two-sorted plane input** (`Double.code`) is read
in polynomial time from the public bits of the input. -/
theorem fp_sortedOrdinaryCode :
    FP (BitEncoding.ofLocal SymPlGH.TwoSorted.publicInputBits) pinGraphBits
      (fun input : SymPlGH.TwoSorted.PlaneInput => code input.val) := by
  have hgraph : FP (BitEncoding.ofLocal SymPlGH.TwoSorted.publicInputBits)
      SymPlGH.GHStatement.publicInputBits SymPlGH.TwoSorted.PlaneInput.toOrdinaryInput :=
    SymPlGH.TwoSorted.PlaneInput.toOrdinaryBitized_polytime
  have hc := hgraph.comp fp_inputMixedCode
  have hv := hc.comp PlanarHom.Complexity.MixedCode.fp_vertices
  have he := hc.comp fp_mixedGraphCodeEdges
  refine (hv.pair he).transportOutput fun input => ?_
  change _ = (U.prod (N_ordinaryEulerOutputProgramFP.prod N_ordinaryEulerOutputProgramFP).list).encode ((code input.val).vertices, (code input.val).edges)
  congr 2
  simp [mixedGraphCode, PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode,
    SymPlGH.TwoSorted.PlaneInput.toOrdinaryInput,
    SymPlGH.TwoSorted.GraphCode.toOrdinaryCode, code, List.map_map, Function.comp_def]

end Double

end SymPlGH.Paper.Witnesses
