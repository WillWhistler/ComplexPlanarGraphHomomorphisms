module

public import SymPlGH.Problem.Qrim.QrimSkeletonEdges
public import SymPlGH.Problem.Qrim.QrimMixedInput
public import SymPlGH.Problem.Qrim.QrimCrossingTemplate
public import PlanarHom.FixedGadgetNetworkCompiler

/-!
# The actual mixed query with its paid crossing roster

The base retains all old unary occurrences. It adds sort marks
only at the actual new cuts and column vertices, with a counted
unary vertex header. The common fixed-template compiler inserts
the four private sites of each paid crossing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.FixedGadgetNetwork
open SymPlGH (natBitEncoding prodBitEncoding listBitEncoding)
open SymPlGH.Complexity.Structured

abbrev QrimNumberedNetwork.PN := BitEncoding.nat
open QrimNumberedNetwork
abbrev PU := BitEncoding.unaryNat
abbrev PE := PN.prod (PN.prod PN)
abbrev PF := PN.prod PN
abbrev N_qrimNumberedNetwork := natBitEncoding
abbrev Word_qrimNumberedNetwork := listBitEncoding N_qrimNumberedNetwork
abbrev Rows_qrimNumberedNetwork := listBitEncoding qrimIssuedContactRowBits
private abbrev Binary := listBitEncoding qrimBinaryOccurrenceBits
abbrev Code_qrimNumberedNetwork := MixedCode.encoding.toFinEncoding

abbrev QrimNetworkInput := MixedCode × List (ℕ × List QrimContact)
abbrev qrimNetworkInputBits := prodBitEncoding Code_qrimNumberedNetwork Rows_qrimNumberedNetwork

def fromSourceEdge : Program QrimBinaryOccurrence QrimBinaryOccurrence PE.toFinEncoding
    qrimBinaryOccurrenceBits :=
  let source := (fp_fst PN (PN.prod PN)).toLocalProgram N_qrimNumberedNetwork (fun _ => rfl)
  let after := fp_snd PN (PN.prod PN)
  let target := (after.comp (fp_fst PN PN)).toLocalProgram N_qrimNumberedNetwork (fun _ => rfl)
  let label := (after.comp (fp_snd PN PN)).toLocalProgram N_qrimNumberedNetwork (fun _ => rfl)
  source.fanout (target.fanout label)

def intoSourceEdge : Program QrimBinaryOccurrence QrimBinaryOccurrence qrimBinaryOccurrenceBits
    PE.toFinEncoding := by
  let edge := prodBitEncoding N_qrimNumberedNetwork (prodBitEncoding N_qrimNumberedNetwork N_qrimNumberedNetwork)
  let source := (FP.ofLocalProgram (projectFirst N_qrimNumberedNetwork (prodBitEncoding N_qrimNumberedNetwork N_qrimNumberedNetwork))).transportOutput (ec := PN)
    (fun _ => rfl)
  let after := projectSecond N_qrimNumberedNetwork (prodBitEncoding N_qrimNumberedNetwork N_qrimNumberedNetwork)
  let target := (FP.ofLocalProgram ((projectFirst N_qrimNumberedNetwork N_qrimNumberedNetwork).comp after)).transportOutput (ec := PN) (fun _ => rfl)
  let label := (FP.ofLocalProgram ((projectSecond N_qrimNumberedNetwork N_qrimNumberedNetwork).comp after)).transportOutput (ec := PN) (fun _ => rfl)
  exact ((source.pair (target.pair label)) : FP (BitEncoding.ofLocal edge) PE id).toLocalProgram
    PE.toFinEncoding (fun _ => rfl)

private theorem fp_lengthFromFramed {X : Type} (enc : SymPlGH.BitEncoding X) :
    FP (BitEncoding.ofLocal (listBitEncoding enc)) PU (fun xs : List X => xs.length) := by
  let E := BitEncoding.ofLocal enc
  let recode := FP.ofLocalProgram (PlanarHom.SourceListRecode.program E)
  exact (recode.transportOutput (ec := E.list) (fun _ => rfl)).comp (ListUnaryLengthMachine.fp_length E)

theorem fp_numberedNewMarks (label : ℕ) :
    FP (PN.prod PU) PF.list (fun p => (List.range p.2).map (fun i => (p.1+i,label))) := by
  let base := fp_fst PN PU
  let count := (fp_snd PN PU).comp UnaryArithmeticMachines.fp_range
  let index := BinaryArithmetic.fp_addition.pair (fp_const (PN.prod PN) PN label)
  exact (base.pair count).comp (ListContextMachines.fp_mapWithContext PN PN PF _ index)

theorem fp_columnLayoutCount :
    FP (BitEncoding.ofLocal qrimNetworkInputBits) PU
      (fun input => ((numberedQrimVerticesProgram.run input.2).2).length) := by
  let view := numberedQrimVerticesProgram.comp (projectSecond Code_qrimNumberedNetwork Rows_qrimNumberedNetwork)
  let sites := (projectSecond (prodBitEncoding Word_qrimNumberedNetwork Word_qrimNumberedNetwork) (listBitEncoding qrimPrivateSiteBits)).comp view
  exact (FP.ofLocalProgram sites).comp (fp_lengthFromFramed qrimPrivateSiteBits)

theorem fp_returnLayoutCount :
    FP (BitEncoding.ofLocal qrimNetworkInputBits) PU
      (fun input => ((numberedQrimVerticesProgram.run input.2).1.2).length) := by
  let view := numberedQrimVerticesProgram.comp (projectSecond Code_qrimNumberedNetwork Rows_qrimNumberedNetwork)
  let active := (projectSecond Word_qrimNumberedNetwork Word_qrimNumberedNetwork).comp
    ((projectFirst (prodBitEncoding Word_qrimNumberedNetwork Word_qrimNumberedNetwork) (listBitEncoding qrimPrivateSiteBits)).comp view)
  exact (FP.ofLocalProgram active).comp (fp_lengthFromFramed N_qrimNumberedNetwork)

/-- Build the concrete shared graph and its complete list of fixed
template inputs before the final bounded network scan. -/
def numberedQrimNetworkProgram (paidP paidQ : ℕ) (tag : Fin 2) (domains : ℕ) :
    Program QrimNetworkInput Network qrimNetworkInputBits networkEncoding.toFinEncoding := by
  let g := projectFirst Code_qrimNumberedNetwork Rows_qrimNumberedNetwork
  let rows := projectSecond Code_qrimNumberedNetwork Rows_qrimNumberedNetwork
  let view := numberedQrimVerticesProgram.comp rows
  let source := (FP.ofLocalProgram g).transportOutput (ec := MixedCode.encoding) (fun _ => rfl)
  let n := source.comp MixedCode.fp_vertices
  let binaryN := n.comp UnaryNatConversionMachine.fp_conversion
  let names := qrimCouponLayoutProgram.comp ((binaryN.toLocalProgram N_qrimNumberedNetwork (fun _ => rfl)).fanout view)
  let columns := (projectFirst qrimColumnAddressesBits qrimRowCutAddressesBits).comp names
  let cuts := (projectSecond qrimColumnAddressesBits qrimRowCutAddressesBits).comp names
  let oo := source.comp MixedCode.fp_edges
  let word := (PlanarHom.LocalListRecode.localProgram PE).comp (oo.toLocalProgram PE.list.toFinEncoding (fun _ => rfl))
  let old := (mapFramedList fromSourceEdge).comp word
  let oldPieces := (qrimClippedOccurrencesProgram paidP).comp (cuts.fanout old)
  let rim := (qrimNumberedLaneOccurrencesProgram paidQ).comp (columns.fanout rows)
  let binary := (appendFramedList qrimBinaryOccurrenceBits).comp (oldPieces.fanout rim)
  let sourceBinary := (PlanarHom.SourceListRecode.program PE).comp ((mapFramedList intoSourceEdge).comp binary)
  let allEdges := (FP.ofLocalProgram sourceBinary).transportOutput (ec := PE.list) (fun _ => rfl)
  let cutCount := ((fp_const _ PU 4).pair fp_returnLayoutCount).comp UnaryPolynomialMachines.fp_mul
  let throughCols := (n.pair fp_columnLayoutCount).comp UnaryPolynomialMachines.fp_add
  let all_vertices := (throughCols.pair cutCount).comp UnaryPolynomialMachines.fp_add
  let colMarks := (binaryN.pair fp_columnLayoutCount).comp (fp_numberedNewMarks (domains+(1-tag).val))
  let cutMarks := ((throughCols.comp UnaryNatConversionMachine.fp_conversion).pair cutCount).comp
    (fp_numberedNewMarks (domains+tag.val))
  let appendUnary := ListMutationMachines.fp_append PF
  let newMarks := (colMarks.pair cutMarks).comp appendUnary
  let allMarks := ((source.comp MixedCode.fp_unaries).pair newMarks).comp appendUnary
  let occurrences := all_vertices.pair (allEdges.pair allMarks)
  let base : FP (BitEncoding.ofLocal qrimNetworkInputBits) MixedCode.encoding
      (fun input =>
        let issued := numberedQrimVerticesProgram.run input.2
        let colLength := issued.2.length
        let cutLength := 4 * issued.1.2.length
        ⟨input.1.vertices + colLength + cutLength,sourceBinary.run input,
          input.1.unaries ++ ((List.range colLength).map (fun i => (input.1.vertices+i,domains+(1-tag).val)) ++
            (List.range cutLength).map (fun i => (input.1.vertices+colLength+i,domains+tag.val)))⟩) :=
    occurrences.transportOutput (fun _ => rfl)
  let darts := (projectFirst Word_qrimNumberedNetwork Word_qrimNumberedNetwork).comp
    ((projectFirst (prodBitEncoding Word_qrimNumberedNetwork Word_qrimNumberedNetwork) (listBitEncoding qrimPrivateSiteBits)).comp view)
  let ports := qrimNumberedCrossingRosterProgram.comp (names.fanout darts)
  let sourcePorts := (PlanarHom.SourceListRecode.program (BitEncoding.ofLocal N_qrimNumberedNetwork)).comp (Program.identity Word_qrimNumberedNetwork)
  let sourceRows := (mapFramedList sourcePorts).comp ports
  let gate := ((fp_const PN.list PN 0).pair (fp_id PN.list)).toLocalProgram gateEncoding.toFinEncoding (fun _ => rfl)
  let gates := (PlanarHom.SourceListRecode.program gateEncoding).comp ((mapFramedList gate).comp sourceRows)
  let gateFP := (FP.ofLocalProgram gates).transportOutput (ec := gateEncoding.list) (fun _ => rfl)
  let network := base.pair gateFP
  let code := base.toLocalProgram Code_qrimNumberedNetwork (fun _ => rfl)
  exact (network.transportOutput (ec := networkEncoding) (g := fun input => ⟨code.run input,gates.run input⟩)
    (fun _ => rfl)).toLocalProgram networkEncoding.toFinEncoding (fun _ => rfl)

attribute [local irreducible] numberedQrimVerticesProgram qrimCouponLayoutProgram
  qrimClippedOccurrencesProgram qrimNumberedLaneOccurrencesProgram qrimNumberedCrossingRosterProgram in
/-- The actual output keeps all old unary factors, prints each
new domain mark once, and attaches exactly the issued port rows. -/
theorem numberedQrimNetworkProgram_run (paidP paidQ : ℕ) (tag : Fin 2) (domains : ℕ)
    (g : MixedCode) (rows : List (ℕ × List QrimContact)) :
    (numberedQrimNetworkProgram paidP paidQ tag domains).run (g,rows) =
      let issued := numberedQrimVerticesProgram.run rows
      let layout := qrimCouponLayoutProgram.run (g.vertices,issued)
      let colLength := issued.2.length
      let cutLength := 4 * issued.1.2.length
      ⟨⟨g.vertices+colLength+cutLength,
          (qrimClippedOccurrencesProgram paidP).run (layout.2,g.edges) ++
            (qrimNumberedLaneOccurrencesProgram paidQ).run (layout.1,rows),
          g.unaries ++ ((List.range colLength).map (fun i => (g.vertices+i,domains+(1-tag).val)) ++
            (List.range cutLength).map (fun i => (g.vertices+colLength+i,domains+tag.val)))⟩,
        (qrimNumberedCrossingRosterProgram.run (layout,issued.1.1)).map (fun ports => (0,ports))⟩ := by
  let issued := numberedQrimVerticesProgram.run rows
  let layout := qrimCouponLayoutProgram.run (g.vertices,issued)
  let colLength := issued.2.length
  let cutLength := 4 * issued.1.2.length
  let marks := g.unaries ++ ((List.range colLength).map (fun i => (g.vertices+i,domains+(1-tag).val)) ++
    (List.range cutLength).map (fun i => (g.vertices+colLength+i,domains+tag.val)))
  change (⟨⟨g.vertices+colLength+cutLength,
      (((qrimClippedOccurrencesProgram paidP).run (layout.2,g.edges.map id)) ++
        (qrimNumberedLaneOccurrencesProgram paidQ).run (layout.1,rows)).map id,marks⟩,
      ((qrimNumberedCrossingRosterProgram.run (layout,issued.1.1)).map id).map (fun ports => (0,ports))⟩ :
        Network) = _
  rw [List.map_id,List.map_id,List.map_id]

/-- A single costed issued graph using the original numbered
component reader and the standard bounded fixed-template compiler. -/
def numberedPaidQrimQueryProgram {b : ℕ}
    (cross maskP maskQ paidP : Fin b) (tag : Fin 2) (h domains : ℕ) (returnLabel : ℕ) :
    Program (MixedCode × List Bool) MixedCode qrimMixedRowsBits Code_qrimNumberedNetwork := by
  let input := (fp_fst MixedCode.encoding BitEncoding.bool.list).toLocalProgram Code_qrimNumberedNetwork (fun _ => rfl)
  let rows := numberedQrimContactRowsProgram.comp (numberedQrimMixedInputProgram returnLabel)
  let network := (numberedQrimNetworkProgram paidP.val maskQ.val tag domains).comp (input.fanout rows)
  let compile := (fp_compile [qrimCrossingTemplate cross maskP maskQ tag h domains]).toLocalProgram Code_qrimNumberedNetwork (fun _ => rfl)
  exact compile.comp network

theorem numberedPaidQrimQueryProgram_run {b : ℕ}
    (cross maskP maskQ paidP : Fin b) (tag : Fin 2) (h domains : ℕ) (returnLabel : ℕ)
    (g : MixedCode) (sides : List Bool) :
    (numberedPaidQrimQueryProgram cross maskP maskQ paidP tag h domains returnLabel).run (g,sides) =
      compile [qrimCrossingTemplate cross maskP maskQ tag h domains]
        ((numberedQrimNetworkProgram paidP.val maskQ.val tag domains).run
          (g,numberedQrimContactRowsProgram.run ((numberedQrimMixedInputProgram returnLabel).run (g,sides)))) :=
  rfl

end SymPlGH.TwoSorted
