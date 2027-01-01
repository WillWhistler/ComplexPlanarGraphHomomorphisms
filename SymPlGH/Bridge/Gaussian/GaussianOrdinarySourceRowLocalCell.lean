module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinarySourceRowForcedAux
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryLocalOccupiedPacket
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryRowCoefficientBlock

/-!
# A public vertex cell without a list decomposition premise

The official sparse compiler keeps one placed block for each public
vertex.  The local-cell theorem can therefore be indexed directly by
the vertex position; the prefix and suffix decomposition is internal.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Problem.Matching

variable {P : Presentation 2}

/-- The numeric word's local Boolean bits are the official row bits
after transporting the public port positions to the signature arity.
This equality covers both shores. -/
theorem ordinaryRowNumericLocalAssignment_eq_chart
    {e : ℕ} {s : SymPlGH.Statement.Signature P.K 2}
    (right : Bool) (row : Row e)
    (harity : row.ports.length = s.arity)
    (assignment : Fin e → Fin 2) :
    (fun port : Fin s.arity =>
      ordinaryRowNumericLocalAssignment right row.ports
        assignment
        (Fin.cast (by
          simp [ordinaryRowNumericPhysicalWord, harity] :
            s.arity =
              (ordinaryRowNumericPhysicalWord
                right row.ports).length) port)) =
      ordinaryRowLocalAssignment row harity assignment := by
  funext port
  rfl

/-- The complete selected source word survives an arity cast without
changing any numeric mode or its position. -/
theorem forcedAuxSourceWord_cast
    {α : Type} {n m r : ℕ}
    (h : n = m)
    (assignment : Fin n → Fin 2)
    (source : List α)
    (hsize : source.length = n + r) :
    List.ofFn (fun index : Fin
      ((occupiedBooleanPorts assignment).card + r) =>
      source.get
        (Fin.cast hsize.symm
          (forcedAuxModeIndex (r := r)
            (occupiedBooleanPorts assignment) index))) =
    List.ofFn (fun index : Fin
      ((occupiedBooleanPorts
        (fun port : Fin m =>
          assignment (Fin.cast h.symm port))).card + r) =>
      source.get
        (Fin.cast (by simpa only [h] using hsize :
            source.length = m + r).symm
          (forcedAuxModeIndex (r := r)
            (occupiedBooleanPorts
              (fun port : Fin m =>
                assignment (Fin.cast h.symm port))) index))) := by
  cases h
  rfl

/-- An auxiliary count identified propositionally with the chart
count changes neither the selected word nor its order. -/
theorem forcedAuxSourceWord_auxCast
    {α : Type} {n r t : ℕ}
    (h : r = t)
    (occupied : Finset (Fin n))
    (source : List α)
    (hsize : source.length = n + r) :
    List.ofFn (fun index : Fin (occupied.card + r) =>
      source.get
        (Fin.cast hsize.symm
          (forcedAuxModeIndex (r := r) occupied index))) =
    List.ofFn (fun index : Fin (occupied.card + t) =>
      source.get
        (Fin.cast (by simpa only [h] using hsize :
            source.length = n + t).symm
          (forcedAuxModeIndex (r := t) occupied index))) := by
  cases h
  rfl

/-- For a valid chart arity, the numeric occupation filter prints
the official chart's occupied physical and auxiliary modes in the
chart's own local order. -/
theorem ordinaryRowNumeric_filter_chartOrder
    {e : ℕ} {s : SymPlGH.Statement.Signature P.K 2}
    (right : Bool) (row : Row e)
    (harity : row.ports.length = s.arity)
    (assignment : Fin e → Fin 2)
    (auxiliary : List ℕ)
    (hauxiliary : ∀ mode ∈ auxiliary, 2 * e ≤ mode) :
    let physical := ordinaryRowNumericPhysicalWord
      right row.ports
    let source := physical ++ auxiliary
    let chartOccupied := occupiedBooleanPorts
      (ordinaryRowLocalAssignment row harity assignment)
    let hsize : source.length = s.arity + auxiliary.length := by
      simp [source, physical,
        ordinaryRowNumericPhysicalWord, harity]
    source.filter (ordinaryKeepNumericMode assignment) =
      List.ofFn (fun chosen : Fin
        (chartOccupied.card + auxiliary.length) =>
        source.get
          (Fin.cast hsize.symm
            (forcedAuxModeIndex (r := auxiliary.length)
              chartOccupied chosen))) := by
  intro physical source chartOccupied hsize
  let numericAssignment := ordinaryRowNumericLocalAssignment
    right row.ports assignment
  let hword :
      (ordinaryRowNumericPhysicalWord right row.ports).length =
        s.arity := by
    simpa only [ordinaryRowNumericPhysicalWord,
      List.length_map] using harity
  have hnumeric :
      source.filter (ordinaryKeepNumericMode assignment) =
      List.ofFn (fun chosen : Fin
        ((occupiedBooleanPorts numericAssignment).card +
          auxiliary.length) =>
        source.get
          (Fin.cast (by simp [source, physical] :
              (ordinaryRowNumericPhysicalWord
                right row.ports).length + auxiliary.length =
                source.length)
            (forcedAuxModeIndex (r := auxiliary.length)
              (occupiedBooleanPorts numericAssignment) chosen))) :=
    ordinaryRowNumeric_filter_forcedAux
      right row.ports assignment auxiliary hauxiliary
  rw [hnumeric]
  have hcast := forcedAuxSourceWord_cast
    hword numericAssignment source
      (by simp [source, physical] :
        source.length =
          (ordinaryRowNumericPhysicalWord
            right row.ports).length + auxiliary.length)
  rw [hcast]
  have hassign :
      (fun port : Fin s.arity =>
        numericAssignment (Fin.cast hword.symm port)) =
      ordinaryRowLocalAssignment row harity assignment := by
    simpa only [numericAssignment] using
      ordinaryRowNumericLocalAssignment_eq_chart
        right row harity assignment
  rw [hassign]

/-- The same chart-order identity for a source word supplied by the
public compiler rather than written as a literal append. -/
theorem ordinaryRowNumeric_filter_chartOrder_of_source
    {e : ℕ} {s : SymPlGH.Statement.Signature P.K 2}
    (right : Bool) (row : Row e)
    (harity : row.ports.length = s.arity)
    (assignment : Fin e → Fin 2)
    (auxiliary source : List ℕ)
    (hsource : source =
      ordinaryRowNumericPhysicalWord right row.ports ++
        auxiliary)
    (hauxiliary : ∀ mode ∈ auxiliary, 2 * e ≤ mode)
    (hsize : source.length = s.arity + auxiliary.length) :
    let chartOccupied := occupiedBooleanPorts
      (ordinaryRowLocalAssignment row harity assignment)
    source.filter (ordinaryKeepNumericMode assignment) =
      List.ofFn (fun chosen : Fin
        (chartOccupied.card + auxiliary.length) =>
        source.get
          (Fin.cast hsize.symm
            (forcedAuxModeIndex (r := auxiliary.length)
              chartOccupied chosen))) := by
  intro chartOccupied
  subst source
  exact ordinaryRowNumeric_filter_chartOrder
    right row harity assignment auxiliary hauxiliary

/-- The filtered numeric source word has exactly one position for
each occupied chart port and every auxiliary mode. -/
theorem ordinaryRowNumeric_filter_chartLength_of_source
    {e : ℕ} {s : SymPlGH.Statement.Signature P.K 2}
    (right : Bool) (row : Row e)
    (harity : row.ports.length = s.arity)
    (assignment : Fin e → Fin 2)
    (auxiliary source : List ℕ)
    (hsource : source =
      ordinaryRowNumericPhysicalWord right row.ports ++
        auxiliary)
    (hauxiliary : ∀ mode ∈ auxiliary, 2 * e ≤ mode) :
    (source.filter
      (ordinaryKeepNumericMode assignment)).length =
      (occupiedBooleanPorts
        (ordinaryRowLocalAssignment row harity assignment)).card +
        auxiliary.length := by
  let hsize : source.length = s.arity + auxiliary.length := by
    rw [hsource, List.length_append]
    simpa only [ordinaryRowNumericPhysicalWord,
      List.length_map] using
      congrArg (fun count => count + auxiliary.length) harity
  have h := ordinaryRowNumeric_filter_chartOrder_of_source
    right row harity assignment auxiliary source hsource
      hauxiliary hsize
  simpa only [List.length_ofFn] using congrArg List.length h

/-- Every two modes of a source-paid public vertex recover that
vertex's unplaced local sparse cell in the official signed packet. -/
theorem planeInputOrdinarySignedSparseData_localCell_at
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (index : Fin
      (rawCodeOrdinaryNumericPlacedBlocks tables input.val).length)
    (i j : Fin
      ((rawCodeOrdinaryNumericPlacedBlocks tables input.val).get
        index).indices.length) :
    let selected :=
      (rawCodeOrdinaryNumericPlacedBlocks tables input.val).get
        index
    numericSkewCell
      (selected.indices[i.val], selected.indices[j.val])
      ((planeInputOrdinarySignedSparseDataProgram
        tables signing).run input).2.1 =
      numericSkewCell (i.val, j.val) selected.records := by
  dsimp only
  let blocks := rawCodeOrdinaryNumericPlacedBlocks tables input.val
  have hsplit :
      blocks = blocks.take index.val ++
        blocks.get index :: blocks.drop (index.val + 1) := by
    calc
      blocks = blocks.take index.val ++ blocks.drop index.val :=
        (List.take_append_drop index.val blocks).symm
      _ = blocks.take index.val ++
            blocks.get index :: blocks.drop (index.val + 1) := by
        rw [List.drop_eq_getElem_cons index.isLt]
        rfl
  exact planeInputOrdinarySignedSparseData_localCell
    tables signing input
      (blocks.take index.val) (blocks.drop (index.val + 1))
      (blocks.get index) hsplit i j

/-- Once a source-paid block is identified with a chart packet, its
official signed global cell at the chart's occupied local positions
is exactly the occupied bordered quadratic cell. No sign is lost in
the placement step. -/
theorem ordinarySourceRow_forcedAuxCell_eq_chart
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (index : Fin
      (rawCodeOrdinaryNumericPlacedBlocks tables input.val).length)
    {s : SymPlGH.Statement.Signature P.K 2}
    (chart : OrdinaryBorderedMatchgateChart P s)
    (hsize :
      ((rawCodeOrdinaryNumericPlacedBlocks tables input.val).get
        index).indices.length = s.arity + chart.auxiliaryCount)
    (hrecords :
      ((rawCodeOrdinaryNumericPlacedBlocks tables input.val).get
        index).records = ordinaryLocalBorderedBlock chart)
    (occupied : Finset (Fin s.arity))
    (i j : Fin (occupied.card + chart.auxiliaryCount)) :
    let selected :=
      (rawCodeOrdinaryNumericPlacedBlocks tables input.val).get
        index
    numericSkewCell
      (selected.indices.get
          (Fin.cast hsize.symm
            (forcedAuxModeIndex (r := chart.auxiliaryCount)
              occupied i)),
       selected.indices.get
          (Fin.cast hsize.symm
            (forcedAuxModeIndex (r := chart.auxiliaryCount)
              occupied j)))
      ((planeInputOrdinarySignedSparseDataProgram
        tables signing).run input).2.1 =
      borderedOccupiedQuadratic chart.quadratic chart.linear
        occupied i j := by
  dsimp only
  let selected :=
    (rawCodeOrdinaryNumericPlacedBlocks tables input.val).get index
  let localI : Fin selected.indices.length :=
    Fin.cast hsize.symm
      (forcedAuxModeIndex (r := chart.auxiliaryCount) occupied i)
  let localJ : Fin selected.indices.length :=
    Fin.cast hsize.symm
      (forcedAuxModeIndex (r := chart.auxiliaryCount) occupied j)
  have hcell := planeInputOrdinarySignedSparseData_localCell_at
    tables signing input index localI localJ
  dsimp only at hcell
  change numericSkewCell
    (selected.indices[localI.val], selected.indices[localJ.val])
    ((planeInputOrdinarySignedSparseDataProgram
      tables signing).run input).2.1 = _
  rw [hcell, hrecords]
  simpa only [localI, localJ, Fin.val_cast] using
    ordinaryLocalBorderedBlock_forcedAuxCell
      chart occupied i j

/-- If a public source block's filtered numeric word is the chart's
occupied word, its official global sparse cells are the chart's
occupied bordered cells. The index-order premise is supplied for
each shore by `ordinaryRawCodeLeft_block_forcedAuxOrder` and its
right counterpart. -/
theorem ordinarySourceRow_filteredCell_eq_chart
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (index : Fin
      (rawCodeOrdinaryNumericPlacedBlocks tables input.val).length)
    {s : SymPlGH.Statement.Signature P.K 2}
    (chart : OrdinaryBorderedMatchgateChart P s)
    (hsize :
      ((rawCodeOrdinaryNumericPlacedBlocks tables input.val).get
        index).indices.length = s.arity + chart.auxiliaryCount)
    (hrecords :
      ((rawCodeOrdinaryNumericPlacedBlocks tables input.val).get
        index).records = ordinaryLocalBorderedBlock chart)
    (keep : ℕ → Bool)
    (occupied : Finset (Fin s.arity))
    (hfiltered :
      (((rawCodeOrdinaryNumericPlacedBlocks tables input.val).get
        index).indices).filter keep =
      List.ofFn (fun chosen : Fin
        (occupied.card + chart.auxiliaryCount) =>
        ((rawCodeOrdinaryNumericPlacedBlocks tables input.val).get
          index).indices.get
            (Fin.cast hsize.symm
              (forcedAuxModeIndex
                (r := chart.auxiliaryCount) occupied chosen))))
    (i j : Fin (occupied.card + chart.auxiliaryCount)) :
    let selected :=
      (rawCodeOrdinaryNumericPlacedBlocks tables input.val).get
        index
    numericSkewCell
      (((selected.indices.filter keep)[i.val]?.getD 0),
       ((selected.indices.filter keep)[j.val]?.getD 0))
      ((planeInputOrdinarySignedSparseDataProgram
        tables signing).run input).2.1 =
      borderedOccupiedQuadratic chart.quadratic chart.linear
        occupied i j := by
  dsimp only
  have hmode (chosen : Fin
      (occupied.card + chart.auxiliaryCount)) :
      ((((rawCodeOrdinaryNumericPlacedBlocks tables input.val).get
        index).indices.filter keep)[chosen.val]?.getD 0) =
        ((rawCodeOrdinaryNumericPlacedBlocks tables input.val).get
          index).indices.get
            (Fin.cast hsize.symm
              (forcedAuxModeIndex
                (r := chart.auxiliaryCount) occupied chosen)) := by
    rw [hfiltered]
    simp [chosen.isLt]
  rw [hmode i, hmode j]
  exact ordinarySourceRow_forcedAuxCell_eq_chart
    tables signing input index chart hsize hrecords occupied i j

end SymPlGH.Bridge.Gaussian
