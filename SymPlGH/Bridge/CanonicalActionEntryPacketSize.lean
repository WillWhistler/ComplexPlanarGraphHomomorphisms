module

public import SymPlGH.Bridge.CanonicalPrintedBuilderPacket
public import SymPlGH.Bridge.Presented.PresentedMatrixWordCostBudget

/-!
# Canonical action entries are paid for by the printed packet

Every matrix coefficient used by the physical positive-word step is
an actual cell of the fixed-palette full-grid table in the uniform
source-paid builder packet. Its bit size is therefore at most the
complete packet length. Combining this fact with the presented-field
matrix-word cost theorem removes the arbitrary per-degree entry
height premise from the prefix-size argument.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

private theorem nestedFieldTable_cell_size_le
    {K : Type} (encoding : BitEncoding K)
    (table : List (List K)) (i j : ℕ) (value : K)
    (hcell : (table[i]?).bind (fun row => row[j]?) = some value) :
    encoding.size value ≤
      (listBitEncoding (listBitEncoding encoding)).size table := by
  cases hrow : table[i]? with
  | none => simp [hrow] at hcell
  | some row =>
      simp only [hrow, Option.bind_some] at hcell
      obtain ⟨hi, hrowEq⟩ := List.getElem?_eq_some_iff.mp hrow
      obtain ⟨hj, hvalueEq⟩ := List.getElem?_eq_some_iff.mp hcell
      have hrowMem : row ∈ table := by
        rw [← hrowEq]
        exact List.getElem_mem hi
      have hvalueMem : value ∈ row := by
        rw [← hvalueEq]
        exact List.getElem_mem hj
      exact (elementSize_le_listBitEncodingSize encoding hvalueMem).trans
        (elementSize_le_listBitEncodingSize
          (listBitEncoding encoding) hrowMem)

/-- Every certified canonical action entry occurs literally in the
printed fixed-palette action-table packet, and its encoded length is
bounded by that packet's complete framed word. -/
theorem canonicalActionEntry_size_le_builderPacket
    {d : ℕ} (P : Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (n : ℕ) (a : A)
    (source target : BoundedMonomialExponent (X × X) n) :
    P.bitEncoding.size
      ((canonicalPrintedActionTable P generators n).entries a
        source target) ≤
      (rawBuilderInputPacketEncoding aEncoding P.bitEncoding).size
        ((canonicalPrintedBuilderInputPacketProgram P aEncoding
          generators).run n) := by
  classical
  let grid := (fixedCountVectorGrid
    (Fintype.card (X × X))).run n
  let table := (fixedMatrixActionGridTableProgram P
    (generators a) (canonicalMatrixCoordinates (X := X))).run n
  let packet := (canonicalPrintedBuilderInputPacketProgram P
    aEncoding generators).run n
  have htable : table ∈ packet.2.2 := by
    dsimp only [packet, table]
    rw [canonicalPrintedBuilderInputPacketProgram_run,
      fixedGeneratorActionTablesProgram_run]
    exact List.mem_map.mpr
      ⟨a, canonicalGeneratorOrder_cover a, rfl⟩
  have hcell := fixedMatrixActionGridTableProgram_cell P
    (generators a) (canonicalMatrixCoordinates (X := X))
    n source target
  have hvalue :
      (canonicalPrintedActionTable P generators n).entries a
        source target =
      directBoundedMatrixActionEntry
        (canonicalMatrixCoordinates (X := X)) n
        (generators a) source target := by
    change printedBoundedMatrixActionTable P (generators a)
      (canonicalMatrixCoordinates (X := X)) n source target = _
    rw [printedBoundedMatrixActionTable_eq_direct]
    rfl
  rw [hvalue]
  have hcellSize := nestedFieldTable_cell_size_le
    P.bitEncoding table
      (grid.idxOf (boundedExponentBinaryCoordinates n source))
      (grid.idxOf (boundedExponentBinaryCoordinates n target))
      (directBoundedMatrixActionEntry
        (canonicalMatrixCoordinates (X := X)) n
        (generators a) source target)
      hcell
  have htableSize := elementSize_le_listBitEncodingSize
    (listBitEncoding (listBitEncoding P.bitEncoding)) htable
  have hpacket :
      (listBitEncoding
        (listBitEncoding (listBitEncoding P.bitEncoding))).size
        packet.2.2 ≤
      (rawBuilderInputPacketEncoding aEncoding P.bitEncoding).size
        packet := by
    rw [rawBuilderInputPacketEncoding_size]
    omega
  exact hcellSize.trans (htableSize.trans hpacket)

/-- The entire canonical finite matrix-action palette has its
matrix-word cost bounded by the changing printed packet's encoded
length and the polynomial number of bounded features. -/
theorem canonicalActionMatrixWordCost_le_builderPacket
    {d : ℕ} (P : Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (n : ℕ) :
    let I := BoundedMonomialExponent (X × X) n
    let matrices : A → Matrix I I P.K :=
      fun a => (canonicalPrintedActionTable P generators n).entries a
    let packet := (canonicalPrintedBuilderInputPacketProgram P
      aEncoding generators).run n
    P.matrixWordEntryBitCost matrices ≤
      presentedMatrixWordCostBudget P (Fintype.card A)
        (Fintype.card I)
        ((rawBuilderInputPacketEncoding aEncoding P.bitEncoding).size
          packet) := by
  intro I matrices packet
  apply presentedMatrixWordCost_le
  intro a i j
  exact canonicalActionEntry_size_le_builderPacket
    P aEncoding generators n a i j

end SymPlGH.Bridge
