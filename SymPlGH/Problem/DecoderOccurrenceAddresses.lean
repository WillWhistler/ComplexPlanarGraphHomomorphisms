module

public import SymPlGH.Problem.Folded.FoldedReceiptOccurrenceSeats

/-!
# Physical addresses of the numbered decoder occurrence rows
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted NativeRailPiece

/-- Every occupied physical corner names its positive word
address and its local position in the original slot order. -/
def DecoderOccurrenceAddresses (rows : OriginalDecoderOccurrences) : Prop :=
  ∀ i j (row : List LabelOccurrence) (cell : LabelOccurrence),
    rows[i]? = some row → row[j]? = some cell → cell.1 = (i,j) ∧ i ≠ 0

/-- For numbered decoder occurrences, the corner addresses of all cells are distinct and none of
    them is the address zero. -/
theorem DecoderOccurrenceAddresses.corners {rows : OriginalDecoderOccurrences}
    (numbered : DecoderOccurrenceAddresses rows) :
    (rows.flatten.map Prod.fst).Nodup ∧ ∀ cell ∈ rows.flatten, cell.1.1 ≠ 0 := by
  refine ⟨?_,?_⟩
  · have expand : rows.flatten.map Prod.fst =
        (List.finRange rows.length).flatMap (fun i => rows[i.val].map Prod.fst) := by
      conv_lhs => rw [← List.ofFn_get rows]
      rw [List.ofFn_eq_map,List.map_flatten,List.flatMap,List.map_map]
      rfl
    rw [expand]
    apply List.nodup_flatMap.mpr
    refine ⟨?_,(List.nodup_finRange _).imp ?_⟩
    · intro i _
      apply List.nodup_iff_eq_of_getElem_eq.mpr
      intro p q hp hq equal
      have withinP : p < rows[i.val].length := by simpa only [List.length_map] using hp
      have withinQ : q < rows[i.val].length := by simpa only [List.length_map] using hq
      have one := (numbered i.val p rows[i.val] rows[i.val][p]
        (List.getElem?_eq_getElem i.isLt) (List.getElem?_eq_getElem withinP)).1
      have two := (numbered i.val q rows[i.val] rows[i.val][q]
        (List.getElem?_eq_getElem i.isLt) (List.getElem?_eq_getElem withinQ)).1
      simp only [List.getElem_map,one,two] at equal
      exact congrArg Prod.snd equal
    · intro i j different
      apply List.disjoint_left.mpr
      intro address first second
      obtain ⟨x,inX,rfl⟩ := List.mem_map.mp first
      obtain ⟨y,inY,equal⟩ := List.mem_map.mp second
      obtain ⟨p,_,readX⟩ := List.mem_iff_getElem.mp inX
      obtain ⟨q,_,readY⟩ := List.mem_iff_getElem.mp inY
      have one := (numbered i.val p rows[i.val] x (List.getElem?_eq_getElem i.isLt)
        ((List.getElem?_eq_getElem _).trans (congrArg some readX))).1
      have two := (numbered j.val q rows[j.val] y (List.getElem?_eq_getElem j.isLt)
        ((List.getElem?_eq_getElem _).trans (congrArg some readY))).1
      exact different (Fin.ext (congrArg Prod.fst (one.symm.trans (equal.symm.trans two))))
  · intro cell present
    obtain ⟨row,stored,printed⟩ := List.mem_flatten.mp present
    obtain ⟨i,_,whereRow⟩ := List.mem_iff_getElem.mp stored
    obtain ⟨j,_,whereCell⟩ := List.mem_iff_getElem.mp printed
    obtain ⟨place,live⟩ := numbered i j row cell
      ((List.getElem?_eq_getElem _).trans (congrArg some whereRow))
      ((List.getElem?_eq_getElem _).trans (congrArg some whereCell))
    exact (congrArg Prod.fst place).symm ▸ live

variable {l r : ℕ} {P : Presentation l r}

open SymPlGH.TwoSorted.NativeSourceOneRoster

variable (decode : Program CheckerboardReplayOpenFoldReceipt (Option (NativeFoldedDecoder.Receipt P))
    checkerboardReplayOpenFoldReceiptBits (optionBitEncoding (NativeFoldedDecoder.receiptBits P)))
  (fallback : NativeFoldedDecoder.Receipt P)

end SymPlGH.Record
