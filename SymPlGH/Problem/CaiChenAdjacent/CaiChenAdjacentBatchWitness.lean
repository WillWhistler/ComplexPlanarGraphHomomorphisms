module

public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentWitnessRowsProgram

/-!
# Coherent full witnesses within one adjacent-swap group

A group-value printer and a full-row printer share the same bounded
projected closure. This module proves that each printed group value
has a complete swapped witness in the corresponding batch. Its
earlier prefix is the selected anchor's swapped prefix, so any two
values in one batch have common-prefix frame witnesses.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- Every value in a unary adjacent group has a printed full witness
with the anchor's earlier prefix. -/
theorem adjacentUnaryGroup_has_coherent_witness
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (left right : Fin n)
    (hnext : right.val = left.val + 1)
    (anchor : Fin n → Fin d)
    (candidate : Fin d)
    (hgroup : candidate ∈
      (adjacentUnaryGroupProgram d default
        operation).run
          ((markers, rows),
            (left.val, List.ofFn anchor))) :
    ∃ witness : Fin n → Fin d,
      List.ofFn witness ∈
        (adjacentUnaryWitnessRowsProgram d default
          operation).run
            ((markers, rows),
              (left.val, List.ofFn anchor)) ∧
      witness left = candidate ∧
      SwappedRelation relation left right witness ∧
      ∀ earlier : Fin n, earlier < left →
        witness earlier =
          (swapTuple left right anchor) earlier := by
  obtain ⟨oldRow, hOldRow, hcell⟩ :=
    (adjacentUnaryGroup_mem_iff_oldWitnessRow
      d default operation markers rows left.val
      (List.ofFn anchor) candidate).mp hgroup
  let output := numericSwapList default oldRow
    left.val right.val
  have hOutput : output ∈
      (adjacentUnaryWitnessRowsProgram d default
        operation).run
          ((markers, rows),
            (left.val, List.ofFn anchor)) := by
    rw [adjacentUnaryWitnessRowsProgram_run]
    simpa only [← hnext] using
      (adjacentSwapRowsProgram_mem_iff
      d default _ left.val right.val output).2
        ⟨oldRow, hOldRow, rfl⟩
  obtain ⟨witness, hrow, hpin⟩ :=
    adjacentUnaryWitnessRowsProgram_sound_pinned
      default operation hmalTsev relation
      hpreserves markers hlen rows hrows hframe
      left right hnext anchor output hOutput
  have hOldLength : oldRow.length = n := by
    have hlength := congrArg List.length hrow
    simpa [output, numericSwapList] using hlength
  have hvalue : witness left = candidate := by
    have hcellOutput := numericSwapList_cell_left
      default oldRow hOldLength left right
    have hcellWitness :
        (List.ofFn witness)[left.val]? =
          some candidate := by
      rw [← hrow]
      exact hcellOutput.trans (by
        simpa [hnext] using hcell)
    simpa using hcellWitness
  have hsource : SwappedRelation relation
      left right witness := hpin.1
  have hprefix : ∀ earlier : Fin n,
      earlier < left →
        witness earlier =
          (swapTuple left right anchor) earlier := by
    intro earlier hearier
    have hfixed := hpin.2 earlier
      (Fin.lt_def.mp hearier)
    simpa [swapTuple_before_left left right
      hnext witness earlier hearier,
      swapTuple_before_left left right
        hnext anchor earlier hearier] using hfixed
  exact ⟨witness, by simpa only [← hrow]
    using hOutput, hvalue, hsource,
      hprefix⟩

/-- Each value in the binary affected group has a full printed
swapped witness. The physical filter fixes the new left colour to
the anchor's old right colour, extending prefix coherence through
the new second affected level. -/
theorem adjacentBinaryGroup_has_coherent_witness
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (left right : Fin n)
    (hnext : right.val = left.val + 1)
    (anchor : Fin n → Fin d)
    (candidate : Fin d)
    (hgroup : candidate ∈
      (adjacentBinaryGroupProgram d default
        operation).run
          ((markers, rows),
            (left.val, List.ofFn anchor))) :
    ∃ witness : Fin n → Fin d,
      List.ofFn witness ∈
        (adjacentBinaryWitnessRowsProgram d default
          operation).run
            ((markers, rows),
              (left.val, List.ofFn anchor)) ∧
      witness right = candidate ∧
      SwappedRelation relation left right witness ∧
      ∀ earlier : Fin n, earlier < right →
        witness earlier =
          (swapTuple left right anchor) earlier := by
  obtain ⟨oldRow, hOldRow, hcell⟩ :=
    (adjacentBinaryGroup_mem_iff_oldWitnessRow
      d default operation markers rows left.val
      (List.ofFn anchor) candidate).mp hgroup
  let output := numericSwapList default oldRow
    left.val right.val
  have hOutput : output ∈
      (adjacentBinaryWitnessRowsProgram d default
        operation).run
          ((markers, rows),
            (left.val, List.ofFn anchor)) := by
    rw [adjacentBinaryWitnessRowsProgram_run]
    simpa only [← hnext] using
      (adjacentSwapRowsProgram_mem_iff
        d default _ left.val right.val output).2
          ⟨oldRow, hOldRow, rfl⟩
  obtain ⟨witness, hrow, hpin⟩ :=
    adjacentBinaryWitnessRowsProgram_sound_pinned
      default operation hmalTsev relation
      hpreserves markers hlen rows hrows hframe
      left right hnext anchor output hOutput
  have hOldLength : oldRow.length = n := by
    have hlength := congrArg List.length hrow
    simpa [output, numericSwapList] using hlength
  have hvalue : witness right = candidate := by
    have hcellOutput := numericSwapList_cell_right
      default oldRow hOldLength left right
    have hcellWitness :
        (List.ofFn witness)[right.val]? =
          some candidate := by
      rw [← hrow]
      exact hcellOutput.trans hcell
    simpa using hcellWitness
  have hfixedOld : oldRow[right.val]? =
      some (anchor right) := by
    have hFiltered : oldRow ∈
        malTsevFilterProjectedWitnesses default
          [right.val]
          [[(List.ofFn anchor)[right.val]?.getD
            default]]
          ((malTsevProjectedWitnessBoundedProgram
            d 2 default operation).run
              ([left.val, right.val],
                (adjacentPinnedFrameRowsProgram d
                  default operation).run
                    ((markers, rows),
                      (left.val, List.ofFn anchor)))) := by
      simpa only [adjacentBinaryOldWitnessRowsProgram_run,
        malTsevFilterProjectedWitnessesProgram_run,
        hnext] using hOldRow
    have hKey := (List.mem_filter.mp hFiltered).2
    simp only [decide_eq_true_eq,
      malTsevProjectedKey, List.map_singleton,
      List.mem_singleton] at hKey
    have hOldRight : right.val < oldRow.length := by
      omega
    simpa [List.getElem?_eq_getElem hOldRight]
      using hKey
  have hleftValue : witness left = anchor right := by
    have hcellOutput := numericSwapList_cell_left
      default oldRow hOldLength left right
    have hcellWitness :
        (List.ofFn witness)[left.val]? =
          some (anchor right) := by
      rw [← hrow]
      exact hcellOutput.trans hfixedOld
    simpa using hcellWitness
  have hsource : SwappedRelation relation
      left right witness := hpin.1
  have hprefix : ∀ earlier : Fin n,
      earlier < right →
        witness earlier =
          (swapTuple left right anchor) earlier := by
    intro earlier hearier
    rcases before_right_eq_before_left_or_left
        left right earlier hnext hearier with
      hbefore | heq
    · have hfixed := hpin.2 earlier
        (Fin.lt_def.mp hbefore)
      simpa [swapTuple_before_left left right
        hnext witness earlier hbefore,
        swapTuple_before_left left right
          hnext anchor earlier hbefore] using hfixed
    · subst earlier
      simpa using hleftValue
  exact ⟨witness, by simpa only [← hrow]
    using hOutput, hvalue, hsource,
      hprefix⟩

/-- A unary batch supplies a common-prefix frame pair for any two
values of its exact co-prefix group. -/
theorem adjacentUnaryGroup_has_frame_pair
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (left right : Fin n)
    (hnext : right.val = left.val + 1)
    (anchor : Fin n → Fin d)
    (first second : Fin d)
    (hfirst : first ∈
      (adjacentUnaryGroupProgram d default
        operation).run
          ((markers, rows),
            (left.val, List.ofFn anchor)))
    (hsecond : second ∈
      (adjacentUnaryGroupProgram d default
        operation).run
          ((markers, rows),
            (left.val, List.ofFn anchor))) :
    ∃ witnessFirst witnessSecond : Fin n → Fin d,
      List.ofFn witnessFirst ∈
        (adjacentUnaryWitnessRowsProgram d default
          operation).run
            ((markers, rows),
              (left.val, List.ofFn anchor)) ∧
      List.ofFn witnessSecond ∈
        (adjacentUnaryWitnessRowsProgram d default
          operation).run
            ((markers, rows),
              (left.val, List.ofFn anchor)) ∧
      witnessFirst left = first ∧
      witnessSecond left = second ∧
      ∀ earlier : Fin n, earlier < left →
        witnessFirst earlier = witnessSecond earlier := by
  obtain ⟨witnessFirst, hrowFirst,
    hvalueFirst, _, hprefixFirst⟩ :=
    adjacentUnaryGroup_has_coherent_witness
      default operation hmalTsev relation
      hpreserves markers hlen rows hrows hframe
      left right hnext anchor first hfirst
  obtain ⟨witnessSecond, hrowSecond,
    hvalueSecond, _, hprefixSecond⟩ :=
    adjacentUnaryGroup_has_coherent_witness
      default operation hmalTsev relation
      hpreserves markers hlen rows hrows hframe
      left right hnext anchor second hsecond
  exact ⟨witnessFirst, witnessSecond,
    hrowFirst, hrowSecond, hvalueFirst,
    hvalueSecond, by
      intro earlier hearier
      exact (hprefixFirst earlier hearier).trans
        (hprefixSecond earlier hearier).symm⟩

/-- The same pair property holds at the new second affected level;
the old-right filter provides the extra common coordinate. -/
theorem adjacentBinaryGroup_has_frame_pair
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (left right : Fin n)
    (hnext : right.val = left.val + 1)
    (anchor : Fin n → Fin d)
    (first second : Fin d)
    (hfirst : first ∈
      (adjacentBinaryGroupProgram d default
        operation).run
          ((markers, rows),
            (left.val, List.ofFn anchor)))
    (hsecond : second ∈
      (adjacentBinaryGroupProgram d default
        operation).run
          ((markers, rows),
            (left.val, List.ofFn anchor))) :
    ∃ witnessFirst witnessSecond : Fin n → Fin d,
      List.ofFn witnessFirst ∈
        (adjacentBinaryWitnessRowsProgram d default
          operation).run
            ((markers, rows),
              (left.val, List.ofFn anchor)) ∧
      List.ofFn witnessSecond ∈
        (adjacentBinaryWitnessRowsProgram d default
          operation).run
            ((markers, rows),
              (left.val, List.ofFn anchor)) ∧
      witnessFirst right = first ∧
      witnessSecond right = second ∧
      ∀ earlier : Fin n, earlier < right →
        witnessFirst earlier = witnessSecond earlier := by
  obtain ⟨witnessFirst, hrowFirst,
    hvalueFirst, _, hprefixFirst⟩ :=
    adjacentBinaryGroup_has_coherent_witness
      default operation hmalTsev relation
      hpreserves markers hlen rows hrows hframe
      left right hnext anchor first hfirst
  obtain ⟨witnessSecond, hrowSecond,
    hvalueSecond, _, hprefixSecond⟩ :=
    adjacentBinaryGroup_has_coherent_witness
      default operation hmalTsev relation
      hpreserves markers hlen rows hrows hframe
      left right hnext anchor second hsecond
  exact ⟨witnessFirst, witnessSecond,
    hrowFirst, hrowSecond, hvalueFirst,
    hvalueSecond, by
      intro earlier hearier
      exact (hprefixFirst earlier hearier).trans
        (hprefixSecond earlier hearier).symm⟩

end SymPlGH.Problem.CaiChen
