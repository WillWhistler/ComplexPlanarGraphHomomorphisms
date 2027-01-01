module

public import SymPlGH.Diagram.OrderedGadgetHorizontal
public import SymPlGH.Diagram.OrderedGadgetAdjacentPairPlanarity
public import SymPlGH.Diagram.OrderedGadgetBinary
public import SymPlGH.Diagram.OrderedGadgetCoefficientClosure
public import SymPlGH.Encoding.FinRemoval
public import SymPlGH.Encoding.IndexRemovalCorrectness

/-!
# Partial trace of the last operator wire

An operator gadget has ordered ports `columns, reversed rows`. Its last
column and row ports are adjacent at the middle of this boundary. Closing
that pair gives an operator of one smaller width. The typed operation is
planar on componentwise outer-plane gadgets, decreases structural size,
and has the usual finite-sum matrix value, including width zero and an
empty domain.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

universe u
variable {R : Type u} {d : ℕ}

open SymPlGH.Encoding.FinRemoval
open SymPlGH.Encoding.IndexRemoval
open SymPlGH.Diagram.HalfEdge

/-- The last column port of a width-`width + 1` operator. -/
def traceLastColumnPort (width : ℕ) :
    Fin ((width + 1) + (width + 1)) :=
  ⟨width, by omega⟩

/-- The matching last row port, adjacent in physical boundary order. -/
def traceLastRowPort (width : ℕ) :
    Fin ((width + 1) + (width + 1)) :=
  ⟨width + 1, by omega⟩

/-- The two ports of the last wire are distinct, including width zero. -/
theorem traceLastColumnPort_ne_rowPort (width : ℕ) :
    traceLastColumnPort width ≠ traceLastRowPort width := by
  intro h
  have hv := congrArg Fin.val h
  simp [traceLastColumnPort, traceLastRowPort] at hv

/-- Contract the last column and row wire of an operator gadget. -/
def partialTraceLast {width : ℕ}
    (gadget : OrderedGadget R d ((width + 1) + (width + 1))) :
    OrderedGadget R d (width + width) :=
  (gadget.closePair (traceLastColumnPort width)
    (traceLastRowPort width)
    (traceLastColumnPort_ne_rowPort width)).castPortCount (by omega)

/-- Closing this adjacent middle pair preserves componentwise outer-planarity. -/
theorem partialTraceLast_planar {width : ℕ}
    (gadget : OrderedGadget R d ((width + 1) + (width + 1)))
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    gadget.partialTraceLast.IsComponentwiseOuterPlane := by
  cases width with
  | zero =>
      unfold partialTraceLast
      apply castPortCount_isComponentwiseOuterPlane
      change (gadget.closePair 0 1 (by decide)).IsComponentwiseOuterPlane
      exact gadget.closePair_binary_isComponentwiseOuterPlane hplanar
  | succ width =>
      let first := traceLastColumnPort (width + 1)
      let second := traceLastRowPort (width + 1)
      let third : Fin (((width + 1) + 1) + ((width + 1) + 1)) :=
        ⟨width, by omega⟩
      have hfirstSecond : first ≠ second :=
        traceLastColumnPort_ne_rowPort (width + 1)
      have hthirdFirst : third ≠ first := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [first, third, traceLastColumnPort] at hv
        omega
      have hthirdSecond : third ≠ second := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [second, third, traceLastRowPort] at hv
        omega
      have hfirstNonzero : first ≠ 0 := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [first, traceLastColumnPort] at hv
        omega
      have hsecondNonzero : second ≠ 0 := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [second, traceLastRowPort] at hv
        omega
      have hfirstPred :
          (finRotate (((width + 1) + 1) + ((width + 1) + 1))).symm
            first = third := by
        apply Fin.ext
        rw [coe_finRotate_symm_of_ne_zero hfirstNonzero]
        dsimp [first, third, traceLastColumnPort]
      have hsecondPred :
          (finRotate (((width + 1) + 1) + ((width + 1) + 1))).symm
            second = first := by
        apply Fin.ext
        rw [coe_finRotate_symm_of_ne_zero hsecondNonzero]
        dsimp [first, second, traceLastColumnPort, traceLastRowPort]
      unfold partialTraceLast
      apply castPortCount_isComponentwiseOuterPlane
      exact gadget.closePair_adjacent_isComponentwiseOuterPlane
        first second third hfirstSecond hthirdFirst hthirdSecond
        hfirstPred hsecondPred hplanar

/-- A last-wire trace removes two boundary flags and adds at most one free
circle. The structural item count drops by at least three. -/
theorem itemCount_partialTraceLast_add_three_le {width : ℕ}
    (gadget : OrderedGadget R d ((width + 1) + (width + 1))) :
    gadget.partialTraceLast.itemCount + 3 ≤ gadget.itemCount := by
  simpa only [partialTraceLast, castPortCount_itemCount] using
    gadget.itemCount_closePair_add_three_le
      (traceLastColumnPort width) (traceLastRowPort width)
      (traceLastColumnPort_ne_rowPort width)

/-- Original boundary position of a surviving port after one
adjacent middle-pair trace join. -/
theorem traceLast_survivor_val (width : ℕ)
    (index : Fin (width + width)) :
    (((removeTwoEquivOfDistinct
      (traceLastColumnPort width) (traceLastRowPort width)
      (traceLastColumnPort_ne_rowPort width)).symm
        (Fin.cast (by omega) index)).val.val) =
      if index.val < width then index.val else index.val + 2 := by
  let old : Fin ((width + 1) + (width + 1)) :=
    ⟨if index.val < width then index.val else index.val + 2, by
      split_ifs <;> omega⟩
  have hfirst : old ≠ traceLastColumnPort width := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp [old, traceLastColumnPort] at hv
    split_ifs at hv <;> omega
  have hsecond : old ≠ traceLastRowPort width := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp [old, traceLastRowPort] at hv
    split_ifs at hv <;> omega
  let equiv := removeTwoEquivOfDistinct
    (traceLastColumnPort width) (traceLastRowPort width)
    (traceLastColumnPort_ne_rowPort width)
  have hcompress : equiv ⟨old, hfirst, hsecond⟩ =
      Fin.cast (by omega) index := by
    apply Fin.ext
    rw [removeTwoEquivOfDistinct_val]
    change compressTwo width (width + 1) old.val = index.val
    dsimp [old, compressTwo, removedBelow]
    split_ifs <;> omega
  have hexpand := equiv.symm_apply_apply ⟨old, hfirst, hsecond⟩
  rw [hcompress] at hexpand
  have hv := congrArg (fun x => x.val.val) hexpand
  simpa [equiv, old] using hv

private theorem operatorAssignment_snoc_first (width : ℕ)
    (row column : Fin width → Domain d) (value : Domain d) :
    operatorAssignment (width + 1) (Fin.snoc row value)
      (Fin.snoc column value) (traceLastColumnPort width) = value := by
  have hport : traceLastColumnPort width =
      Fin.castAdd (width + 1) (Fin.last width) := by
    apply Fin.ext
    rfl
  rw [hport, operatorAssignment_column, Fin.snoc_last]

private theorem operatorAssignment_snoc_second (width : ℕ)
    (row column : Fin width → Domain d) (value : Domain d) :
    operatorAssignment (width + 1) (Fin.snoc row value)
      (Fin.snoc column value) (traceLastRowPort width) = value := by
  have hport : traceLastRowPort width =
      Fin.natAdd (width + 1) (Fin.revPerm (Fin.last width)) := by
    apply Fin.ext
    simp [traceLastRowPort, Fin.revPerm]
  rw [hport, operatorAssignment_row, Fin.snoc_last]

private theorem operatorAssignment_snoc_survivor (width : ℕ)
    (row column : Fin width → Domain d) (value : Domain d)
    (index : Fin (width + width)) :
    operatorAssignment (width + 1) (Fin.snoc row value)
        (Fin.snoc column value)
        ((removeTwoEquivOfDistinct
          (traceLastColumnPort width) (traceLastRowPort width)
          (traceLastColumnPort_ne_rowPort width)).symm
          (Fin.cast (by omega) index)).val =
      operatorAssignment width row column index := by
  have hval := traceLast_survivor_val width index
  by_cases hcolumn : index.val < width
  · let i : Fin width := ⟨index.val, hcolumn⟩
    have hnew : index = Fin.castAdd width i := Fin.ext rfl
    have hold :
        ((removeTwoEquivOfDistinct
          (traceLastColumnPort width) (traceLastRowPort width)
          (traceLastColumnPort_ne_rowPort width)).symm
          (Fin.cast (by omega) index)).val =
          Fin.castAdd (width + 1) (Fin.castSucc i) := by
      apply Fin.ext
      rw [hval]
      simp [hcolumn, i]
    rw [hold, hnew, operatorAssignment_column,
      operatorAssignment_column, Fin.snoc_castSucc]
  · let j : Fin width := ⟨index.val - width, by omega⟩
    let i : Fin width := Fin.revPerm j
    have hnew : index = Fin.natAdd width (Fin.revPerm i) := by
      apply Fin.ext
      simp [i, j]
      omega
    have hold :
        ((removeTwoEquivOfDistinct
          (traceLastColumnPort width) (traceLastRowPort width)
          (traceLastColumnPort_ne_rowPort width)).symm
          (Fin.cast (by omega) index)).val =
          Fin.natAdd (width + 1) (Fin.revPerm (Fin.castSucc i)) := by
      apply Fin.ext
      rw [hval]
      simp only [ite_eq_right hcolumn]
      have hi : i.val < width := i.isLt
      simp only [Fin.val_natAdd]
      have hrev : (Fin.revPerm (Fin.castSucc i)).val =
          (Fin.revPerm i).val + 1 := by
        simp [Fin.revPerm, Fin.val_rev]
        omega
      have hnewVal := congrArg Fin.val hnew
      simp only [Fin.val_natAdd] at hnewVal
      omega
    rw [hold, hnew, operatorAssignment_row,
      operatorAssignment_row, Fin.snoc_castSucc]

private theorem operatorAssignment_snoc_extend (width : ℕ)
    (row column : Fin width → Domain d) (value : Domain d) :
    extendBoundaryAssignment
        (traceLastColumnPort width) (traceLastRowPort width)
        ((operatorAssignment width row column ∘
          Fin.cast (by omega :
            ((width + 1) + (width + 1)) - 2 = width + width)) ∘
          removeTwoEquivOfDistinct
            (traceLastColumnPort width) (traceLastRowPort width)
            (traceLastColumnPort_ne_rowPort width)) value =
      operatorAssignment (width + 1)
        (Fin.snoc row value) (Fin.snoc column value) := by
  funext old
  by_cases hfirst : old = traceLastColumnPort width
  · subst old
    simp [operatorAssignment_snoc_first]
  by_cases hsecond : old = traceLastRowPort width
  · subst old
    simp [operatorAssignment_snoc_second]
  let survivor : {old : Fin ((width + 1) + (width + 1)) //
      old ≠ traceLastColumnPort width ∧
      old ≠ traceLastRowPort width} := ⟨old, hfirst, hsecond⟩
  rw [show old = survivor.val from rfl,
    extendBoundaryAssignment_surviving]
  let index : Fin (width + width) :=
    Fin.cast (by omega :
      ((width + 1) + (width + 1)) - 2 = width + width)
      (removeTwoEquivOfDistinct
        (traceLastColumnPort width) (traceLastRowPort width)
        (traceLastColumnPort_ne_rowPort width) survivor)
  have hrestored :
      ((removeTwoEquivOfDistinct
        (traceLastColumnPort width) (traceLastRowPort width)
        (traceLastColumnPort_ne_rowPort width)).symm
        (Fin.cast (by omega) index)).val = old := by
    have hcast : Fin.cast (by omega : width + width =
          ((width + 1) + (width + 1)) - 2) index =
        removeTwoEquivOfDistinct
          (traceLastColumnPort width) (traceLastRowPort width)
          (traceLastColumnPort_ne_rowPort width) survivor := by
      apply Fin.ext
      rfl
    rw [hcast, Equiv.symm_apply_apply]
  have hformula := operatorAssignment_snoc_survivor
    width row column value index
  rw [hrestored] at hformula
  exact hformula.symm

/-- Closing the two adjacent middle ports of an operator sums its diagonal
entry on the last input and output wire. -/
theorem operatorMatrix_partialTraceLast [CommSemiring R] {width : ℕ}
    (gadget : OrderedGadget R d ((width + 1) + (width + 1)))
    (row column : Fin width → Domain d) :
    gadget.partialTraceLast.operatorMatrix row column =
      ∑ value : Domain d,
        gadget.operatorMatrix
          (Fin.snoc row value) (Fin.snoc column value) := by
  rw [operatorMatrix_apply]
  unfold partialTraceLast
  rw [evaluate_castPortCount, evaluate_closePair]
  unfold contractBoundaryPair
  apply Finset.sum_congr rfl
  intro value _
  rw [operatorMatrix_apply]
  congr 1
  exact operatorAssignment_snoc_extend width row column value

end SymPlGH.Diagram.OrderedGadget
