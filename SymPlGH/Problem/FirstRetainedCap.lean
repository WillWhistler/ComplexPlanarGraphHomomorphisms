module

public import SymPlGH.Problem.AlignMeasuredCapRows
public import SymPlGH.Source.CyclicPortShift
public import Mathlib.Data.List.Rotate

/-!
# Use the original gap just before a chosen retained cap

Reanchor the measured cap row at one specified cap while
retaining its original cyclic orientation and cap directions.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.NumberedRimCapMeasure

open Set unitInterval CirclePoleChart RibbonDrawing SymPlGH.Source

variable {J : Type*} [Finite J] {H : Plane ≃ₜ Plane} {cap : J → C(I,Plane)}

/-- Number the same placed cap row with the chosen cap first.
Only a cyclic change of the cut is needed. -/
theorem exists_recut_first_ordered (row : NumberedRimCapMeasure H cap) (chosen : J) :
    ∃ R : NumberedRimCapMeasure H cap,
      (List.ofFn R.label).head? = some chosen ∧ R.reverseCap = row.reverseCap ∧
      List.ofFn R.label = (List.ofFn row.label).rotate (row.label.symm chosen).val := by
  let _ : Nonempty J := ⟨chosen⟩
  let n := Nat.card J
  let first : Fin n := ⟨0,Nat.card_pos⟩
  let pivot := row.label.symm chosen
  let shift := cyclicPortShift pivot
  let rename : J ≃ J := (row.label.symm.trans shift.symm).trans row.label
  let label := row.label.trans rename
  let relabeled := cap ∘ rename.symm
  have read (i : Fin n) : rename.symm (label i) = row.label i :=
    rename.symm_apply_apply _
  let source : NumberedRimCapMeasure H relabeled :=
    { base := row.base
      label := label
      reverseCap := row.reverseCap ∘ rename.symm
      first := row.first
      last := row.last
      centre := row.centre
      firstInside := row.firstInside
      lastInside := row.lastInside
      separated := row.separated
      centreBetween := row.centreBetween
      firstRead := fun i => by simpa only [relabeled,Function.comp_apply,read] using row.firstRead i
      lastRead := fun i => by simpa only [relabeled,Function.comp_apply,read] using row.lastRead i
      centreRead := fun i => by simpa only [relabeled,Function.comp_apply,read] using row.centreRead i
      rangeRead := fun i => by simpa only [relabeled,Function.comp_apply,read] using row.rangeRead i }
  have indexRead (a : J) : label.symm a = shift (row.label.symm a) := by
    change row.label.symm (row.label (shift (row.label.symm a))) = _
    rw [Equiv.symm_apply_apply]
  have centreRead (a : J) : source.labelCentre a = row.centre (shift (row.label.symm a)) :=
    congrArg row.centre (indexRead a)
  have cyc (i j k : Fin n) :
      CyclicHeightOrder (row.centre i) (row.centre j) (row.centre k) ↔ CyclicPortBetween i k j := by
    have order : StrictMono (fun i => (row.centre i : ℝ)) := row.centres_ordered
    unfold CyclicHeightOrder CyclicPortBetween
    simp only [order.lt_iff_lt,Fin.lt_def]
    omega
  have same (a b c : J) :
      CyclicHeightOrder (source.labelCentre a) (source.labelCentre b) (source.labelCentre c) ↔
      CyclicHeightOrder (row.labelCentre a) (row.labelCentre b) (row.labelCentre c) := by
    rw [centreRead,centreRead,centreRead,labelCentre,labelCentre,labelCentre,cyc,cyc]
    exact cyclicPortBetween_shift_iff pivot _ _ _
  obtain ⟨R,labels,orientation⟩ := exists_alignedRimCapMeasure source row same
  have atFirst : label first = chosen := by
    have start : shift pivot = first := by
      apply Fin.ext
      rw [cyclicPortShift_val,ite_eq_left le_rfl,Nat.sub_self]
    have previous : shift.symm first = pivot :=
      (congrArg shift.symm start.symm).trans (shift.symm_apply_apply _)
    change row.label (shift.symm (row.label.symm (row.label first))) = chosen
    rw [Equiv.symm_apply_apply,previous]
    exact row.label.apply_symm_apply chosen
  refine ⟨R,?_,orientation,?_⟩
  · rw [labels]
    change (List.ofFn label).head? = some chosen
    have nonempty : 0 < (List.ofFn label).length := by simp
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem nonempty,List.getElem_ofFn]
    exact congrArg some atFirst
  · rw [labels]
    apply List.ext_getElem
    · simp
    · intro k left right
      have rank (i : Fin n) : (shift.symm i).val = (i.val+pivot.val) % n := by
        have iBound := i.isLt
        have pBound := pivot.isLt
        change (if h : i.val < n - pivot.val then (⟨pivot.val+i.val,by omega⟩ : Fin n)
          else ⟨i.val-(n-pivot.val),by omega⟩).val = (i.val+pivot.val) % n
        split
        · change pivot.val+i.val = (i.val+pivot.val) % n
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        · change i.val-(n-pivot.val) = (i.val+pivot.val) % n
          rw [Nat.mod_eq_sub_mod (by omega : n ≤ i.val+pivot.val),Nat.mod_eq_of_lt (by omega)]
          omega
      simp only [List.getElem_ofFn,List.getElem_rotate,List.length_ofFn]
      change row.label (shift.symm (row.label.symm (row.label ⟨k,_⟩))) = row.label ⟨_,_⟩
      rw [Equiv.symm_apply_apply]
      exact congrArg row.label (Fin.ext (rank ⟨k,_⟩))

end PlanarHom.MultiGraph.NumberedRimCapMeasure
