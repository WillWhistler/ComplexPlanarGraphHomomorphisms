module

public import SymPlGH.Problem.Measured.MeasuredThetaCyclicOrder
public import SymPlGH.Source.CyclicPortShift
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.List.Rotate

/-!
# Recover the oriented rotation from all cyclic triples

Cut both rows at the same original label. Every pair of later
labels is then ordered by its cyclic triple with that label.
-/

@[expose] public section

namespace SymPlGH.Source

open PlanarHom.CirclePoleChart

private theorem sorted_triples {n : ℕ} (h : Fin n → ℝ) (sorted : StrictMono h) (a b c : Fin n) :
    CyclicHeightOrder (h a) (h b) (h c) ↔ CyclicPortBetween a c b := by
  unfold CyclicHeightOrder CyclicPortBetween
  simp only [sorted.lt_iff_lt,Fin.lt_def]
  omega

/-- Orienting all labelled triples alike forces the two printed
lists to differ by a change of the cut of their common physical rim. -/
theorem ofFn_isRotated_of_cyclicTriples {J : Type*} {n : ℕ}
    (left right : Fin n ≃ J) (x y : J → ℝ)
    (leftOrder : StrictMono (x ∘ left)) (rightOrder : StrictMono (y ∘ right))
    (same : ∀ a b c : J, CyclicHeightOrder (x a) (x b) (x c) ↔ CyclicHeightOrder (y a) (y b) (y c)) :
    List.ofFn left ~r List.ofFn right := by
  by_cases no_port : n = 0
  · subst n
    simp only [List.ofFn_zero]
    exact List.IsRotated.refl _
  have live : 0 < n := Nat.pos_of_ne_zero no_port
  let first : Fin n := ⟨0,live⟩
  let f := right.trans left.symm
  let start := f first
  let shift := cyclicPortShift start
  let g := f.trans shift
  have fRead (i : Fin n) : left (f i) = right i := left.apply_symm_apply _
  have agree (i j k : Fin n) : CyclicPortBetween (g i) (g k) (g j) ↔ CyclicPortBetween i k j := by
    change CyclicPortBetween (shift (f i)) (shift (f k)) (shift (f j)) ↔ _
    rw [cyclicPortBetween_shift_iff]
    refine (sorted_triples (x ∘ left) leftOrder _ _ _).symm.trans ?_
    simp only [Function.comp_apply,fRead]
    exact (same (right i) (right j) (right k)).trans (sorted_triples (y ∘ right) rightOrder _ _ _)
  have atFirst : g first = first := by
    apply Fin.ext
    change (cyclicPortShift start start).val = 0
    rw [cyclicPortShift_val,ite_eq_left le_rfl,Nat.sub_self]
  have after (i : Fin n) (late : i ≠ first) : 0 < (g i).val := by
    by_contra! firstI
    exact late (g.injective ((Fin.ext (Nat.eq_zero_of_le_zero firstI)).trans atFirst.symm))
  have compare (i j : Fin n) (interior : 0 < i.val) :
      CyclicPortBetween first j i ↔ i < j := by
    change ((0 < j.val ∧ 0 < i.val ∧ i.val < j.val) ∨ (j.val < 0 ∧ (0 < i.val ∨ i.val < j.val))) ↔ _
    change _ ↔ i.val < j.val
    omega
  have gOrder : StrictMono g := by
    intro i j earlier
    have jOff : j ≠ first := by
      intro atZero
      subst j
      exact Nat.not_lt_zero i.val earlier
    by_cases iFirst : i = first
    · rw [iFirst,atFirst]
      exact after j jOff
    · have iPos : 0 < i.val := Nat.pos_of_ne_zero (fun firstI => iFirst (Fin.ext firstI))
      have order := (agree first i j).mpr ((compare i j iPos).mpr earlier)
      rw [atFirst] at order
      exact (compare (g i) (g j) (after i iFirst)).mp order
  have fIndex (i : Fin n) : (f i).val = (start.val+i.val) % n := by
    have eq : (shift.symm i).val = (f i).val := congrArg Fin.val
      ((congrArg shift.symm (gOrder.apply_eq (x := i)).symm).trans (shift.symm_apply_apply _))
    rw [← eq]
    change (if h : i.val < n-start.val then (⟨start.val+i.val,_⟩ : Fin n)
      else ⟨i.val-(n-start.val),_⟩).val = _
    split
    · rw [Nat.mod_eq_of_lt (by omega)]
    · change i.val-(n-start.val) = (start.val+i.val) % n
      have hi := i.isLt
      have hs := start.isLt
      have wrapped : n ≤ start.val+i.val := by omega
      rw [Nat.mod_eq_sub_mod wrapped,Nat.mod_eq_of_lt (by omega)]
      omega
  refine ⟨start.val,?_⟩
  apply List.ext_getElem
  · rw [List.length_rotate,List.length_ofFn,List.length_ofFn]
  · intro i iLeft iRight
    simp only [List.getElem_rotate,List.getElem_ofFn,List.length_ofFn]
    have old : i < n := (List.length_ofFn (f := right)) ▸ iRight
    let k : Fin n := ⟨i,old⟩
    change left ⟨(i+start.val)%n,_⟩ = right k
    rw [← fRead k]
    apply congrArg left
    apply Fin.ext
    change (i+start.val)%n = (f k).val
    exact (congrArg (· % n) (Nat.add_comm i start.val)).trans (fIndex k).symm

end SymPlGH.Source
