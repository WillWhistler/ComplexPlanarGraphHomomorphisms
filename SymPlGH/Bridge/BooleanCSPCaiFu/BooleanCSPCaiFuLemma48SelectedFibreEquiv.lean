module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma48SignedChartReadout

@[expose] public section

noncomputable section

/-!
# Literal selected-port fibre equivalence

The tail word in the physical readout is equivalent to an original
source word with the selected original port fixed. This removes the
cyclic-cut parametrization from later chart sums.
-/

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget
  SymPlGH.Core.CaiFu
open scoped BigOperators

variable {K : Type} [Field K]

private theorem selectedFibre_rotate_width
    (width : ℕ) (port : Fin width) :
    ((finRotate width)^[width]) port = port := by
  cases width with
  | zero => exact port.elim0
  | succ n =>
      have hinst : NeZero (n + 1) := ⟨by omega⟩
      have h := @rotateAssignmentN_apply (n + 1) (n + 1) hinst
        (n + 1) (fun i : Fin (n + 1) => i) port
      rw [rotateAssignmentN_eq_iterate] at h
      simp only [Function.comp_apply] at h
      have hzero : Fin.ofNat (n + 1) (n + 1) = 0 := by
        apply Fin.ext
        simp
      rw [hzero, add_zero] at h
      exact h

theorem selectedFibre_rotate_back
    (n : ℕ) (slot : Fin (n + 1))
    (word : Fin (n + 1) → Fin 2) :
    rotateAssignmentN slot.val
      (rotateAssignmentN ((n + 1) - slot.val) word) = word := by
  funext port
  rw [rotateAssignmentN_eq_iterate, rotateAssignmentN_eq_iterate]
  simp only [Function.comp_apply]
  congr 1
  rw [← Function.iterate_add_apply]
  have hsum : (n + 1) - slot.val + slot.val = n + 1 := by omega
  rw [hsum]
  exact selectedFibre_rotate_width (n + 1) port

theorem selectedFibre_rotate_forward
    (n : ℕ) (slot : Fin (n + 1))
    (word : Fin (n + 1) → Fin 2) :
    rotateAssignmentN ((n + 1) - slot.val)
      (rotateAssignmentN slot.val word) = word := by
  funext port
  rw [rotateAssignmentN_eq_iterate, rotateAssignmentN_eq_iterate]
  simp only [Function.comp_apply]
  congr 1
  rw [← Function.iterate_add_apply]
  have hsum : slot.val + ((n + 1) - slot.val) = n + 1 := by omega
  rw [hsum]
  exact selectedFibre_rotate_width (n + 1) port

theorem selectedFibre_rotate_first
    (n : ℕ) (slot : Fin (n + 1))
    (word : Fin (n + 1) → Fin 2) :
    rotateAssignmentN slot.val word 0 = word slot := by
  have hinst : NeZero (n + 1) := ⟨by omega⟩
  rw [@rotateAssignmentN_apply 2 (n + 1) hinst slot.val word 0]
  congr 1
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_zero, Fin.val_ofNat]
  simp [Nat.mod_eq_of_lt slot.isLt]

/-- Every physical tail word is exactly one original full word whose
selected original coordinate is `x`, and every such full word occurs
once. The inverse reads the tail after the inverse cyclic cut. -/
noncomputable def caiFuSelectedRightFibreEquiv
    (n : ℕ) (slot : Fin (n + 1)) (x : Fin 2) :
    (Fin n → Fin 2) ≃
      {word : Fin (n + 1) → Fin 2 // word slot = x} where
  toFun tail :=
    ⟨caiFuSelectedRightFibreWord n slot x tail,
      caiFuSelectedRightFibreWord_slot n slot x tail⟩
  invFun word := Fin.tail (rotateAssignmentN slot.val word.1)
  left_inv tail := by
    change Fin.tail
      (rotateAssignmentN slot.val
        (caiFuSelectedRightFibreWord n slot x tail)) = tail
    rw [caiFuSelectedRightFibreWord, selectedFibre_rotate_back]
    rfl
  right_inv word := by
    apply Subtype.ext
    change caiFuSelectedRightFibreWord n slot x
      (Fin.tail (rotateAssignmentN slot.val word.1)) = word.1
    unfold caiFuSelectedRightFibreWord
    have hfirst : (rotateAssignmentN slot.val word.1) 0 = x := by
      rw [selectedFibre_rotate_first]
      exact word.2
    have hcons :
        Fin.cons x (Fin.tail (rotateAssignmentN slot.val word.1)) =
          rotateAssignmentN slot.val word.1 := by
      calc
        Fin.cons x (Fin.tail (rotateAssignmentN slot.val word.1)) =
            Fin.cons ((rotateAssignmentN slot.val word.1) 0)
              (Fin.tail (rotateAssignmentN slot.val word.1)) := by
                congr 1
                exact hfirst.symm
        _ = rotateAssignmentN slot.val word.1 := Fin.cons_self_tail _
    rw [hcons, selectedFibre_rotate_forward]

/-- The exact original-word fibre sum equals the tail sum used by
the physical planar readout, without a multiplicity factor. -/
theorem caiFuSelectedRightFibre_sum
    (n : ℕ) (slot : Fin (n + 1)) (x : Fin 2)
    (value : (Fin (n + 1) → Fin 2) → K) :
    (∑ tail : Fin n → Fin 2,
      value (caiFuSelectedRightFibreWord n slot x tail)) =
      ∑ word : {word : Fin (n + 1) → Fin 2 // word slot = x},
        value word.1 := by
  apply Fintype.sum_equiv (caiFuSelectedRightFibreEquiv n slot x)
  intro tail
  rfl

/-- The geometric signed readout written as a literal sum over all
original source words in the chosen coordinate fibre. The subtype
sum has no hidden multiplicity or cyclic-order quotient. -/
theorem caiFuActualSignedEvenVacuumAt_diagonal_fibre
    {palette : Palette K 2}
    (n : ℕ) (slot : Fin (n + 1))
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false))
    (resources : CaiFuActualLowParityResources palette)
    (rightSign : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (caps : ActualEqualityCaps palette)
    (wire : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (wireValue : ∀ a b : Fin 2, wire.sourceValue ![a,b] =
      if a = b then 1 else 0)
    (scale : K)
    (signValue : ∀ a b : Fin 2, rightSign.sourceValue ![a,b] =
      if a = b then (if a = 0 then scale else -scale) else 0)
    (ports : List (Fin (n + 1)))
    (hsource : ∀ word : Fin (n + 1) → Fin 2,
      booleanHammingWeight word % 2 ≠ 0 →
        source.sourceValue word = 0)
    (x y : Fin 2) :
    (caiFuActualSignedEvenVacuumAt n slot source resources rightSign caps
      wire wireValue ports).sourceValue ![x,y] =
      if x = y then
        scale ^ ports.length *
          ∑ word : {word : Fin (n + 1) → Fin 2 // word slot = x},
            (ports.map (fun port =>
              caiFuRightPortSign (word.1 port))).prod *
              source.sourceValue word.1
      else 0 := by
  rw [caiFuActualSignedEvenVacuumAt_diagonal n slot source resources
    rightSign caps wire wireValue scale signValue ports hsource x y]
  by_cases hxy : x = y
  · subst y
    simp only [ite_true]
    congr 1
    exact caiFuSelectedRightFibre_sum n slot x
      (fun word =>
        (ports.map (fun port => caiFuRightPortSign (word port))).prod *
          source.sourceValue word)
  · simp [hxy]

end SymPlGH.Bridge
