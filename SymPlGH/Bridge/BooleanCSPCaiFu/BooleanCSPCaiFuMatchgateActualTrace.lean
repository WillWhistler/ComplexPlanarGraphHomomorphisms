module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualZeroCap
public import SymPlGH.Bridge.Palette.PaletteUniformMiddleCap

/-!
# Physical adjacent diagonal trace in the Hadamard palette

The two first ports move together to the final two positions. The
two-port cap operation then preserves every surviving port
in its original order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Attach an opposite-shore cap at the two first right-boundary ports. -/
def caiFuActualHeadTrace (n : ℕ)
    (source : PaletteFormalBoundary palette (fun _ : Fin (n + 2) => false))
    (cap : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    PaletteFormalBoundary palette (fun _ : Fin n => false) :=
  PaletteFormalBoundary.attachOppositeBinaryCapLast n false
    ((source.rotateN n).relabelColour (caiFuAllNegative_rotateWord n (n + 2))) cap

private theorem rotate_tail_to_head (n : ℕ) (outer : Fin n → Fin 2) (pair : Fin 2 → Fin 2) :
    rotateAssignmentN n (Fin.append outer pair) =
      Fin.cons (pair 0) (Fin.cons (pair 1) outer) := by
  have : NeZero (n + 2) := ⟨by omega⟩
  funext i
  refine Fin.cases ?_ (fun rest => Fin.cases ?_ (fun further => ?_) rest) i
  · rw [rotateAssignmentN_apply]
    have index : (0 : Fin (n + 2)) + Fin.ofNat (n + 2) n = Fin.natAdd n (0 : Fin 2) := by
      apply Fin.ext
      simp [Nat.mod_eq_of_lt (show n < n + 2 by omega)]
    rw [index, Fin.append_right, Fin.cons_zero]
  · rw [rotateAssignmentN_apply]
    have index : (0 : Fin (n + 1)).succ + Fin.ofNat (n + 2) n = Fin.natAdd n (1 : Fin 2) := by
      apply Fin.ext
      simp [Fin.val_add, Nat.mod_eq_of_lt (show n < n + 2 by omega)]
      have below : 1 + n < n + 2 := by omega
      rw [Nat.mod_eq_of_lt below]
      omega
    rw [index, Fin.append_right, Fin.cons_succ, Fin.cons_zero]
  · rw [rotateAssignmentN_apply]
    have index : further.succ.succ + Fin.ofNat (n + 2) n = Fin.castAdd 2 further := by
      apply Fin.ext
      rw [Fin.val_add]
      have shift : (Fin.ofNat (n + 2) n).val = n := Nat.mod_eq_of_lt (by omega)
      rw [shift]
      change (further.val + 1 + 1 + n) % (n + 2) = further.val
      rw [show further.val + 1 + 1 + n = further.val + (n + 2) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : further.val < n + 2)]
    rw [index, Fin.append_left, Fin.cons_succ, Fin.cons_succ]

/-- The physical head trace evaluates the two diagonal configurations
with their exact scalar. The two untouched boundary words are
`00 · bits` and `11 · bits`. -/
theorem caiFuActualHeadTrace_value (n : ℕ)
    (source : PaletteFormalBoundary palette (fun _ : Fin (n + 2) => false))
    (cap : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (scalar t : K)
    (capTable : ∀ x y : Fin 2, cap.sourceValue ![x,y] =
      scalar * (if x = y then if x = 0 then 1 else t else 0))
    (bits : Fin n → Fin 2) :
    (caiFuActualHeadTrace n source cap).sourceValue bits =
      scalar * (source.sourceValue (Fin.cons 0 (Fin.cons 0 bits)) +
        t * source.sourceValue (Fin.cons 1 (Fin.cons 1 bits))) := by
  rw [caiFuActualHeadTrace, PaletteFormalBoundary.sourceValue_attachOppositeBinaryCapLast]
  simp only [PaletteFormalBoundary.sourceValue_relabelColour, PaletteFormalBoundary.sourceValue_rotateN]
  have capOrder (middle : Fin 2 → Fin 2) :
      rectangularOperatorAssignment 2 0 Fin.elim0 middle = middle := by
    funext i
    exact rectangularOperatorAssignment_column 2 0 Fin.elim0 middle i
  simp_rw [capOrder, rectangularOperatorAssignment, rotate_tail_to_head]
  let term (middle : Fin 2 → Fin 2) :=
    source.sourceValue (Fin.cons ((middle ∘ Fin.revPerm) 0)
      (Fin.cons ((middle ∘ Fin.revPerm) 1) bits)) * cap.sourceValue middle
  change (∑ middle : Fin 2 → Fin 2, term middle) = _
  have reindex : (∑ middle : Fin 2 → Fin 2, term middle) =
      ∑ p : Fin 2 × Fin 2, term ![p.1,p.2] := by
    apply Fintype.sum_equiv (finTwoArrowEquiv (Fin 2))
    intro middle
    change term middle = term (![middle 0, middle 1])
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [reindex, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, term, capTable, Function.comp_apply]
  norm_num [Fin.revPerm, Fin.rev]
  ring

end SymPlGH.Bridge
