module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMiddleStarStandardPorts
public import SymPlGH.Encoding.FinRemovalBlock

/-!
# Reindex the closed middle-star ports

The before and after blocks enumerate exactly the tail ports other
than the selected survivor. This equivalence is the combinatorial
bridge from the physical collar assignment sum to the compatible-case
binary-core assignment sum.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Encoding.FinRemoval

/-- The two ordered blocks of closed ports are exactly the complement
of the selected tail port. -/
noncomputable def middleStarClosedSlotEquiv
    (before after : ℕ) :
    Fin before ⊕ Fin after ≃
      {tail : Fin (middleStarTailCount before after) //
        tail ≠ middleStarTailSurvivor before after} :=
  let hsize : before + after =
      middleStarTailCount before after - 1 := by
    simp [middleStarTailCount]
  (finSumFinEquiv).trans
    (finCongr hsize) |>.trans
      (removeOneEquivOfIndex
        (middleStarTailSurvivor before after)).symm

/-- The left summand is the physical before block. -/
theorem middleStarClosedSlotEquiv_before
    (before after : ℕ) (j : Fin before) :
    (middleStarClosedSlotEquiv before after
      (Sum.inl j)).val =
        middleStarTailBefore before after j := by
  apply Fin.ext
  let removed := middleStarTailSurvivor before after
  let compressed : Fin
      (middleStarTailCount before after - 1) :=
    (finCongr (by simp [middleStarTailCount] :
      before + after =
        middleStarTailCount before after - 1))
      (finSumFinEquiv (Sum.inl j))
  have hcompressed : compressed.val = j.val := by
    simp [compressed, finSumFinEquiv_apply_left]
  have hformula :=
    removeOneEquivOfIndex_symm_val_formula
      removed compressed
  have hlt : compressed.val < removed.val := by
    simp [hcompressed, removed, middleStarTailSurvivor]
  simp only [ite_eq_left hlt] at hformula
  rw [hcompressed] at hformula
  simpa [middleStarClosedSlotEquiv, removed, compressed,
    middleStarTailBefore] using hformula

/-- The right summand is the physical after block. -/
theorem middleStarClosedSlotEquiv_after
    (before after : ℕ) (j : Fin after) :
    (middleStarClosedSlotEquiv before after
      (Sum.inr j)).val =
        middleStarTailAfter before after j := by
  apply Fin.ext
  let removed := middleStarTailSurvivor before after
  let compressed : Fin
      (middleStarTailCount before after - 1) :=
    (finCongr (by simp [middleStarTailCount] :
      before + after =
        middleStarTailCount before after - 1))
      (finSumFinEquiv (Sum.inr j))
  have hcompressed : compressed.val = before + j.val := by
    simp [compressed, finSumFinEquiv_apply_right]
  have hformula :=
    removeOneEquivOfIndex_symm_val_formula
      removed compressed
  have hnot : ¬ compressed.val < removed.val := by
    simp [hcompressed, removed, middleStarTailSurvivor]
  simp only [ite_eq_right hnot] at hformula
  rw [hcompressed] at hformula
  have hformula' :
      ((removeOneEquivOfIndex removed).symm compressed).val.val =
        before + 1 + j.val := by omega
  simpa [middleStarClosedSlotEquiv, removed, compressed,
    middleStarTailAfter] using hformula'

/-- A pair of before/after colour assignments is exactly one colour
assignment on all tail ports other than the survivor. -/
noncomputable def middleStarClosedAssignmentEquiv
    (before after : ℕ) :
    ((Fin before → Fin 2) × (Fin after → Fin 2)) ≃
      ({tail : Fin (middleStarTailCount before after) //
        tail ≠ middleStarTailSurvivor before after} → Fin 2) :=
  (Equiv.sumArrowEquivProdArrow
    (Fin before) (Fin after) (Fin 2)).symm.trans
    (Equiv.arrowCongr
      (middleStarClosedSlotEquiv before after)
      (Equiv.refl (Fin 2)))

/-- The assignment equivalence reads a before-port colour from the
first component. -/
@[simp] theorem middleStarClosedAssignmentEquiv_before
    (before after : ℕ)
    (pre : Fin before → Fin 2)
    (post : Fin after → Fin 2)
    (j : Fin before) :
    (middleStarClosedAssignmentEquiv before after
      (pre, post))
        (middleStarClosedSlotEquiv before after
          (Sum.inl j)) = pre j := by
  simp [middleStarClosedAssignmentEquiv,
    Equiv.arrowCongr]

/-- The assignment equivalence reads an after-port colour from the
second component. -/
@[simp] theorem middleStarClosedAssignmentEquiv_after
    (before after : ℕ)
    (pre : Fin before → Fin 2)
    (post : Fin after → Fin 2)
    (j : Fin after) :
    (middleStarClosedAssignmentEquiv before after
      (pre, post))
        (middleStarClosedSlotEquiv before after
          (Sum.inr j)) = post j := by
  simp [middleStarClosedAssignmentEquiv,
    Equiv.arrowCongr]

end SymPlGH.Bridge
