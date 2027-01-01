module

public import SymPlGH.Bridge.Palette.PaletteUnarySelectedPort
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuIncompatibleSupportDeletion

/-!
# The physical order after a selected unary deletion

The planar selected-port collar rotates the original boundary and
deletes one port. Its surviving cyclic order is an equivalence with
the original ports other than the deleted one. This is the index
bridge needed for Cai–Fu's incompatible-type arity induction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- Each surviving boundary position corresponds to exactly one
original physical port other than the selected port. -/
def caiFuSelectedSurvivorEquiv
    (n : ℕ) (selected : Fin (n + 1)) :
    Fin n ≃ {port : Fin (n + 1) // port ≠ selected} where
  toFun j := ⟨selectedUnarySurvivor n selected j, by
    intro h
    have hc := congrArg
      (selectedUnaryCycle n selected) h
    have hlast : (j.castSucc : Fin (n + 1)) =
        Fin.last n := by
      simpa only [selectedUnarySurvivor,
        (selectedUnaryCycle n selected).apply_symm_apply,
        selectedUnaryCycle_port] using hc
    exact (Fin.castSucc_ne_last j) hlast⟩
  invFun port :=
    (selectedUnaryCycle n selected port.val).castLT
      (Fin.val_lt_last (by
        intro hlast
        apply port.property
        apply (selectedUnaryCycle n selected).injective
        simpa only [selectedUnaryCycle_port] using hlast))
  left_inv := by
    intro j
    apply Fin.ext
    simp [selectedUnarySurvivor]
  right_inv := by
    intro port
    apply Subtype.ext
    apply (selectedUnaryCycle n selected).injective
    apply Fin.ext
    simp [selectedUnarySurvivor]

/-- The survivor equivalence sends `j` to the `j`-th surviving port. -/
@[simp] theorem caiFuSelectedSurvivorEquiv_val
    (n : ℕ) (selected : Fin (n + 1))
    (j : Fin n) :
    (caiFuSelectedSurvivorEquiv n selected j).val =
      selectedUnarySurvivor n selected j := rfl

/-- Mark the original first port by `none` and each surviving tail
port by its original tail index. -/
def caiFuFullRemainingTag
    (n : ℕ) (removed : Fin n)
    (port : {full : Fin (n + 1) // full ≠ removed.succ}) :
    Option {tail : Fin n // tail ≠ removed} :=
  match h : finSuccEquiv n port.val with
  | none => none
  | some tail => some ⟨tail, by
      intro htail
      subst tail
      exact port.property
        ((finSuccEquiv_eq_some).mp h)⟩

/-- Forgetting the exclusion proof recovers the canonical original
first/tail tag. -/
theorem caiFuFullRemainingTag_forget
    (n : ℕ) (removed : Fin n)
    (port : {full : Fin (n + 1) // full ≠ removed.succ}) :
    (caiFuFullRemainingTag n removed port).map
        Subtype.val =
      finSuccEquiv n port.val := by
  unfold caiFuFullRemainingTag
  split <;> simp_all

/-- Removing a tail port leaves exactly one first position and all
other original tail positions. -/
noncomputable def caiFuFullRemainingTagEquiv
    (n : ℕ) (removed : Fin n) :
    {full : Fin (n + 1) // full ≠ removed.succ} ≃
      Option {tail : Fin n // tail ≠ removed} :=
  Equiv.ofBijective (caiFuFullRemainingTag n removed) (by
    have hinjective : Function.Injective
        (caiFuFullRemainingTag n removed) := by
      intro first second h
      apply Subtype.ext
      apply (finSuccEquiv n).injective
      calc
        finSuccEquiv n first.val =
            (caiFuFullRemainingTag n removed first).map
              Subtype.val :=
          (caiFuFullRemainingTag_forget n removed first).symm
        _ = (caiFuFullRemainingTag n removed second).map
              Subtype.val := congrArg _ h
        _ = finSuccEquiv n second.val :=
          caiFuFullRemainingTag_forget n removed second
    have hcard :
        Fintype.card
            {full : Fin (n + 1) // full ≠ removed.succ} =
          Fintype.card
            (Option {tail : Fin n // tail ≠ removed}) := by
      calc
        _ = n := by
          simp
        _ = _ := by
          simpa using (Fintype.card_congr
            (Equiv.optionSubtypeNe removed)).symm
    exact (Fintype.bijective_iff_injective_and_card
      (caiFuFullRemainingTag n removed)).2
        ⟨hinjective, hcard⟩)

/-- The planar cyclic survivor order, tagged by the original first
port and the surviving original tail ports. -/
noncomputable def caiFuSelectedReducedOrder
    (n : ℕ) (removed : Fin n) :
    Fin n ≃ Option {tail : Fin n // tail ≠ removed} :=
  (caiFuSelectedSurvivorEquiv n removed.succ).trans
    (caiFuFullRemainingTagEquiv n removed)

/-- The reduced order's distinguished position is the original
first physical port, even after the cyclic collar rotation. -/
theorem caiFuSelectedReducedOrder_first
    (n : ℕ) (removed : Fin n) :
    selectedUnarySurvivor n removed.succ
        ((caiFuSelectedReducedOrder n removed).symm none) =
      0 := by
  let j := (caiFuSelectedReducedOrder n removed).symm none
  have htag : caiFuFullRemainingTag n removed
      (caiFuSelectedSurvivorEquiv n removed.succ j) =
        none := by
    change (caiFuSelectedReducedOrder n removed) j = none
    exact (caiFuSelectedReducedOrder n removed).apply_symm_apply none
  have hforget := congrArg (Option.map Subtype.val) htag
  rw [caiFuFullRemainingTag_forget] at hforget
  have hfirst := (finSuccEquiv_eq_none).mp hforget
  exact hfirst

/-- Each retained tail position in the reduced order still reads
the same original tail port. -/
theorem caiFuSelectedReducedOrder_tail
    (n : ℕ) (removed : Fin n)
    (port : {tail : Fin n // tail ≠ removed}) :
    selectedUnarySurvivor n removed.succ
        ((caiFuSelectedReducedOrder n removed).symm
          (some port)) = port.val.succ := by
  let j := (caiFuSelectedReducedOrder n removed).symm
    (some port)
  have htag : caiFuFullRemainingTag n removed
      (caiFuSelectedSurvivorEquiv n removed.succ j) =
        some port := by
    change (caiFuSelectedReducedOrder n removed) j =
      some port
    exact (caiFuSelectedReducedOrder n removed).apply_symm_apply
      (some port)
  have hforget := congrArg (Option.map Subtype.val) htag
  rw [caiFuFullRemainingTag_forget] at hforget
  exact (finSuccEquiv_eq_some).mp hforget

/-- The physical fill reads the original distinguished first bit
at the reduced order's `none` position. -/
theorem caiFuSelectedDeletionFill_first
    (n : ℕ) (removed : Fin n)
    (boundary : Fin n → Fin 2) (state : Fin 2) :
    selectedUnaryFill n removed.succ boundary state 0 =
      boundary ((caiFuSelectedReducedOrder n removed).symm
        none) := by
  have h := selectedUnaryFill_survivor n removed.succ
    boundary state
      ((caiFuSelectedReducedOrder n removed).symm none)
  rw [caiFuSelectedReducedOrder_first] at h
  exact h

/-- Every surviving tail bit is read at its original tail index
through the reduced order. -/
theorem caiFuSelectedDeletionFill_tail
    (n : ℕ) (removed : Fin n)
    (boundary : Fin n → Fin 2) (state : Fin 2)
    (port : {tail : Fin n // tail ≠ removed}) :
    selectedUnaryFill n removed.succ boundary state
        port.val.succ =
      boundary ((caiFuSelectedReducedOrder n removed).symm
        (some port)) := by
  have h := selectedUnaryFill_survivor n removed.succ
    boundary state
      ((caiFuSelectedReducedOrder n removed).symm
        (some port))
  rw [caiFuSelectedReducedOrder_tail] at h
  exact h

/-- The physical filled tail assignment is exactly the assignment
obtained by inserting the deleted bit into the retained tail
variables. -/
theorem caiFuSelectedDeletionFill_tailAssignment
    (n : ℕ) (removed : Fin n)
    (boundary : Fin n → Fin 2) (state : Fin 2) :
    (fun tail : Fin n =>
      selectedUnaryFill n removed.succ boundary state
        tail.succ) =
      caiFuFillRemovedPort removed state
        (fun port =>
          boundary ((caiFuSelectedReducedOrder n removed).symm
            (some port))) := by
  funext tail
  by_cases h : tail = removed
  · subst tail
    rw [caiFuFillRemovedPort_removed]
    exact selectedUnaryFill_port n removed.succ
      boundary state
  · rw [caiFuFillRemovedPort_other _ _ _ _ h]
    exact caiFuSelectedDeletionFill_tail n removed
      boundary state ⟨tail, h⟩

/-- One actual selected-port collar has the exact curried table of
Cai–Fu's incompatible-branch unary deletion, indexed by the
physically surviving cyclic order. -/
theorem caiFuSelectedDeletionContraction_value
    {K : Type} [Field K]
    (n : ℕ)
    (original : Fin 2 → (Fin n → Fin 2) → K)
    (removed : Fin n) (weight : K)
    (boundary : Fin n → Fin 2) :
    selectedUnaryContraction n removed.succ
        (fun bits => original (bits 0)
          (fun tail => bits tail.succ))
        (fun state => if state = 0 then 1 else weight)
        boundary =
      caiFuDeletePortUnary
        (original
          (boundary
            ((caiFuSelectedReducedOrder n removed).symm none)))
        removed weight
        (fun port =>
          boundary ((caiFuSelectedReducedOrder n removed).symm
            (some port))) := by
  unfold selectedUnaryContraction caiFuDeletePortUnary
  apply Finset.sum_congr rfl
  intro state _
  change original
      (selectedUnaryFill n removed.succ boundary state 0)
      (fun tail => selectedUnaryFill n removed.succ
        boundary state tail.succ) *
      (if state = 0 then 1 else weight) = _
  rw [caiFuSelectedDeletionFill_first,
    caiFuSelectedDeletionFill_tailAssignment]
  ring

end SymPlGH.Bridge
