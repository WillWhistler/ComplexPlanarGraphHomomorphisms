module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57SparseCrossAlternatives

/-!
# Direct right-sign action through a left equality

An actual right binary sign can dress a right boundary using one left
binary equality. Its unconsumed leg is already on the right shore, so
an additional right equality wire is unnecessary.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] {palette : Palette K 2}

/-- The same-shore sign attaches through the two legs of the left EQ₂. -/
def caiFuActualRightDirectFirstSign (n : ℕ)
    (source : PaletteFormalBoundary palette (fun _ : Fin (n + 1) => false))
    (leftWire : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (sign : PaletteFormalBoundary palette (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin (n + 1) => false) :=
  caiFuActualRightFirstBox n source leftWire sign

/-- Exact first-port sign action, including the scalar of the actual
sign boundary. -/
theorem caiFuActualRightDirectFirstSign_value (n : ℕ)
    (source : PaletteFormalBoundary palette (fun _ : Fin (n + 1) => false))
    (leftWire : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (sign : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (leftWireValue : ∀ a b : Fin 2,
      leftWire.sourceValue ![a,b] = if a = b then 1 else 0)
    (scale : K)
    (signValue : ∀ a b : Fin 2, sign.sourceValue ![a,b] =
      if a = b then (if a = 0 then scale else -scale) else 0)
    (word : Fin (n + 1) → Fin 2) :
    (caiFuActualRightDirectFirstSign n source leftWire sign).sourceValue word =
      scale * caiFuRightPortSign (word 0) * source.sourceValue word := by
  unfold caiFuActualRightDirectFirstSign caiFuActualRightFirstBox
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst]
  simp only [PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst]
  simp_rw [show ∀ x y : Fin 2,
      (Fin.cons x (fun _ : Fin 1 => y) : Fin 2 → Fin 2) = ![x,y] from
        fun x y => by funext i; fin_cases i <;> rfl]
  simp_rw [signValue, leftWireValue]
  have hcases : word 0 = 0 ∨ word 0 = 1 := by
    by_cases h : word 0 = 0
    · exact Or.inl h
    · right
      apply Fin.ext
      have hne : (word 0).val ≠ 0 := by
        intro hv
        exact h (Fin.ext hv)
      omega
  rcases hcases with h | h
  · simp [caiFuRightPortSign, h]
    have hc : Fin.cons (0 : Fin 2) (Fin.tail word) = word := by
      simpa only [h] using (Fin.cons_self_tail word)
    rw [hc]
    ring
  · simp [caiFuRightPortSign, h]
    have hc : Fin.cons (1 : Fin 2) (Fin.tail word) = word := by
      simpa only [h] using (Fin.cons_self_tail word)
    rw [hc]
    ring

private theorem directRightSign_iterate_add (width steps : ℕ)
    [NeZero width] (port : Fin width) :
    ((finRotate width)^[steps]) port =
      port + Fin.ofNat width steps := by
  have h := rotateAssignmentN_apply
    (domainCardinality := width) steps (fun i : Fin width => i) port
  rw [rotateAssignmentN_eq_iterate] at h
  simpa only [Function.comp_def] using h

private theorem directRightSign_iterate_width (width : ℕ)
    (port : Fin width) :
    ((finRotate width)^[width]) port = port := by
  cases width with
  | zero => exact port.elim0
  | succ n =>
      have hinst : NeZero (n + 1) := ⟨by omega⟩
      rw [@directRightSign_iterate_add (n + 1) (n + 1) hinst port]
      apply Fin.ext
      simp

private theorem directRightSign_assignment_restore
    (n : ℕ) (slot : Fin (n + 1))
    (assignment : Fin (n + 1) → Fin 2) :
    rotateAssignmentN ((n + 1) - slot.val)
      (rotateAssignmentN slot.val assignment) = assignment := by
  funext port
  rw [rotateAssignmentN_eq_iterate, rotateAssignmentN_eq_iterate]
  simp only [Function.comp_apply]
  congr 1
  rw [← Function.iterate_add_apply]
  have hsum : slot.val + ((n + 1) - slot.val) = n + 1 := by
    omega
  rw [hsum]
  exact directRightSign_iterate_width (n + 1) port

private theorem directRightSign_assignment_first
    (n : ℕ) (slot : Fin (n + 1))
    (assignment : Fin (n + 1) → Fin 2) :
    rotateAssignmentN slot.val assignment 0 = assignment slot := by
  have hinst : NeZero (n + 1) := ⟨by omega⟩
  rw [@rotateAssignmentN_apply 2 (n + 1) hinst slot.val assignment 0]
  congr 1
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_zero, Fin.val_ofNat]
  simp [Nat.mod_eq_of_lt slot.isLt]

/-- Dress any selected right boundary port with an actual right sign,
using only one actual left EQ₂. -/
noncomputable def caiFuActualRightDirectSignAt
    (n : ℕ) (slot : Fin (n + 1))
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false))
    (leftWire : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (sign : PaletteFormalBoundary palette (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin (n + 1) => false) :=
  (((caiFuActualRightDirectFirstSign n
      ((source.rotateN ((n + 1) - slot.val)).relabelColour
        (caiFuAllNegative_rotateWord ((n + 1) - slot.val) (n + 1)))
      leftWire sign).rotateN slot.val).relabelColour
        (caiFuAllNegative_rotateWord slot.val (n + 1)))

/-- The direct sign gadget multiplies the source value by a scale and the sign of the port at
    `slot`. -/
theorem caiFuActualRightDirectSignAt_value
    (n : ℕ) (slot : Fin (n + 1))
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false))
    (leftWire : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (sign : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (leftWireValue : ∀ a b : Fin 2,
      leftWire.sourceValue ![a,b] = if a = b then 1 else 0)
    (scale : K)
    (signValue : ∀ a b : Fin 2, sign.sourceValue ![a,b] =
      if a = b then (if a = 0 then scale else -scale) else 0)
    (word : Fin (n + 1) → Fin 2) :
    (caiFuActualRightDirectSignAt n slot source leftWire sign).sourceValue word =
      scale * caiFuRightPortSign (word slot) * source.sourceValue word := by
  unfold caiFuActualRightDirectSignAt
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN]
  rw [caiFuActualRightDirectFirstSign_value n _ leftWire sign
    leftWireValue scale signValue]
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN,
    directRightSign_assignment_restore n slot word,
    directRightSign_assignment_first n slot word]

/-- A list of selected sign actions, including repeated slots. -/
noncomputable def caiFuActualRightDirectSigns
    (n : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false))
    (leftWire : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (sign : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (ports : List (Fin (n + 1))) :
    PaletteFormalBoundary palette (fun _ : Fin (n + 1) => false) :=
  ports.foldl (fun current slot =>
    caiFuActualRightDirectSignAt n slot current leftWire sign) source

/-- Attaching the direct sign wires at the listed ports multiplies the source value by `scale` to
    the number of ports and by the product of the port signs at those ports. -/
theorem caiFuActualRightDirectSigns_value
    (n : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false))
    (leftWire : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (sign : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (leftWireValue : ∀ a b : Fin 2,
      leftWire.sourceValue ![a,b] = if a = b then 1 else 0)
    (scale : K)
    (signValue : ∀ a b : Fin 2, sign.sourceValue ![a,b] =
      if a = b then (if a = 0 then scale else -scale) else 0)
    (ports : List (Fin (n + 1)))
    (word : Fin (n + 1) → Fin 2) :
    (caiFuActualRightDirectSigns n source leftWire sign ports).sourceValue word =
      scale ^ ports.length *
        (ports.map (fun slot => caiFuRightPortSign (word slot))).prod *
        source.sourceValue word := by
  induction ports using List.reverseRecOn with
  | nil => simp [caiFuActualRightDirectSigns]
  | append_singleton ports slot ih =>
      rw [caiFuActualRightDirectSigns, List.foldl_append,
        List.foldl_cons, List.foldl_nil,
        caiFuActualRightDirectSignAt_value n slot _ leftWire sign
          leftWireValue scale signValue]
      simp only [List.length_append, List.length_singleton, List.map_append,
        List.map_singleton, List.prod_append, List.prod_singleton]
      change scale * caiFuRightPortSign (word slot) *
        (caiFuActualRightDirectSigns n source leftWire sign ports).sourceValue word = _
      rw [ih]
      simp [pow_succ]
      ring

end SymPlGH.Bridge
