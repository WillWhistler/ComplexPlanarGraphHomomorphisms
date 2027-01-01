module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualScaledOneCap

/-!
# One selected fixed-coordinate cap in Cai–Fu's second branch

At a common coordinate of a closest opposite-parity support pair,
the physical cap uses the named `EQᶜ` zero pin or the actual scaled
one pin constructed in the first branch. Both operations rotate the
outer-face cut, cap the selected port, and leave an ordered planar
right boundary. The exact table equation retains the one-pin scalar.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget


variable {F : Type} [Field F]

/-- The physical selected-port cap, branching on the pinned bit. -/
def caiFuActualFixedCapAfterRotation
    (palette : Palette F 2) (k steps : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (zero_pin : CaiFuZeroPinResource palette)
    (onePin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (colour : Fin 2) :
    PaletteFormalBoundary palette
      (fun _ : Fin (k + 1) => false) :=
  if colour = 0 then
    caiFuActualZeroCapAfterRotation palette k steps right zero_pin
  else
    caiFuActualScaledOneCapAfterRotation palette k steps right onePin

/-- A fixed-coordinate cap evaluates by substitution, with factor
`1` for zero and the physical one-pin scalar for one. -/
theorem caiFuActualFixedCapAfterRotation_value
    (palette : Palette F 2) (k steps : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (zero_pin : CaiFuZeroPinResource palette)
    (onePin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (scalar : F)
    (hpin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then scalar else 0)
    (colour : Fin 2)
    (bits : Fin (k + 1) → Fin 2) :
    (caiFuActualFixedCapAfterRotation palette k steps
        right zero_pin onePin colour).sourceValue bits =
      right.sourceValue
        (rotateAssignmentN steps
          (Fin.append (m := k + 1) (n := 1)
            bits ![colour])) *
        (if colour = 0 then 1 else scalar) := by
  fin_cases colour
  · simpa [caiFuActualFixedCapAfterRotation] using
      (caiFuActualZeroCapAfterRotation_value
        palette k steps right zero_pin bits)
  · simpa [caiFuActualFixedCapAfterRotation] using
      (caiFuActualScaledOneCapAfterRotation_value
        palette k steps right onePin scalar hpin bits)

/-- Inverse rotation maps any original assignment with the selected
bit to a word whose final port has that bit. -/
theorem caiFuInverseRotate_selectedLast_fixed
    (k : ℕ) (port : Fin (k + 2))
    (colour : Fin 2)
    (assignment : Fin (k + 2) → Fin 2)
    (hcolour : assignment port = colour) :
    caiFuInverseRotateAssignment
        (k + 1 - port.val) assignment
        (Fin.last (k + 1)) = colour := by
  let steps := k + 1 - port.val
  let : NeZero (k + 2) := ⟨by omega⟩
  have hindex :
      port + Fin.ofNat (k + 2) steps =
        Fin.last (k + 1) := by
    apply Fin.ext
    have hsteps : steps < k + 2 := by dsimp [steps]; omega
    have hsum : port.val + steps = k + 1 := by
      dsimp [steps]
      omega
    simp [Fin.val_add, Nat.mod_eq_of_lt hsteps, hsum]
  have hrotate : ((finRotate (k + 2))^[steps]) port =
      Fin.last (k + 1) := by
    have h := rotateAssignmentN_apply steps
      (fun index : Fin (k + 2) => index) port
    rw [rotateAssignmentN_eq_iterate] at h
    simpa only [Function.comp_apply] using h.trans hindex
  have hinv : Function.LeftInverse
      (⇑(finRotate (k + 2)).symm)
      (⇑(finRotate (k + 2))) :=
    (finRotate (k + 2)).symm_apply_apply
  have hiter := (hinv.iterate steps) port
  rw [hrotate] at hiter
  simp only [caiFuInverseRotateAssignment, Function.comp_apply]
  rw [hiter]
  exact hcolour

/-- Every original assignment carrying the chosen pinned bit has a
unique residual word before the cap; existence is enough here. -/
theorem caiFuSelectedFixed_preimage
    (k : ℕ) (port : Fin (k + 2))
    (colour : Fin 2)
    (assignment : Fin (k + 2) → Fin 2)
    (hcolour : assignment port = colour) :
    ∃ bits : Fin (k + 1) → Fin 2,
      rotateAssignmentN (k + 1 - port.val)
        (Fin.append (m := k + 1) (n := 1)
          bits ![colour]) = assignment := by
  let steps := k + 1 - port.val
  let shifted := caiFuInverseRotateAssignment steps assignment
  let bits : Fin (k + 1) → Fin 2 :=
    shifted ∘ Fin.castAdd 1
  have hlast : shifted (Fin.last (k + 1)) = colour :=
    caiFuInverseRotate_selectedLast_fixed
      k port colour assignment hcolour
  have htail :
      (fun index : Fin 1 => shifted (Fin.natAdd (k + 1) index)) =
        ![colour] := by
    funext index
    fin_cases index
    have hindex : Fin.natAdd (k + 1) (0 : Fin 1) =
        Fin.last (k + 1) := Fin.ext rfl
    change shifted (Fin.natAdd (k + 1) (0 : Fin 1)) = colour
    rw [hindex]
    exact hlast
  have hsplit : Fin.append (m := k + 1) (n := 1)
      bits ![colour] = shifted := by
    rw [← htail]
    exact Fin.append_castAdd_natAdd
  exact ⟨bits, by rw [hsplit]; exact caiFuRotate_inverse steps assignment⟩

/-- Cyclic rotation preserves Hamming distance between two words. -/
theorem booleanHammingDistance_rotateAssignmentN
    {n : ℕ} (steps : ℕ)
    (first second : Fin n → Fin 2) :
    booleanHammingDistance
        (rotateAssignmentN steps first)
        (rotateAssignmentN steps second) =
      booleanHammingDistance first second := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      rw [rotateAssignmentN_succ, rotateAssignmentN_succ]
      change booleanHammingDistance
        ((rotateAssignmentN steps first) ∘ finRotate n)
        ((rotateAssignmentN steps second) ∘ finRotate n) = _
      unfold booleanHammingDistance
      have hsum := Equiv.sum_comp (finRotate n)
        (fun port : Fin n =>
          if rotateAssignmentN steps first port =
              rotateAssignmentN steps second port then
            (0 : ℕ) else 1)
      exact hsum.trans ih

/-- Appending one common fixed bit does not change Hamming distance. -/
theorem booleanHammingDistance_append_same
    {n : ℕ} (first second : Fin n → Fin 2)
    (colour : Fin 2) :
    booleanHammingDistance
        (Fin.append (m := n) (n := 1)
          first ![colour])
        (Fin.append (m := n) (n := 1)
          second ![colour]) =
      booleanHammingDistance first second := by
  simp [booleanHammingDistance, Fin.sum_univ_add]

/-- The selected fixed-coordinate embedding is an isometry of
Boolean Hamming distance. -/
theorem caiFuSelectedFixed_distance
    (k steps : ℕ) (colour : Fin 2)
    (first second : Fin (k + 1) → Fin 2) :
    booleanHammingDistance
        (rotateAssignmentN steps
          (Fin.append (m := k + 1) (n := 1)
            first ![colour]))
        (rotateAssignmentN steps
          (Fin.append (m := k + 1) (n := 1)
            second ![colour])) =
      booleanHammingDistance first second := by
  rw [booleanHammingDistance_rotateAssignmentN,
    booleanHammingDistance_append_same]

/-- Every fixed-cap scale is nonzero when the one-pin scale is. -/
theorem caiFuFixedCap_factor_nonzero
    (colour : Fin 2) (scalar : F)
    (hscalar : scalar ≠ 0) :
    (if colour = 0 then (1 : F) else scalar) ≠ 0 := by
  fin_cases colour <;> simp [hscalar]

/-- With a nonzero pin scale, the capped table is supported exactly
when the original table is supported at its embedded assignment. -/
theorem caiFuActualFixedCapAfterRotation_support_iff
    (palette : Palette F 2) (k steps : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (zero_pin : CaiFuZeroPinResource palette)
    (onePin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (scalar : F) (hscalar : scalar ≠ 0)
    (hpin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then scalar else 0)
    (colour : Fin 2)
    (bits : Fin (k + 1) → Fin 2) :
    (caiFuActualFixedCapAfterRotation palette k steps
        right zero_pin onePin colour).sourceValue bits ≠ 0 ↔
      right.sourceValue
        (rotateAssignmentN steps
          (Fin.append (m := k + 1) (n := 1)
            bits ![colour])) ≠ 0 := by
  rw [caiFuActualFixedCapAfterRotation_value
    palette k steps right zero_pin onePin scalar hpin]
  exact mul_ne_zero_iff.trans
    (and_iff_left (caiFuFixedCap_factor_nonzero colour scalar hscalar))

/-- One physical selected cap transports a closest supported
opposite-parity pair to a closest pair in the capped boundary. -/
theorem caiFuActualFixedCap_minimalPair_step
    (palette : Palette F 2) (k : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (zero_pin : CaiFuZeroPinResource palette)
    (onePin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (scalar : F) (hscalar : scalar ≠ 0)
    (hpin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then scalar else 0)
    (first second : Fin (k + 2) → Fin 2)
    (hfirst : right.sourceValue first ≠ 0)
    (hsecond : right.sourceValue second ≠ 0)
    (hodd : booleanHammingDistance first second % 2 = 1)
    (hminimal : ∀ u v, right.sourceValue u ≠ 0 →
      right.sourceValue v ≠ 0 →
      booleanHammingDistance u v % 2 = 1 →
        booleanHammingDistance first second ≤
          booleanHammingDistance u v)
    (port : Fin (k + 2))
    (hcommon : first port = second port) :
    let colour := first port
    let capped := caiFuActualFixedCapAfterRotation palette k
      (k + 1 - port.val) right zero_pin onePin colour
    ∃ first' second' : Fin (k + 1) → Fin 2,
      capped.sourceValue first' ≠ 0 ∧
      capped.sourceValue second' ≠ 0 ∧
      booleanHammingDistance first' second' % 2 = 1 ∧
      (∀ u v, capped.sourceValue u ≠ 0 →
        capped.sourceValue v ≠ 0 →
        booleanHammingDistance u v % 2 = 1 →
          booleanHammingDistance first' second' ≤
            booleanHammingDistance u v) := by
  let colour := first port
  let steps := k + 1 - port.val
  let capped := caiFuActualFixedCapAfterRotation palette k
    steps right zero_pin onePin colour
  obtain ⟨first', hrestoreFirst⟩ :=
    caiFuSelectedFixed_preimage k port colour first rfl
  obtain ⟨second', hrestoreSecond⟩ :=
    caiFuSelectedFixed_preimage k port colour second hcommon.symm
  have hdistance : booleanHammingDistance first' second' =
      booleanHammingDistance first second := by
    have h := caiFuSelectedFixed_distance k steps colour first' second'
    rw [hrestoreFirst, hrestoreSecond] at h
    exact h.symm
  have hsupport (bits : Fin (k + 1) → Fin 2) :
      capped.sourceValue bits ≠ 0 ↔
        right.sourceValue
          (rotateAssignmentN steps
            (Fin.append (m := k + 1) (n := 1)
              bits ![colour])) ≠ 0 :=
    caiFuActualFixedCapAfterRotation_support_iff palette k steps
      right zero_pin onePin scalar hscalar hpin colour bits
  refine ⟨first', second', ?_, ?_, ?_, ?_⟩
  · rw [hsupport, hrestoreFirst]
    exact hfirst
  · rw [hsupport, hrestoreSecond]
    exact hsecond
  · rw [hdistance]
    exact hodd
  · intro u v hu hv huv
    have hsourceU := (hsupport u).mp hu
    have hsourceV := (hsupport v).mp hv
    have hdist := caiFuSelectedFixed_distance k steps colour u v
    have hsourceOdd :
        booleanHammingDistance
          (rotateAssignmentN steps
            (Fin.append (m := k + 1) (n := 1)
              u ![colour]))
          (rotateAssignmentN steps
            (Fin.append (m := k + 1) (n := 1)
              v ![colour])) % 2 = 1 := by
      rw [hdist]
      exact huv
    have hle := hminimal _ _ hsourceU hsourceV hsourceOdd
    rw [← hdistance, hdist] at hle
    exact hle

end SymPlGH.Bridge
