module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualScatteredZeroCaps
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTerminalSymmetricNonproduct
public import SymPlGH.Problem.Binary.BinaryAffineEndpointNondegenerate

/-!
# The physical minimum-support zero-pin reduction

The first normalization step of Cai–Fu Lemma 2.36 picks a minimum
nonzero support word and pins every zero coordinate with actual
`EQᶜ` zero pins. The remaining ports stay in their boundary order.
Only their all-ones word survives, with exactly the original nonzero
coefficient. No bit-flip or scalar inverse is asserted actual here.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement

variable {F : Type} [Field F]

/-- Repeated selected zero caps turn a positive-weight minimum
nonzero word into an actual one-point tensor. This covers either
parity. The zero-weight case is the already nonzero vacuum branch
of Lemma 2.36. -/
theorem caiFuActual_minimumSupport_zeroCapSchedule
    (palette : Palette F 2) (pin : CaiFuZeroPinResource palette) :
    ∀ (arity : ℕ)
      (right : PaletteFormalBoundary palette
        (fun _ : Fin arity => false))
      (point : Fin arity → Fin 2),
      0 < booleanHammingWeight point →
      right.sourceValue point ≠ 0 →
      (∀ bits, right.sourceValue bits ≠ 0 →
        booleanHammingWeight point ≤ booleanHammingWeight bits) →
      ∃ (residualArity : ℕ)
        (residual : PaletteFormalBoundary palette
          (fun _ : Fin residualArity => false)),
        residualArity = booleanHammingWeight point ∧
        residual.sourceValue (fun _ => 1) =
          right.sourceValue point ∧
        (∀ bits, residual.sourceValue bits ≠ 0 →
          bits = fun _ => 1) := by
  intro arity
  induction arity using Nat.strong_induction_on with
  | ind arity ih =>
    intro right point hpositive hnonzero hminimal
    by_cases hones : point = fun _ => 1
    · have hweight : booleanHammingWeight point = arity := by
        rw [hones]
        simp [booleanHammingWeight]
      refine ⟨arity, right, hweight.symm, ?_, ?_⟩
      · exact congrArg right.sourceValue hones.symm
      · intro bits hbits
        by_contra hne
        have hlt := booleanHammingWeight_lt_arity_of_ne_ones bits hne
        have hle := hminimal bits hbits
        omega
    · have hlt :=
        booleanHammingWeight_lt_arity_of_ne_ones point hones
      have harity : 1 ≤ arity := by omega
      cases arity with
      | zero => omega
      | succ k =>
        have hport : ∃ port : Fin (k + 1), point port = 0 := by
          by_contra hnone
          have hne : ∀ port : Fin (k + 1), point port ≠ 0 := by
            intro port hzero
            exact hnone ⟨port, hzero⟩
          exact hones (funext fun port =>
            Fin.eq_one_of_ne_zero (point port) (hne port))
        obtain ⟨port, hzero⟩ := hport
        cases k with
        | zero =>
          omega
        | succ k =>
          obtain ⟨residualPoint, hrestore⟩ :=
            caiFuSelectedZero_preimage k port point hzero
          let selected : PaletteFormalBoundary palette
              (fun _ : Fin (k + 1) => false) :=
            caiFuActualZeroCapAfterRotation palette k
              (k + 1 - port.val) right pin
          have hvalue : selected.sourceValue residualPoint =
              right.sourceValue point := by
            change (caiFuActualZeroCapAfterRotation palette k
              (k + 1 - port.val) right pin).sourceValue
                residualPoint = _
            rw [caiFuActualZeroCapAfterRotation_value, hrestore]
          have hweight : booleanHammingWeight residualPoint =
              booleanHammingWeight point := by
            have h := booleanHammingWeight_rotateAssignmentN
              (k + 1 - port.val)
              (Fin.append (m := k + 1) (n := 1)
                residualPoint ![(0 : Fin 2)])
            rw [hrestore, booleanHammingWeight_append_zero] at h
            exact h.symm
          have hnonzero' :
              selected.sourceValue residualPoint ≠ 0 := by
            rw [hvalue]
            exact hnonzero
          have hminimal' : ∀ bits,
              selected.sourceValue bits ≠ 0 →
              booleanHammingWeight residualPoint ≤
                booleanHammingWeight bits := by
            intro bits hbits
            have hsource : right.sourceValue
                (rotateAssignmentN (k + 1 - port.val)
                  (Fin.append (m := k + 1) (n := 1)
                    bits ![(0 : Fin 2)])) ≠ 0 := by
              change (caiFuActualZeroCapAfterRotation palette k
                (k + 1 - port.val) right pin).sourceValue bits ≠ 0
                at hbits
              rw [caiFuActualZeroCapAfterRotation_value] at hbits
              exact hbits
            have hsourceWeight :
                booleanHammingWeight
                  (rotateAssignmentN (k + 1 - port.val)
                    (Fin.append (m := k + 1) (n := 1)
                      bits ![(0 : Fin 2)])) =
                  booleanHammingWeight bits := by
              rw [booleanHammingWeight_rotateAssignmentN,
                booleanHammingWeight_append_zero]
            have hle := hminimal _ hsource
            rw [hsourceWeight] at hle
            rw [hweight]
            exact hle
          obtain ⟨residualArity, residual, hcount,
            hresidualValue, hresidualUnique⟩ :=
            ih (k + 1) (by omega) selected residualPoint
              (by rw [hweight]; exact hpositive)
              hnonzero' hminimal'
          exact ⟨residualArity, residual,
            hcount.trans hweight, hresidualValue.trans hvalue,
            hresidualUnique⟩

/-- A nonzero actual right boundary with zero vacuum has a
minimum-weight supported word of positive weight. Its physically
zero-pinned boundary is a nonzero all-ones pure tensor. -/
theorem caiFuActual_nonzero_zeroVacuum_minimumSupportPin
    (palette : Palette F 2) (pin : CaiFuZeroPinResource palette)
    (arity : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin arity => false))
    (nonzero : ∃ bits, right.sourceValue bits ≠ 0)
    (vacuumZero : right.sourceValue (fun _ => 0) = 0) :
    ∃ (point : Fin arity → Fin 2) (residualArity : ℕ)
      (residual : PaletteFormalBoundary palette
        (fun _ : Fin residualArity => false)),
      right.sourceValue point ≠ 0 ∧
      0 < residualArity ∧
      residualArity = booleanHammingWeight point ∧
      residual.sourceValue (fun _ => 1) =
        right.sourceValue point ∧
      (∀ bits, residual.sourceValue bits ≠ 0 →
        bits = fun _ => 1) := by
  classical
  let supported : Finset (Fin arity → Fin 2) :=
    Finset.univ.filter (fun bits => right.sourceValue bits ≠ 0)
  obtain ⟨witness, hwitness⟩ := nonzero
  have hsup : supported.Nonempty :=
    ⟨witness, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwitness⟩⟩
  let weights := supported.image booleanHammingWeight
  have hweights : weights.Nonempty := by
    refine ⟨booleanHammingWeight witness, ?_⟩
    exact Finset.mem_image.mpr
      ⟨witness, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwitness⟩, rfl⟩
  obtain ⟨point, hpoint, hminWeight⟩ :=
    Finset.mem_image.mp (Finset.min'_mem weights hweights)
  have hpointNZ : right.sourceValue point ≠ 0 :=
    (Finset.mem_filter.mp hpoint).2
  have hminimal (bits : Fin arity → Fin 2)
      (hbits : right.sourceValue bits ≠ 0) :
      booleanHammingWeight point ≤ booleanHammingWeight bits := by
    have hmember : booleanHammingWeight bits ∈ weights :=
      Finset.mem_image.mpr
        ⟨bits, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbits⟩, rfl⟩
    rw [hminWeight]
    exact Finset.min'_le weights _ hmember
  have hpositive : 0 < booleanHammingWeight point := by
    by_contra hnot
    have hwzero : booleanHammingWeight point = 0 := by omega
    have hcount : binaryOneCount point = 0 := by
      rw [← caiFuHammingWeight_eq_binaryOneCount]
      exact hwzero
    have hall := (binaryOneCount_eq_zero_iff_allZero point).mp hcount
    have hpointZero : point = fun _ => 0 := funext hall
    exact hpointNZ (by rw [hpointZero]; exact vacuumZero)
  obtain ⟨residualArity, residual, hcount, hvalue, hunique⟩ :=
    caiFuActual_minimumSupport_zeroCapSchedule palette pin arity right point
      hpositive hpointNZ hminimal
  exact ⟨point, residualArity, residual, hpointNZ,
    hcount ▸ hpositive, hcount, hvalue, hunique⟩

end SymPlGH.Bridge
