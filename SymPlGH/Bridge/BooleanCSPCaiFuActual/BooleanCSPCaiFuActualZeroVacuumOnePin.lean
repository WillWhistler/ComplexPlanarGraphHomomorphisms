module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDistinctValueTrace
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualMinimalSupportPin
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualUnaryMenu
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFreePinCap

/-!
# The missing one pin from a zero-vacuum source

In Cai–Fu Lemma 3.9, one pin colour is initially available. If
the chosen right table has zero vacuum and some nonzero entry, its
minimum supported word yields a pure all-ones boundary. Literal
left EQ₁ caps reduce it to a right one pin, and named left EQ₂ turns
that into the opposite-shore one pin needed for the two-colour face.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement

variable {F : Type} [Field F]

/-- The named left EQ₂ gate turns any actual right unary into a
positive one-port boundary with exactly the same two table entries. -/
theorem caiFuNamedCopyTwo_turnRightUnary_value
    (palette : Palette F 2)
    (copyTwo : CaiFuNamedLeftCopyTwo palette)
    (rightUnary : PaletteFormalBoundary palette
      (fun _ : Fin 1 => false))
    (state : Fin 2) :
    (turnOneNegativePort palette rightUnary
      copyTwo.boundary).sourceValue ![state] =
        rightUnary.sourceValue ![state] := by
  have hgate (bits : Fin 2 → Fin 2) :
      copyTwo.boundary.sourceValue bits =
        if bits 0 = bits 1 then (1 : F) else 0 := by
    have hbits : bits = ![bits 0, bits 1] := by
      funext port
      fin_cases port <;> rfl
    rw [hbits, copyTwo.boundary_table]
    simp
  have hturn := caiFuRightUnary_throughEquality
    palette rightUnary copyTwo.boundary hgate
  have hvalue := congrFun hturn ![state]
  change (turnOneNegativePort palette rightUnary
    copyTwo.boundary).sourceValue ![state] =
      rightUnary.sourceValue ![state] at hvalue
  exact hvalue

/-- A minimum nonzero support word can be pinned to a pure
all-ones tensor using any actual scaled left zero pin. The product
of its pin scales remains nonzero; its exact value is retained as a
named scalar witness. -/
theorem caiFuActualFree_minimumSupport_zeroCapSchedule
    (palette : Palette F 2)
    (zero_pin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (zeroScalar : F) (hzeroScalar : zeroScalar ≠ 0)
    (hzeroPin : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0) :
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
          (fun _ : Fin residualArity => false)) (scalar : F),
        residualArity = booleanHammingWeight point ∧
        scalar ≠ 0 ∧
        residual.sourceValue (fun _ => 1) = scalar ∧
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
      refine ⟨arity, right, right.sourceValue point,
        hweight.symm, hnonzero, ?_, ?_⟩
      · exact congrArg right.sourceValue hones.symm
      · intro bits hbits
        by_contra hne
        have hlt := booleanHammingWeight_lt_arity_of_ne_ones bits hne
        have hle := hminimal bits hbits
        omega
    · have hlt :=
        booleanHammingWeight_lt_arity_of_ne_ones point hones
      cases arity with
      | zero => omega
      | succ k =>
        have hport : ∃ port : Fin (k + 1), point port = 0 := by
          by_contra hnone
          apply hones
          funext port
          exact Fin.eq_one_of_ne_zero (point port)
            (fun h => hnone ⟨port, h⟩)
        obtain ⟨port, hzero⟩ := hport
        cases k with
        | zero => omega
        | succ k =>
          obtain ⟨residualPoint, hrestore⟩ :=
            caiFuSelectedZero_preimage k port point hzero
          let selected := caiFuActualFreeUnaryCapAfterRotation
            palette k (k + 1 - port.val) right zero_pin
          have hvalue : selected.sourceValue residualPoint =
              right.sourceValue point * zeroScalar := by
            change (caiFuActualFreeUnaryCapAfterRotation
              palette k (k + 1 - port.val) right zero_pin).sourceValue
                residualPoint = _
            rw [caiFuActualFreeUnaryCapAfterRotation_delta
              palette k (k + 1 - port.val) right zero_pin
                0 zeroScalar hzeroPin, hrestore]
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
            exact mul_ne_zero hnonzero hzeroScalar
          have hminimal' : ∀ bits,
              selected.sourceValue bits ≠ 0 →
              booleanHammingWeight residualPoint ≤
                booleanHammingWeight bits := by
            intro bits hbits
            have hsource : right.sourceValue
                (rotateAssignmentN (k + 1 - port.val)
                  (Fin.append (m := k + 1) (n := 1)
                    bits ![(0 : Fin 2)])) ≠ 0 := by
              change (caiFuActualFreeUnaryCapAfterRotation
                palette k (k + 1 - port.val) right zero_pin).sourceValue
                  bits ≠ 0 at hbits
              rw [caiFuActualFreeUnaryCapAfterRotation_delta
                palette k (k + 1 - port.val) right zero_pin
                  0 zeroScalar hzeroPin] at hbits
              exact (mul_ne_zero_iff.mp hbits).1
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
          obtain ⟨residualArity, residual, scalar,
            hcount, hscalar, hresidualValue,
            hresidualUnique⟩ :=
            ih (k + 1) (by omega) selected residualPoint
              (by rw [hweight]; exact hpositive)
              hnonzero' hminimal'
          exact ⟨residualArity, residual, scalar,
            hcount.trans hweight, hscalar,
            hresidualValue, hresidualUnique⟩

/-- An actual scaled zero pin and a nonzero zero-vacuum right source
produce a positive-length pure all-ones boundary. -/
theorem caiFuActualFree_zeroVacuum_pureOne
    (palette : Palette F 2)
    (zero_pin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (zeroScalar : F) (hzeroScalar : zeroScalar ≠ 0)
    (hzeroPin : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (arity : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin arity => false))
    (nonzero : ∃ bits, right.sourceValue bits ≠ 0)
    (vacuumZero : right.sourceValue (fun _ => 0) = 0) :
    ∃ (residualArity : ℕ)
      (residual : PaletteFormalBoundary palette
        (fun _ : Fin residualArity => false)) (scalar : F),
      0 < residualArity ∧ scalar ≠ 0 ∧
      residual.sourceValue (fun _ => 1) = scalar ∧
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
      ⟨witness, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hwitness⟩, rfl⟩
  obtain ⟨point, hpoint, hminWeight⟩ :=
    Finset.mem_image.mp (Finset.min'_mem weights hweights)
  have hpointNZ : right.sourceValue point ≠ 0 :=
    (Finset.mem_filter.mp hpoint).2
  have hminimal (bits : Fin arity → Fin 2)
      (hbits : right.sourceValue bits ≠ 0) :
      booleanHammingWeight point ≤ booleanHammingWeight bits := by
    have hmember : booleanHammingWeight bits ∈ weights :=
      Finset.mem_image.mpr
        ⟨bits, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hbits⟩, rfl⟩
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
  obtain ⟨residualArity, residual, scalar,
    hcount, hscalar, hvalue, honly⟩ :=
    caiFuActualFree_minimumSupport_zeroCapSchedule
      palette zero_pin zeroScalar hzeroScalar hzeroPin
      arity right point hpositive hpointNZ hminimal
  exact ⟨residualArity, residual, scalar,
    hcount ▸ hpositive, hscalar, hvalue, honly⟩

/-- Starting with only an actual left zero pin, a zero-vacuum
right source creates the missing actual left one pin. The physical
construction uses minimum support, EQ₁ tracing, then the named EQ₂
turn, and all intermediate scales stay nonzero. -/
theorem caiFuActualFree_zeroVacuum_leftOnePin
    (palette : Palette F 2)
    (zero_pin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (zeroScalar : F) (hzeroScalar : zeroScalar ≠ 0)
    (hzeroPin : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (copyOne : CaiFuNamedLeftCopyOne palette)
    (copyTwo : CaiFuNamedLeftCopyTwo palette)
    (arity : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin arity => false))
    (nonzero : ∃ bits, right.sourceValue bits ≠ 0)
    (vacuumZero : right.sourceValue (fun _ => 0) = 0) :
    ∃ (onePin : PaletteFormalBoundary palette
        (fun _ : Fin 1 => true)) (scalar : F),
      scalar ≠ 0 ∧
      ∀ state : Fin 2,
        onePin.sourceValue ![state] =
          if state = 1 then scalar else 0 := by
  obtain ⟨residualArity, residual, scalar,
    hpositive, hscalar, hvalue, honly⟩ :=
    caiFuActualFree_zeroVacuum_pureOne palette zero_pin
      zeroScalar hzeroScalar hzeroPin arity right
      nonzero vacuumZero
  obtain ⟨rightUnary, hrightZero, hrightOne⟩ :=
    caiFuActualPureOne_traceToRightPin
      palette copyOne residualArity hpositive residual
      scalar hvalue honly
  let onePin := turnOneNegativePort palette rightUnary
    copyTwo.boundary
  refine ⟨onePin, scalar, hscalar, ?_⟩
  intro state
  rw [caiFuNamedCopyTwo_turnRightUnary_value]
  fin_cases state
  · simpa using hrightZero
  · simpa using hrightOne

end SymPlGH.Bridge
