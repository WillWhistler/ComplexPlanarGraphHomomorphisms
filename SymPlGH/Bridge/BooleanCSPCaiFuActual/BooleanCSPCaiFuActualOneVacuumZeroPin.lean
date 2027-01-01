module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualZeroVacuumOnePin

/-!
# The missing zero pin from an all-ones-vacuum source

This is the bit-complementary physical construction to the
zero-vacuum minimum-support cap. A maximum-weight supported word
is capped at its one coordinates with an actual scaled left one pin.
The remaining right boundary is pure all-zero. Named EQ₁ traces it
to a right zero pin, and named EQ₂ turns it into a left zero pin.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement

variable {F : Type} [Field F]

private theorem init_of_append_eq {n : ℕ}
    (bits : Fin n → Fin 2) (state : Fin 2)
    (word : Fin (n + 1) → Fin 2)
    (h : Fin.append (m := n) (n := 1) bits ![state] = word) :
    bits = Fin.init word := by
  funext i
  have hi := congrFun h i.castSucc
  have hcast : i.castSucc = Fin.castAdd 1 i := Fin.ext rfl
  rw [hcast, Fin.append_left] at hi
  exact hi

private theorem last_of_append_eq {n : ℕ}
    (bits : Fin n → Fin 2) (state : Fin 2)
    (word : Fin (n + 1) → Fin 2)
    (h : Fin.append (m := n) (n := 1) bits ![state] = word) :
    state = word (Fin.last n) := by
  have hi := congrFun h (Fin.last n)
  have hcast : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext rfl
  rw [hcast, Fin.append_right] at hi
  exact hi

/-- Appending a `1` increases the Hamming weight by one. -/
theorem booleanHammingWeight_append_one
    {n : ℕ} (bits : Fin n → Fin 2) :
    booleanHammingWeight (Fin.append bits ![(1 : Fin 2)]) =
      booleanHammingWeight bits + 1 := by
  simp [booleanHammingWeight, Fin.sum_univ_add]

/-- One literal EQ₁ cap removes the final port of a pure all-zero
right tensor without changing its nonzero coefficient. -/
theorem caiFuActualCopyOneTraceLast_pureZero
    (palette : Palette F 2) (k : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (copyOne : CaiFuNamedLeftCopyOne palette)
    (scalar : F)
    (hvalue : right.sourceValue (fun _ => 0) = scalar)
    (honly : ∀ bits, right.sourceValue bits ≠ 0 →
      bits = fun _ => 0) :
    let reduced := rightFanPinLast palette k right copyOne.boundary
    reduced.sourceValue (fun _ => 0) = scalar ∧
      ∀ bits, reduced.sourceValue bits ≠ 0 →
        bits = fun _ => 0 := by
  let reduced := rightFanPinLast palette k right copyOne.boundary
  have hzeroAppend : Fin.append (m := k + 1) (n := 1)
      (fun _ => (0 : Fin 2)) ![(0 : Fin 2)] =
      (fun _ : Fin (k + 2) => (0 : Fin 2)) := by
    funext port
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) port <;> simp
  have honeSection : right.sourceValue
      (Fin.append (m := k + 1) (n := 1)
        (fun _ => (0 : Fin 2)) ![(1 : Fin 2)]) = 0 := by
    by_contra hnonzero
    have hall := honly _ hnonzero
    have hlast := last_of_append_eq _ _ _ hall
    simp at hlast
  constructor
  · rw [caiFuActualCopyOneTraceLast_value,
      hzeroAppend, hvalue, honeSection]
    simp
  · intro bits hbits
    by_contra hne
    have hzero (state : Fin 2) :
        right.sourceValue
          (Fin.append (m := k + 1) (n := 1)
            bits ![state]) = 0 := by
      by_contra hnonzero
      have hall := honly _ hnonzero
      have hinit := init_of_append_eq bits state
        (fun _ : Fin (k + 2) => (0 : Fin 2)) hall
      have hconst :
          Fin.init (fun _ : Fin (k + 2) => (0 : Fin 2)) =
            (fun _ : Fin (k + 1) => (0 : Fin 2)) := rfl
      exact hne (hinit.trans hconst)
    rw [caiFuActualCopyOneTraceLast_value,
      hzero 0, hzero 1] at hbits
    exact hbits (by simp)

/-- Repeated literal EQ₁ traces a pure all-zero right tensor to
an exact scaled right zero pin. -/
theorem caiFuActualPureZero_traceToRightPin
    (palette : Palette F 2)
    (copyOne : CaiFuNamedLeftCopyOne palette) :
    ∀ (arity : ℕ) (_positive : 0 < arity)
      (right : PaletteFormalBoundary palette
        (fun _ : Fin arity => false)) (scalar : F),
      right.sourceValue (fun _ => 0) = scalar →
      (∀ bits, right.sourceValue bits ≠ 0 →
        bits = fun _ => 0) →
      ∃ unary : PaletteFormalBoundary palette
          (fun _ : Fin 1 => false),
        unary.sourceValue ![(0 : Fin 2)] = scalar ∧
        unary.sourceValue ![(1 : Fin 2)] = 0 := by
  intro arity
  induction arity using Nat.strong_induction_on with
  | ind arity ih =>
    intro positive right scalar hvalue honly
    cases arity with
    | zero => omega
    | succ arity =>
      cases arity with
      | zero =>
          refine ⟨right, ?_, ?_⟩
          · have hzero : (![0] : Fin 1 → Fin 2) =
                (fun _ => (0 : Fin 2)) := by
              funext port
              fin_cases port
              rfl
            rw [hzero, hvalue]
          · by_contra hnonzero
            have hall := honly ![(1 : Fin 2)] hnonzero
            have hfirst := congrFun hall (0 : Fin 1)
            simp at hfirst
      | succ k =>
          let reduced := rightFanPinLast palette k right
            copyOne.boundary
          obtain ⟨hvalue', honly'⟩ :=
            caiFuActualCopyOneTraceLast_pureZero
              palette k right copyOne scalar hvalue honly
          exact ih (k + 1) (by omega) (by omega)
            reduced scalar hvalue' honly'

/-- Cap all one coordinates of a maximum-weight supported word
using an actual scaled left one pin. The residual is pure all-zero;
the scalar includes every nonzero pin scale. -/
theorem caiFuActualFree_maximumSupport_oneCapSchedule
    (palette : Palette F 2)
    (onePin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (oneScalar : F) (honeScalar : oneScalar ≠ 0)
    (honePin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then oneScalar else 0) :
    ∀ (arity : ℕ)
      (right : PaletteFormalBoundary palette
        (fun _ : Fin arity => false))
      (point : Fin arity → Fin 2),
      0 < arity →
      point ≠ (fun _ => 1) →
      right.sourceValue point ≠ 0 →
      (∀ bits, right.sourceValue bits ≠ 0 →
        booleanHammingWeight bits ≤ booleanHammingWeight point) →
      ∃ (residualArity : ℕ)
        (residual : PaletteFormalBoundary palette
          (fun _ : Fin residualArity => false)) (scalar : F),
        0 < residualArity ∧ scalar ≠ 0 ∧
        residual.sourceValue (fun _ => 0) = scalar ∧
        (∀ bits, residual.sourceValue bits ≠ 0 →
          bits = fun _ => 0) := by
  intro arity
  induction arity using Nat.strong_induction_on with
  | ind arity ih =>
    intro right point hpositive hnotOnes hnonzero hmaximal
    by_cases hzeros : point = fun _ => 0
    · refine ⟨arity, right, right.sourceValue point,
        hpositive, hnonzero, ?_, ?_⟩
      · exact congrArg right.sourceValue hzeros.symm
      · intro bits hbits
        have hle := hmaximal bits hbits
        rw [hzeros] at hle
        have hzeroWeight :
            booleanHammingWeight (fun _ : Fin arity => (0 : Fin 2)) = 0 := by
          simp [booleanHammingWeight]
        rw [hzeroWeight] at hle
        have hcount : binaryOneCount bits = 0 := by
          rw [← caiFuHammingWeight_eq_binaryOneCount]
          omega
        exact funext ((binaryOneCount_eq_zero_iff_allZero bits).mp hcount)
    · have hlt :=
        booleanHammingWeight_lt_arity_of_ne_ones point hnotOnes
      cases arity with
      | zero => omega
      | succ k =>
        have hport : ∃ port : Fin (k + 1), point port = 1 := by
          by_contra hnone
          apply hzeros
          funext port
          have hne : point port ≠ 1 := by
            intro hone
            exact hnone ⟨port, hone⟩
          omega
        obtain ⟨port, hone⟩ := hport
        cases k with
        | zero =>
            have hall : point = fun _ => 1 := by
              funext index
              have hindex : index = port := by
                apply Fin.ext
                have hi := index.isLt
                have hp := port.isLt
                omega
              simpa only [hindex] using hone
            exact False.elim (hnotOnes hall)
        | succ k =>
          obtain ⟨residualPoint, hrestore⟩ :=
            caiFuSelectedFixed_preimage k port 1 point hone
          let selected := caiFuActualFreeUnaryCapAfterRotation
            palette k (k + 1 - port.val) right onePin
          have hvalue : selected.sourceValue residualPoint =
              right.sourceValue point * oneScalar := by
            change (caiFuActualFreeUnaryCapAfterRotation
              palette k (k + 1 - port.val) right onePin).sourceValue
                residualPoint = _
            rw [caiFuActualFreeUnaryCapAfterRotation_delta
              palette k (k + 1 - port.val) right onePin
                1 oneScalar honePin, hrestore]
          have hweight : booleanHammingWeight residualPoint + 1 =
              booleanHammingWeight point := by
            have h := booleanHammingWeight_rotateAssignmentN
              (k + 1 - port.val)
              (Fin.append (m := k + 1) (n := 1)
                residualPoint ![(1 : Fin 2)])
            rw [hrestore, booleanHammingWeight_append_one] at h
            exact h.symm
          have hnonzero' :
              selected.sourceValue residualPoint ≠ 0 := by
            rw [hvalue]
            exact mul_ne_zero hnonzero honeScalar
          have hnotOnes' : residualPoint ≠ fun _ => 1 := by
            intro hall
            have hfull : booleanHammingWeight residualPoint =
                k + 1 := by
              rw [hall]
              simp [booleanHammingWeight]
            omega
          have hmaximal' : ∀ bits,
              selected.sourceValue bits ≠ 0 →
              booleanHammingWeight bits ≤
              booleanHammingWeight residualPoint := by
            intro bits hbits
            have hsource : right.sourceValue
                (rotateAssignmentN (k + 1 - port.val)
                  (Fin.append (m := k + 1) (n := 1)
                    bits ![(1 : Fin 2)])) ≠ 0 := by
              change (caiFuActualFreeUnaryCapAfterRotation
                palette k (k + 1 - port.val) right onePin).sourceValue
                  bits ≠ 0 at hbits
              rw [caiFuActualFreeUnaryCapAfterRotation_delta
                palette k (k + 1 - port.val) right onePin
                  1 oneScalar honePin] at hbits
              exact (mul_ne_zero_iff.mp hbits).1
            have hsourceWeight :
                booleanHammingWeight
                  (rotateAssignmentN (k + 1 - port.val)
                    (Fin.append (m := k + 1) (n := 1)
                      bits ![(1 : Fin 2)])) =
                  booleanHammingWeight bits + 1 := by
              rw [booleanHammingWeight_rotateAssignmentN,
                booleanHammingWeight_append_one]
            have hle := hmaximal _ hsource
            rw [hsourceWeight] at hle
            omega
          obtain ⟨residualArity, residual, scalar,
            hpositive', hscalar, hresidualValue,
            hresidualUnique⟩ :=
            ih (k + 1) (by omega) selected residualPoint
              (by omega) hnotOnes' hnonzero' hmaximal'
          exact ⟨residualArity, residual, scalar,
            hpositive', hscalar,
            hresidualValue, hresidualUnique⟩

/-- If the all-ones table entry vanishes, an actual scaled left
one pin creates the opposite left zero pin through a pure
all-zero right boundary. -/
theorem caiFuActualFree_oneVacuum_leftZeroPin
    (palette : Palette F 2)
    (onePin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (oneScalar : F) (honeScalar : oneScalar ≠ 0)
    (honePin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then oneScalar else 0)
    (copyOne : CaiFuNamedLeftCopyOne palette)
    (copyTwo : CaiFuNamedLeftCopyTwo palette)
    (arity : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin arity => false))
    (nonzero : ∃ bits, right.sourceValue bits ≠ 0)
    (vacuumZero : right.sourceValue (fun _ => 1) = 0) :
    ∃ (zero_pin : PaletteFormalBoundary palette
        (fun _ : Fin 1 => true)) (scalar : F),
      scalar ≠ 0 ∧
      ∀ state : Fin 2,
        zero_pin.sourceValue ![state] =
          if state = 0 then scalar else 0 := by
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
  obtain ⟨point, hpoint, hmaxWeight⟩ :=
    Finset.mem_image.mp (Finset.max'_mem weights hweights)
  have hpointNZ : right.sourceValue point ≠ 0 :=
    (Finset.mem_filter.mp hpoint).2
  have hmaximal (bits : Fin arity → Fin 2)
      (hbits : right.sourceValue bits ≠ 0) :
      booleanHammingWeight bits ≤ booleanHammingWeight point := by
    have hmember : booleanHammingWeight bits ∈ weights :=
      Finset.mem_image.mpr
        ⟨bits, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hbits⟩, rfl⟩
    rw [hmaxWeight]
    exact Finset.le_max' weights _ hmember
  have hpositive : 0 < arity := by
    by_contra hnot
    have hzero : arity = 0 := by omega
    subst hzero
    have hpointOne : point = fun _ => 1 := by
      funext i
      exact i.elim0
    exact hpointNZ (by rw [hpointOne]; exact vacuumZero)
  have hnotOnes : point ≠ fun _ => 1 := by
    intro hall
    exact hpointNZ (by rw [hall]; exact vacuumZero)
  obtain ⟨residualArity, residual, scalar,
    hpositive', hscalar, hvalue, honly⟩ :=
    caiFuActualFree_maximumSupport_oneCapSchedule
      palette onePin oneScalar honeScalar honePin
      arity right point hpositive hnotOnes hpointNZ hmaximal
  obtain ⟨rightUnary, hrightZero, hrightOne⟩ :=
    caiFuActualPureZero_traceToRightPin
      palette copyOne residualArity hpositive' residual
      scalar hvalue honly
  let zero_pin := turnOneNegativePort palette rightUnary
    copyTwo.boundary
  refine ⟨zero_pin, scalar, hscalar, ?_⟩
  intro state
  rw [caiFuNamedCopyTwo_turnRightUnary_value]
  fin_cases state
  · simpa using hrightZero
  · simpa using hrightOne

end SymPlGH.Bridge
