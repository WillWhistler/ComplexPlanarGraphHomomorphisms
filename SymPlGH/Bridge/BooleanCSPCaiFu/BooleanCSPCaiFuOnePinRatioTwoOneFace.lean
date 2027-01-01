module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOnePinRatioTwoLeftReadout
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualOneVacuumZeroPin
public import SymPlGH.Problem.Binary.BinaryAffineXorShift

/-!
# One-pin readout around a supported all-ones word

An actual scaled one pin fixes every one coordinate shared by a
selected word and the all-ones word. The surviving physical right
boundary has its two extreme entries equal to the selected value and
the all-ones value, up to one nonzero scalar. A literal left copy fan
reads them as a left unary.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement (binaryXor IsBinaryAffineSupport)

private theorem caiFuOneShift_insertNth {n : ℕ}
    (port : Fin (n + 1)) (state : Fin 2)
    (bits : Fin n → Fin 2) :
    binaryXor (port.insertNth state bits) (fun _ => 1) =
      port.insertNth (state + 1)
        (binaryXor bits (fun _ => 1)) := by
  symm
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · simp [binaryXor]
  · funext i
    simp only [binaryXor, Fin.removeNth_apply,
      Fin.insertNth_apply_succAbove]

private theorem caiFuOneShift_section
    {K : Type} {n : ℕ}
    (table : (Fin (n + 1) → Fin 2) → K)
    (port : Fin (n + 1)) (state : Fin 2)
    (bits : Fin n → Fin 2) :
    caiFuBooleanSectionAt
        (fun word => table (binaryXor word (fun _ => 1)))
        port state bits =
      caiFuBooleanSectionAt table port (state + 1)
        (binaryXor bits (fun _ => 1)) := by
  change table
      (binaryXor (port.insertNth state bits) (fun _ => 1)) =
    table (port.insertNth (state + 1)
      (binaryXor bits (fun _ => 1)))
  rw [caiFuOneShift_insertNth]

/-- The Boolean support tableau also works around an all-ones
vacuum. Complementing every input bit exchanges physical one
sections with the zero sections of the vacuum-one
tableau, while the copy trace is unchanged up to input permutation. -/
theorem caiFuBoolean_oneVacuum_selectedTrace_notScaled
    {K : Type} [Field K] [CharZero K] {n : ℕ}
    (table : (Fin (n + 1) → Fin 2) → K)
    (hboolean : ∀ word, table word = 0 ∨ table word = 1)
    (hones : table (fun _ => 1) = 1)
    (hnonaffine : ¬ IsBinaryAffineSupport ⟨n + 1, table⟩)
    (honeAffine : ∀ port : Fin (n + 1),
      IsBinaryAffineSupport
        ⟨n, caiFuBooleanSectionAt table port 1⟩)
    (htraceAffine : ∀ port : Fin (n + 1),
      IsBinaryAffineSupport
        ⟨n, fun bits =>
          caiFuBooleanSectionAt table port 0 bits +
          caiFuBooleanSectionAt table port 1 bits⟩) :
    ∃ port : Fin (n + 1),
      ¬ CaiFuScaledBooleanTable
        (fun bits =>
          caiFuBooleanSectionAt table port 0 bits +
          caiFuBooleanSectionAt table port 1 bits) := by
  let shifted : (Fin (n + 1) → Fin 2) → K :=
    fun word => table (binaryXor word (fun _ => 1))
  have hshiftAffine : ¬ IsBinaryAffineSupport ⟨n + 1, shifted⟩ := by
    intro h
    exact hnonaffine
      ((SymPlGH.GHStatement.isBinaryAffineSupport_xorShift_iff
        ⟨n + 1, table⟩ (fun _ => 1)).mp h)
  have hshiftOne : shifted (fun _ => 0) = 1 := by
    have hword : binaryXor (fun _ : Fin (n + 1) => 0)
        (fun _ => 1) = (fun _ => 1) := by
      funext i
      simp [binaryXor]
    change table (binaryXor (fun _ => 0) (fun _ => 1)) = 1
    rw [hword]
    exact hones
  have hpair : ∃ first second : Fin (n + 1) → Fin 2,
      shifted first ≠ 0 ∧ shifted second ≠ 0 ∧
      shifted (binaryXor first second) = 0 := by
    by_contra hnone
    have hclosed : ∀ first second,
        shifted first ≠ 0 → shifted second ≠ 0 →
        shifted (binaryXor first second) ≠ 0 := by
      intro first second hfirst hsecond hxor
      exact hnone ⟨first, second, hfirst, hsecond, hxor⟩
    exact hshiftAffine
      (IsBinaryAffineSupport.of_vacuum_xor
        ⟨n + 1, shifted⟩
        (by change shifted (fun _ => 0) ≠ 0
            rw [hshiftOne]
            exact one_ne_zero)
        hclosed)
  obtain ⟨first, second, hfirst, hsecond, hmissing⟩ := hpair
  have hfirstOne : shifted first = 1 :=
    (hboolean _).resolve_left hfirst
  have hsecondOne : shifted second = 1 :=
    (hboolean _).resolve_left hsecond
  have hshiftZeroAffine : ∀ port : Fin (n + 1),
      IsBinaryAffineSupport
        ⟨n, caiFuBooleanSectionAt shifted port 0⟩ := by
    intro port
    have h := (SymPlGH.GHStatement.isBinaryAffineSupport_xorShift_iff
      ⟨n, caiFuBooleanSectionAt table port 1⟩
      (fun _ => 1)).mpr (honeAffine port)
    change IsBinaryAffineSupport
      ⟨n, fun bits => caiFuBooleanSectionAt table port 1
        (binaryXor bits (fun _ => 1))⟩ at h
    have heq : caiFuBooleanSectionAt shifted port 0 =
        fun bits => caiFuBooleanSectionAt table port 1
          (binaryXor bits (fun _ => 1)) := by
      funext bits
      simpa [shifted] using
        (caiFuOneShift_section table port 0 bits)
    simpa only [heq] using h
  have hshiftTraceAffine : ∀ port : Fin (n + 1),
      IsBinaryAffineSupport
        ⟨n, fun bits =>
          caiFuBooleanSectionAt shifted port 0 bits +
          caiFuBooleanSectionAt shifted port 1 bits⟩ := by
    intro port
    have h := (SymPlGH.GHStatement.isBinaryAffineSupport_xorShift_iff
      ⟨n, fun bits =>
        caiFuBooleanSectionAt table port 0 bits +
        caiFuBooleanSectionAt table port 1 bits⟩
      (fun _ => 1)).mpr (htraceAffine port)
    change IsBinaryAffineSupport
      ⟨n, fun bits =>
        caiFuBooleanSectionAt table port 0
          (binaryXor bits (fun _ => 1)) +
        caiFuBooleanSectionAt table port 1
          (binaryXor bits (fun _ => 1))⟩ at h
    have heq : (fun bits =>
        caiFuBooleanSectionAt shifted port 0 bits +
        caiFuBooleanSectionAt shifted port 1 bits) =
        fun bits =>
          caiFuBooleanSectionAt table port 0
            (binaryXor bits (fun _ => 1)) +
          caiFuBooleanSectionAt table port 1
            (binaryXor bits (fun _ => 1)) := by
      funext bits
      rw [caiFuOneShift_section, caiFuOneShift_section]
      simp [add_comm]
    simpa only [heq] using h
  obtain ⟨port, hnot⟩ :=
    caiFuBoolean_vacuumOne_selectedTrace_notScaled
      shifted (fun word => hboolean _)
      hshiftOne first second hfirstOne hsecondOne
      hmissing hshiftZeroAffine hshiftTraceAffine
  refine ⟨port, ?_⟩
  intro hscaled
  obtain ⟨scalar, hscalar, hvalues⟩ := hscaled
  apply hnot
  refine ⟨scalar, hscalar, ?_⟩
  intro bits
  have hflip :=
    hvalues (binaryXor bits (fun _ : Fin n => 1))
  simpa [shifted, caiFuOneShift_section, add_comm] using hflip

/-- Physical one-coordinate caps retain the selected value at the
all-zero residual word and the original all-ones value at the
all-ones residual word. The residual has positive arity and no more
ports than the original source. -/
theorem caiFuActualFree_onePinFace
    {F : Type} [Field F]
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
      point ≠ (fun _ => 1) →
      ∃ (width : ℕ)
        (residual : PaletteFormalBoundary palette
          (fun _ : Fin width => false)) (scale : F),
        0 < width ∧ width ≤ arity ∧ scale ≠ 0 ∧
        residual.sourceValue (fun _ => 0) =
          right.sourceValue point * scale ∧
        residual.sourceValue (fun _ => 1) =
          right.sourceValue (fun _ => 1) * scale := by
  intro arity
  induction arity using Nat.strong_induction_on with
  | ind arity ih =>
    intro right point hnotOnes
    have hlt :=
      booleanHammingWeight_lt_arity_of_ne_ones point hnotOnes
    by_cases hzeros : point = fun _ => 0
    · refine ⟨arity, right, 1, by omega, le_refl _,
        one_ne_zero, ?_, ?_⟩
      · simp [hzeros]
      · simp
    · cases arity with
      | zero => omega
      | succ arity =>
        have hport : ∃ port : Fin (arity + 1),
            point port = 1 := by
          by_contra hnone
          apply hzeros
          funext port
          have hne : point port ≠ 1 := by
            intro hone
            exact hnone ⟨port, hone⟩
          omega
        obtain ⟨port, hone⟩ := hport
        cases arity with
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
          let steps := k + 1 - port.val
          let selected := caiFuActualFreeUnaryCapAfterRotation
            palette k steps right onePin
          have hpointValue : selected.sourceValue residualPoint =
              right.sourceValue point * oneScalar := by
            rw [caiFuActualFreeUnaryCapAfterRotation_delta
              palette k steps right onePin 1 oneScalar honePin,
              hrestore]
          have hallAppend : Fin.append (m := k + 1) (n := 1)
              (fun _ => (1 : Fin 2)) ![(1 : Fin 2)] =
              (fun _ : Fin (k + 2) => (1 : Fin 2)) := by
            funext index
            refine Fin.addCases (fun _ => ?_) (fun _ => ?_) index <;>
              simp
          have hallRotate : rotateAssignmentN steps
              (Fin.append (m := k + 1) (n := 1)
                (fun _ => (1 : Fin 2)) ![(1 : Fin 2)]) =
              (fun _ : Fin (k + 2) => (1 : Fin 2)) := by
            rw [hallAppend, rotateAssignmentN_eq_iterate]
            rfl
          have honeValue :
              selected.sourceValue (fun _ => 1) =
                right.sourceValue (fun _ => 1) * oneScalar := by
            rw [caiFuActualFreeUnaryCapAfterRotation_delta
              palette k steps right onePin 1 oneScalar honePin,
              hallRotate]
          have hweight :
              booleanHammingWeight residualPoint + 1 =
                booleanHammingWeight point := by
            have h := booleanHammingWeight_rotateAssignmentN
              steps (Fin.append (m := k + 1) (n := 1)
                residualPoint ![(1 : Fin 2)])
            rw [hrestore, booleanHammingWeight_append_one] at h
            exact h.symm
          have hnotOnes' : residualPoint ≠ fun _ => 1 := by
            intro hall
            have hfull : booleanHammingWeight residualPoint =
                k + 1 := by
              rw [hall]
              simp [booleanHammingWeight]
            omega
          obtain ⟨width, residual, scale, hpositive, hwidth,
            hscale, hzero, hone⟩ :=
            ih (k + 1) (by omega)
              selected residualPoint hnotOnes'
          refine ⟨width, residual, oneScalar * scale,
            hpositive, by omega,
            mul_ne_zero honeScalar hscale, ?_, ?_⟩
          · calc
              residual.sourceValue (fun _ => 0) =
                  selected.sourceValue residualPoint * scale := hzero
              _ = right.sourceValue point *
                  (oneScalar * scale) := by rw [hpointValue]; ring
          · calc
              residual.sourceValue (fun _ => 1) =
                  selected.sourceValue (fun _ => 1) * scale := hone
              _ = right.sourceValue (fun _ => 1) *
                  (oneScalar * scale) := by rw [honeValue]; ring

/-- The literal left equality fan reads the two remaining extreme
entries after the actual one-pin face. -/
theorem caiFuActualFree_oneFace_copyReadout
    {F : Type} [Field F]
    (palette : Palette F 2)
    (onePin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (oneScalar : F) (honeScalar : oneScalar ≠ 0)
    (honePin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then oneScalar else 0)
    (arity : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin arity => false))
    (point : Fin arity → Fin 2)
    (hpoint : point ≠ fun _ => 1)
    (gate : ∀ width : ℕ, width ≤ arity →
      CaiFuCopyReadoutGateResource palette width) :
    ∃ (leftUnary : PaletteFormalBoundary palette
        (fun _ : Fin 1 => true)) (scale : F),
      scale ≠ 0 ∧
      leftUnary.sourceValue ![(0 : Fin 2)] =
        right.sourceValue point * scale ∧
      leftUnary.sourceValue ![(1 : Fin 2)] =
        right.sourceValue (fun _ => 1) * scale := by
  obtain ⟨width, residual, scale, _, hwidth, hscale,
    hpointValue, honeValue⟩ :=
    caiFuActualFree_onePinFace palette onePin oneScalar
      honeScalar honePin arity right point hpoint
  let leftUnary := caiFuActualParityReadoutBoundary palette width
    (gate width hwidth).boundary residual
  refine ⟨leftUnary, scale, hscale, ?_, ?_⟩
  · rw [(gate width hwidth).actualReadout_value]
    exact hpointValue
  · rw [(gate width hwidth).actualReadout_value]
    exact honeValue

/-- The supported all-ones arm yields a literal left unary with
ratio two or one half from one actual scaled one pin. -/
theorem caiFuActualFree_onePin_ratioTwo_leftReadout
    (P : Presentation 2)
    (onePin : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => true))
    (oneScalar : P.K) (honeScalar : oneScalar ≠ 0)
    (honePin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then oneScalar else 0)
    (arity : ℕ)
    (right : PaletteFormalBoundary P.palette
      (fun _ : Fin arity => false))
    (gate : ∀ width : ℕ, width ≤ arity →
      CaiFuCopyReadoutGateResource P.palette width)
    (hones : right.sourceValue (fun _ => 1) ≠ 0)
    (hpair : DistinctNonzeroValueSupport right.sourceValue)
    (hratio : CaiFuRatioTwoNonzero right.sourceValue) :
    CaiFuOnePinRatioTwoLeftTerminal P := by
  haveI : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  obtain ⟨first, second, hfirst, hsecond, hdistinct⟩ := hpair
  have hchoice : ∃ point : Fin arity → Fin 2,
      right.sourceValue point ≠ 0 ∧
      right.sourceValue point ≠ right.sourceValue (fun _ => 1) := by
    by_cases hfirstOnes :
        right.sourceValue first = right.sourceValue (fun _ => 1)
    · refine ⟨second, hsecond, ?_⟩
      intro hsecondOnes
      exact hdistinct (hfirstOnes.trans hsecondOnes.symm)
    · exact ⟨first, hfirst, hfirstOnes⟩
  obtain ⟨point, hpoint, hdiff⟩ := hchoice
  have hnotOnes : point ≠ fun _ => 1 := by
    intro heq
    exact hdiff (by rw [heq])
  obtain ⟨leftUnary, scale, hscale, hreadZero, hreadOne⟩ :=
    caiFuActualFree_oneFace_copyReadout
      P.palette onePin oneScalar honeScalar honePin
      arity right point hnotOnes gate
  let a := right.sourceValue point * scale
  let w := right.sourceValue (fun _ => 1) /
    right.sourceValue point
  have ha : a ≠ 0 := mul_ne_zero hpoint hscale
  have hwzero : w ≠ 0 := div_ne_zero hones hpoint
  have hwone : w ≠ 1 := by
    intro equal
    exact hdiff ((div_eq_one_iff_eq hpoint).mp equal).symm
  have hwratio : w = 2 ∨ 2 * w = 1 := by
    rcases hratio point (fun _ => 1) hpoint hones hdiff with h | h
    · left
      dsimp [w]
      rw [h]
      field_simp [hpoint]
    · right
      dsimp [w]
      rw [h]
      field_simp [hones]
  have hwfourth : w ^ 4 ≠ 1 := by
    rcases hwratio with h | h
    · rw [h]
      norm_num
    · have half : w = (1 / 2 : P.K) := by
        apply (mul_left_cancel₀ (by norm_num : (2 : P.K) ≠ 0))
        simpa using h
      rw [half]
      norm_num
  refine ⟨leftUnary, a, w, ha, hwzero, hwone,
    hwfourth, hwratio, ?_⟩
  intro state
  fin_cases state
  · simpa [a] using hreadZero
  · change leftUnary.sourceValue ![(1 : Fin 2)] = a * w
    rw [hreadOne]
    dsimp [a, w]
    field_simp [hpoint]

end SymPlGH.Bridge
