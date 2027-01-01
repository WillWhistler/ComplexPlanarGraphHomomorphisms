module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFreeZeroReadout
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFreeZeroRightReturn
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualTableauRatioTwo
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualScaledZeroTableau

/-!
# One-zero-pin ratio-two readout on the left shore

When a right table has nonzero vacuum and two distinct nonzero values,
one actual zero pin fixes the zero coordinates of a selected word.
The physical copy fan reads the two remaining extreme values as a
left unary. A right equality wire is needed only to return this unary
to the constraint shore; the construction here does not assume one.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsBinaryAffineSupport binaryXor)

/-- A physical left unary with the exact non-fourth-root ratio produced
by the one-zero-pin Boolean tableau. -/
def CaiFuOnePinRatioTwoLeftTerminal (P : Presentation 2) : Prop :=
  ∃ (leftUnary : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => true)) (a w : P.K),
    a ≠ 0 ∧ w ≠ 0 ∧ w ≠ 1 ∧ w ^ 4 ≠ 1 ∧
      (w = 2 ∨ 2 * w = 1) ∧
      ∀ state : Fin 2,
        leftUnary.sourceValue ![state] =
          a * (if state = 0 then 1 else w)

/-- The nonzero-vacuum arm of the one-pin Boolean tableau produces an
actual left unary with exact ratio `2` or `1/2`. The selected copy
gate is bounded by the original source arity. -/
theorem caiFuActualFree_zeroPin_ratioTwo_leftReadout
    (P : Presentation 2)
    (zero_pin : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => true))
    (zeroScalar : P.K) (hzeroScalar : zeroScalar ≠ 0)
    (hzeroPin : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (arity : ℕ)
    (right : PaletteFormalBoundary P.palette
      (fun _ : Fin arity => false))
    (gate : ∀ point : Fin arity → Fin 2,
      CaiFuCopyReadoutGateResource P.palette
        (booleanHammingWeight point))
    (hvacuum : right.sourceValue (fun _ => 0) ≠ 0)
    (hpair : DistinctNonzeroValueSupport right.sourceValue)
    (hratio : CaiFuRatioTwoNonzero right.sourceValue) :
    ∃ (point : Fin arity → Fin 2)
      (leftUnary : PaletteFormalBoundary P.palette
        (fun _ : Fin 1 => true)) (a w : P.K),
      0 < booleanHammingWeight point ∧
      a ≠ 0 ∧ w ≠ 0 ∧ w ≠ 1 ∧ w ^ 4 ≠ 1 ∧
      (w = 2 ∨ 2 * w = 1) ∧
      ∀ state : Fin 2,
        leftUnary.sourceValue ![state] =
          a * (if state = 0 then 1 else w) := by
  haveI : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  obtain ⟨first, second, hfirst, hsecond, hdistinct⟩ := hpair
  have hchoice : ∃ point : Fin arity → Fin 2,
      right.sourceValue point ≠ 0 ∧
      right.sourceValue point ≠ right.sourceValue (fun _ => 0) := by
    by_cases hfirstVacuum :
        right.sourceValue first = right.sourceValue (fun _ => 0)
    · refine ⟨second, hsecond, ?_⟩
      intro hsecondVacuum
      exact hdistinct (hfirstVacuum.trans hsecondVacuum.symm)
    · exact ⟨first, hfirst, hfirstVacuum⟩
  obtain ⟨point, hpoint, hdiff⟩ := hchoice
  have hpositive : 0 < booleanHammingWeight point :=
    booleanHammingWeight_pos_of_ne_zeroWord point
      (fun equal => hdiff (by rw [equal]))
  obtain ⟨leftUnary, scale, hscale, hreadZero, hreadOne⟩ :=
    caiFuActualFree_zeroFace_copyReadout P.palette
      zero_pin zeroScalar hzeroScalar hzeroPin arity right
      point hpositive (gate point)
  let a := right.sourceValue (fun _ => 0) * scale
  let w := right.sourceValue point /
    right.sourceValue (fun _ => 0)
  have ha : a ≠ 0 := mul_ne_zero hvacuum hscale
  have hwzero : w ≠ 0 := div_ne_zero hpoint hvacuum
  have hwone : w ≠ 1 := by
    intro equal
    exact hdiff ((div_eq_one_iff_eq hvacuum).mp equal)
  have hwratio : w = 2 ∨ 2 * w = 1 := by
    rcases hratio (fun _ => 0) point hvacuum hpoint hdiff.symm with h | h
    · left
      dsimp [w]
      rw [h]
      field_simp [hvacuum]
    · right
      dsimp [w]
      rw [h]
      field_simp [hpoint]
  have hwfourth : w ^ 4 ≠ 1 := by
    rcases hwratio with h | h
    · rw [h]
      norm_num
    · have half : w = (1 / 2 : P.K) := by
        apply (mul_left_cancel₀ (by norm_num : (2 : P.K) ≠ 0))
        simpa using h
      rw [half]
      norm_num
  refine ⟨point, leftUnary, a, w, hpositive, ha,
    hwzero, hwone, hwfourth, hwratio, ?_⟩
  intro state
  fin_cases state
  · simpa [a] using hreadZero
  · change leftUnary.sourceValue ![(1 : Fin 2)] = a * w
    rw [hreadOne]
    dsimp [a, w]
    field_simp [hvacuum]

/-- The copy trace retains a supported vacuum whenever the input is
a scaled Boolean table with supported vacuum. -/
theorem caiFuActualOrderedCopyTrace_vacuum_nonzero_of_scaledBoolean
    (P : Presentation 2) (k : ℕ)
    (source : PaletteFormalBoundary P.palette
      (fun _ : Fin (k + 2) => false))
    (copyOne : CaiFuNamedLeftCopyOne P.palette)
    (port : Fin (k + 2))
    (hscaled : CaiFuScaledBooleanTable source.sourceValue)
    (hvacuum : source.sourceValue (fun _ => 0) ≠ 0) :
    (caiFuActualOrderedCopyTrace k source copyOne port).sourceValue
      (fun _ => 0) ≠ 0 := by
  haveI : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  obtain ⟨scalar, hscalar, hvalues⟩ := hscaled
  have hsource : source.sourceValue (fun _ => 0) = scalar :=
    (hvalues (fun _ => 0)).resolve_left hvacuum
  rw [caiFuActualOrderedCopyTrace_value]
  have hzero := caiFuBooleanSectionAt_zeroVacuum
    source.sourceValue port
  change source.sourceValue
      (port.insertNth 0 (fun _ => 0)) =
        source.sourceValue (fun _ => 0) at hzero
  rw [hzero, hsource]
  rcases hvalues (Fin.insertNth port 1 (fun _ => 0)) with h | h
  · simp [h, hscalar]
  · rw [h]
    have htwo : (2 : P.K) ≠ 0 := by norm_num
    simpa [two_mul] using mul_ne_zero htwo hscalar

/-- One nonzero-vacuum tableau step needs only an actual scaled zero
pin. The trace either gives a smaller scaled Boolean nonaffine child
with supported vacuum, or its distinct values give a physical left
unary of ratio two or one half. -/
theorem caiFuActual_scaledBoolean_vacuumOne_onePinStep
    (P : Presentation 2) (k : ℕ)
    (source : PaletteFormalBoundary P.palette
      (fun _ : Fin (k + 2) => false))
    (zero_pin : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => true))
    (zeroScalar : P.K) (hzeroScalar : zeroScalar ≠ 0)
    (hzeroPin : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (copyOne : CaiFuNamedLeftCopyOne P.palette)
    (gate : ∀ point : Fin (k + 1) → Fin 2,
      CaiFuCopyReadoutGateResource P.palette
        (booleanHammingWeight point))
    (hscaled : CaiFuScaledBooleanTable source.sourceValue)
    (hvacuum : source.sourceValue (fun _ => 0) ≠ 0)
    (hnonaffine : ¬ IsBinaryAffineSupport
      ⟨k + 2, source.sourceValue⟩) :
    (∃ child : PaletteFormalBoundary P.palette
        (fun _ : Fin (k + 1) => false),
      CaiFuScaledBooleanTable child.sourceValue ∧
      child.sourceValue (fun _ => 0) ≠ 0 ∧
      ¬ IsBinaryAffineSupport ⟨k + 1, child.sourceValue⟩) ∨
      CaiFuOnePinRatioTwoLeftTerminal P := by
  classical
  obtain ⟨scalar, hscalar, hboolean, hnonzero⟩ :=
    caiFuScaledBoolean_normalized source.sourceValue hscaled
  let normalized : (Fin (k + 2) → Fin 2) → P.K :=
    fun bits => source.sourceValue bits / scalar
  have hnonaffineNormalized :
      ¬ IsBinaryAffineSupport ⟨k + 2, normalized⟩ := by
    intro haffine
    exact hnonaffine (isBinaryAffineSupport_of_sameNonzero
      normalized source.sourceValue
      (fun bits => (hnonzero bits).symm) haffine)
  have hnormalVacuum : normalized (fun _ => 0) = 1 :=
    (hboolean (fun _ => 0)).resolve_left
      (div_ne_zero hvacuum hscalar)
  have hpair : ∃ first second : Fin (k + 2) → Fin 2,
      normalized first ≠ 0 ∧ normalized second ≠ 0 ∧
      normalized (binaryXor first second) = 0 := by
    by_contra hnone
    have hclosed : ∀ first second,
        normalized first ≠ 0 → normalized second ≠ 0 →
        normalized (binaryXor first second) ≠ 0 := by
      intro first second hfirst hsecond hxor
      exact hnone ⟨first, second, hfirst, hsecond, hxor⟩
    exact hnonaffineNormalized
      (IsBinaryAffineSupport.of_vacuum_xor
        ⟨k + 2, normalized⟩
        (by change normalized (fun _ => 0) ≠ 0
            rw [hnormalVacuum]
            exact one_ne_zero)
        hclosed)
  obtain ⟨first, second, hfirst, hsecond, hmissing⟩ := hpair
  have hfirstOne : normalized first = 1 :=
    (hboolean first).resolve_left hfirst
  have hsecondOne : normalized second = 1 :=
    (hboolean second).resolve_left hsecond
  have terminal (port : Fin (k + 2))
      (hnot : ¬ CaiFuScaledBooleanTable
        (caiFuActualOrderedCopyTrace
          k source copyOne port).sourceValue) :
      CaiFuOnePinRatioTwoLeftTerminal P := by
    let trace := caiFuActualOrderedCopyTrace k source copyOne port
    have hpairTrace : DistinctNonzeroValueSupport trace.sourceValue :=
      (caiFu_not_scaledBooleanTable_iff trace.sourceValue).mp hnot
    have htraceVacuum : trace.sourceValue (fun _ => 0) ≠ 0 :=
      caiFuActualOrderedCopyTrace_vacuum_nonzero_of_scaledBoolean
        P k source copyOne port hscaled hvacuum
    have hratio : CaiFuRatioTwoNonzero trace.sourceValue :=
      caiFuActualOrderedCopyTrace_ratioTwo
        P k source copyOne port hscaled
    obtain ⟨point, unary, a, w, _, ha, hw0, hw1, hw4,
      hwratio, htable⟩ :=
      caiFuActualFree_zeroPin_ratioTwo_leftReadout
        P zero_pin zeroScalar hzeroScalar hzeroPin
        (k + 1) trace gate htraceVacuum hpairTrace hratio
    exact ⟨unary, a, w, ha, hw0, hw1, hw4, hwratio, htable⟩
  by_cases hz : ∃ port : Fin (k + 2),
      ¬ IsBinaryAffineSupport
        ⟨k + 1, (caiFuActualOrderedScaledZeroSection
          k source zero_pin port).sourceValue⟩
  · obtain ⟨port, hnonaffineChild⟩ := hz
    let child := caiFuActualOrderedScaledZeroSection
      k source zero_pin port
    have hchildVacuum : child.sourceValue (fun _ => 0) ≠ 0 := by
      rw [caiFuActualOrderedScaledZeroSection_value
        k source zero_pin zeroScalar hzeroPin port]
      have hzero := caiFuBooleanSectionAt_zeroVacuum
        source.sourceValue port
      change source.sourceValue
          (port.insertNth 0 (fun _ => 0)) =
            source.sourceValue (fun _ => 0) at hzero
      rw [hzero]
      exact mul_ne_zero hvacuum hzeroScalar
    exact Or.inl ⟨child,
      caiFuActualOrderedScaledZeroSection_scaledBoolean
        P k source zero_pin zeroScalar hzeroScalar hzeroPin
        port hscaled,
      hchildVacuum, hnonaffineChild⟩
  by_cases ht : ∃ port : Fin (k + 2),
      ¬ IsBinaryAffineSupport
        ⟨k + 1, (caiFuActualOrderedCopyTrace
          k source copyOne port).sourceValue⟩
  · obtain ⟨port, hnonaffineTrace⟩ := ht
    by_cases hscaledTrace : CaiFuScaledBooleanTable
        (caiFuActualOrderedCopyTrace
          k source copyOne port).sourceValue
    · exact Or.inl ⟨caiFuActualOrderedCopyTrace
        k source copyOne port, hscaledTrace,
        caiFuActualOrderedCopyTrace_vacuum_nonzero_of_scaledBoolean
          P k source copyOne port hscaled hvacuum,
        hnonaffineTrace⟩
    · exact Or.inr (terminal port hscaledTrace)
  have hzeroAffine : ∀ port : Fin (k + 2),
      IsBinaryAffineSupport
        ⟨k + 1, caiFuBooleanSectionAt normalized port 0⟩ := by
    intro port
    have hphysical : IsBinaryAffineSupport
        ⟨k + 1, (caiFuActualOrderedScaledZeroSection
          k source zero_pin port).sourceValue⟩ := by
      by_contra hnot
      exact hz ⟨port, hnot⟩
    have hsource : IsBinaryAffineSupport
        ⟨k + 1, caiFuBooleanSectionAt
          source.sourceValue port 0⟩ :=
      (caiFuActualOrderedScaledZeroSection_affineSupport_iff
        k source zero_pin zeroScalar hzeroScalar hzeroPin port).mp
        hphysical
    exact isBinaryAffineSupport_of_sameNonzero
      (caiFuBooleanSectionAt source.sourceValue port 0)
      (caiFuBooleanSectionAt normalized port 0)
      (fun bits => hnonzero _) hsource
  have htraceAffine : ∀ port : Fin (k + 2),
      IsBinaryAffineSupport
        ⟨k + 1, fun bits =>
          caiFuBooleanSectionAt normalized port 0 bits +
          caiFuBooleanSectionAt normalized port 1 bits⟩ := by
    intro port
    have hphysical : IsBinaryAffineSupport
        ⟨k + 1, (caiFuActualOrderedCopyTrace
          k source copyOne port).sourceValue⟩ := by
      by_contra hnot
      exact ht ⟨port, hnot⟩
    apply isBinaryAffineSupport_of_sameNonzero
      (caiFuActualOrderedCopyTrace k source copyOne port).sourceValue
      (fun bits =>
        caiFuBooleanSectionAt normalized port 0 bits +
        caiFuBooleanSectionAt normalized port 1 bits)
    · intro bits
      have htrace :
          (caiFuActualOrderedCopyTrace
            k source copyOne port).sourceValue bits =
          (caiFuBooleanSectionAt normalized port 0 bits +
            caiFuBooleanSectionAt normalized port 1 bits) * scalar := by
        rw [caiFuActualOrderedCopyTrace_value]
        dsimp [caiFuBooleanSectionAt, normalized]
        rw [← add_div]
        field_simp [hscalar]
      rw [htrace]
      exact mul_ne_zero_iff_right hscalar
    · exact hphysical
  haveI : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  obtain ⟨port, hnotNormalized⟩ :=
    caiFuBoolean_vacuumOne_selectedTrace_notScaled
      normalized (fun bits => hboolean bits)
      hnormalVacuum first second hfirstOne hsecondOne
      hmissing hzeroAffine htraceAffine
  have hnotPhysical : ¬ CaiFuScaledBooleanTable
      (caiFuActualOrderedCopyTrace
        k source copyOne port).sourceValue := by
    intro hscaledPhysical
    obtain ⟨physicalScalar, hphysicalScalar, hphysicalValues⟩ :=
      hscaledPhysical
    apply hnotNormalized
    refine ⟨physicalScalar / scalar,
      div_ne_zero hphysicalScalar hscalar, ?_⟩
    intro bits
    have htrace :
        (caiFuActualOrderedCopyTrace
          k source copyOne port).sourceValue bits =
        (caiFuBooleanSectionAt normalized port 0 bits +
          caiFuBooleanSectionAt normalized port 1 bits) * scalar := by
      rw [caiFuActualOrderedCopyTrace_value]
      dsimp [caiFuBooleanSectionAt, normalized]
      rw [← add_div]
      field_simp [hscalar]
    rcases hphysicalValues bits with h | h
    · left
      apply (mul_eq_zero_iff_right hscalar).mp
      rw [← htrace, h]
    · right
      apply (mul_right_cancel₀ hscalar)
      rw [← htrace, h]
      field_simp [hscalar]
  exact Or.inr (terminal port hnotPhysical)

/-- Strong arity descent for the supported-vacuum arm of Cai–Fu's
one-pin Boolean tableau. Every recursive child retains the supported
vacuum; the final physical unary is on the left shore and has ratio
two or one half. The equality fan catalog is needed only up to the
initial source arity. -/
theorem caiFuActual_scaledBoolean_vacuumOne_onePinLeftTerminal
    (P : Presentation 2)
    (zero_pin : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => true))
    (zeroScalar : P.K) (hzeroScalar : zeroScalar ≠ 0)
    (hzeroPin : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (copyOne : CaiFuNamedLeftCopyOne P.palette)
    (bound : ℕ)
    (gate : ∀ m : ℕ, m ≤ bound →
      ∀ point : Fin m → Fin 2,
        CaiFuCopyReadoutGateResource P.palette
          (booleanHammingWeight point)) :
    ∀ (arity : ℕ) (_hle : arity ≤ bound)
      (source : PaletteFormalBoundary P.palette
        (fun _ : Fin arity => false)),
      CaiFuScaledBooleanTable source.sourceValue →
      source.sourceValue (fun _ => 0) ≠ 0 →
      ¬ IsBinaryAffineSupport ⟨arity, source.sourceValue⟩ →
      CaiFuOnePinRatioTwoLeftTerminal P := by
  intro arity
  induction arity using Nat.strong_induction_on with
  | ind arity ih =>
    intro hle source hscaled hvacuum hnonaffine
    cases arity with
    | zero =>
      exact False.elim (hnonaffine
        (caiFuNullaryTable_affineSupport source.sourceValue))
    | succ arity =>
      cases arity with
      | zero =>
        exact False.elim (hnonaffine
          (caiFuUnaryTable_affineSupport source.sourceValue))
      | succ k =>
        rcases caiFuActual_scaledBoolean_vacuumOne_onePinStep
            P k source zero_pin zeroScalar hzeroScalar hzeroPin
            copyOne (gate (k + 1) (by omega))
            hscaled hvacuum hnonaffine with
          ⟨child, hscaledChild, hvacuumChild, hchild⟩ |
            hterminal
        · exact ih (k + 1) (by omega) (by omega)
            child hscaledChild hvacuumChild hchild
        · exact hterminal

/-- A supplied actual right equality turns the terminal left unary
back to the right shore and pays its scale in one source query. -/
theorem CaiFuOnePinRatioTwoLeftTerminal.right_query
    (P : Presentation 2)
    (terminal : CaiFuOnePinRatioTwoLeftTerminal P)
    (rightEquality : PaletteFormalBoundary P.palette
      (fun _ : Fin 2 => false))
    (hequality : ∀ x y : Fin 2,
      rightEquality.sourceValue ![x, y] =
        if x = y then 1 else 0) :
    CaiFuPhysicalRatioTwoTerminal P := by
  obtain ⟨left, a, w, ha, hw0, hw1, hw4,
    hwratio, htable⟩ := terminal
  let right := turnOnePositivePort P.palette left rightEquality
  have hright (state : Fin 2) :
      right.sourceValue ![state] =
        a * (if state = 0 then 1 else w) := by
    rw [caiFuLeftUnary_throughRightEquality_value
      P.palette left rightEquality hequality state]
    exact htable state
  let query :=
    caiFuScaledRightUnaryStructuredFiniteQuery P right a w ha hright
  refine ⟨right, a, w, query, ha, hw0, hw1, hw4,
    hwratio, hright, ?_⟩
  intro input
  exact caiFuScaledRightUnaryStructuredFiniteQuery_oneQuery
    P right a w ha hright input

end SymPlGH.Bridge
