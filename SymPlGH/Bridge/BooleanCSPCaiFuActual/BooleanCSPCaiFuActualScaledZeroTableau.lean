module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualScaledZeroRatioTwoQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualTableauRatioTwoDescent

/-!
# Ratio-two tableau with an actual scaled zero pin

The zero section uses an arbitrary physical left zero pin. Its
scalar is tracked through each child, while affine support is tested
through the nonzero-scalar equivalence. The terminal query targets
the unchanged original palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Reduction.Exact
open SymPlGH.GHStatement (IsBinaryAffineSupport binaryXor
  exists_tripleXor_witness_of_nonaffineSupport)

/-- Capping a scaled Boolean source by a scaled actual zero pin
retains a nonzero common scale. -/
theorem caiFuActualOrderedScaledZeroSection_scaledBoolean
    (P : Presentation 2) (k : ℕ)
    (source : PaletteFormalBoundary P.palette
      (fun _ : Fin (k + 2) => false))
    (zero_pin : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => true))
    (zeroScalar : P.K) (hzeroScalar : zeroScalar ≠ 0)
    (hzero : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (port : Fin (k + 2))
    (hscaled : CaiFuScaledBooleanTable source.sourceValue) :
    CaiFuScaledBooleanTable
      (caiFuActualOrderedScaledZeroSection
        k source zero_pin port).sourceValue := by
  obtain ⟨scalar, hscalar, hvalues⟩ := hscaled
  refine ⟨scalar * zeroScalar,
    mul_ne_zero hscalar hzeroScalar, ?_⟩
  intro bits
  rw [caiFuActualOrderedScaledZeroSection_value
    k source zero_pin zeroScalar hzero port bits]
  rcases hvalues (Fin.insertNth port 0 bits) with h | h
  · rw [h]
    exact Or.inl (zero_mul zeroScalar)
  · rw [h]
    exact Or.inr rfl

/-- One support step of the scaled Boolean tableau in the ratio-two case with an actual zero,
    producing a child boundary with one more port whose table is scaled Boolean with non-affine
    support. -/
theorem caiFuActual_scaledBoolean_supportStep_ratioTwo_actualZero
    (P : Presentation 2) (k : ℕ)
    (source : PaletteFormalBoundary P.palette
      (fun _ : Fin (k + 2) => false))
    (zero_pin : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => true))
    (zeroScalar : P.K) (hzeroScalar : zeroScalar ≠ 0)
    (hzero : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (onePin : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => true))
    (oneScalar : P.K) (honeScalar : oneScalar ≠ 0)
    (honePin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then oneScalar else 0)
    (copyOne : CaiFuNamedLeftCopyOne P.palette)
    (hscaled : CaiFuScaledBooleanTable source.sourceValue)
    (hnonaffine : ¬ IsBinaryAffineSupport
      ⟨k + 2, source.sourceValue⟩) :
    (∃ child : PaletteFormalBoundary P.palette
        (fun _ : Fin (k + 1) => false),
      CaiFuScaledBooleanTable child.sourceValue ∧
      ¬ IsBinaryAffineSupport ⟨k + 1, child.sourceValue⟩) ∨
      CaiFuPhysicalRatioTwoTerminal P := by
  classical
  obtain ⟨scalar, hscalar, hboolean, hnonzero⟩ :=
    caiFuScaledBoolean_normalized source.sourceValue hscaled
  let normalized : (Fin (k + 2) → Fin 2) → P.K :=
    fun bits => source.sourceValue bits / scalar
  have hnonaffineNormalized :
      ¬ IsBinaryAffineSupport ⟨k + 2, normalized⟩ := by
    intro haffine
    apply hnonaffine
    apply isBinaryAffineSupport_of_sameNonzero normalized
      source.sourceValue (fun bits => (hnonzero bits).symm)
    exact haffine
  have hnonempty : ∃ bits, normalized bits ≠ 0 :=
    caiFuNonaffineSupport_nonempty normalized hnonaffineNormalized
  obtain ⟨first, second, third, hfirst, hsecond, hthird,
      hmissing⟩ :=
    exists_tripleXor_witness_of_nonaffineSupport
      ⟨k + 2, normalized⟩ hnonempty hnonaffineNormalized
  have hfirstOne : normalized first = 1 :=
    (hboolean first).resolve_left hfirst
  have hsecondOne : normalized second = 1 :=
    (hboolean second).resolve_left hsecond
  have hthirdOne : normalized third = 1 :=
    (hboolean third).resolve_left hthird
  by_cases hz : ∃ port : Fin (k + 2),
      ¬ IsBinaryAffineSupport
        ⟨k + 1, (caiFuActualOrderedScaledZeroSection
          k source zero_pin port).sourceValue⟩
  · obtain ⟨port, hport⟩ := hz
    exact Or.inl ⟨caiFuActualOrderedScaledZeroSection
      k source zero_pin port,
      caiFuActualOrderedScaledZeroSection_scaledBoolean
        P k source zero_pin zeroScalar hzeroScalar hzero port hscaled, hport⟩
  by_cases ho : ∃ port : Fin (k + 2),
      ¬ IsBinaryAffineSupport
        ⟨k + 1, (caiFuActualOrderedOneSection
          k source onePin port).sourceValue⟩
  · obtain ⟨port, hport⟩ := ho
    exact Or.inl ⟨caiFuActualOrderedOneSection
      k source onePin port,
      caiFuActualOrderedOneSection_scaledBoolean
        P k source onePin oneScalar honeScalar honePin port hscaled,
      hport⟩
  by_cases ht : ∃ port : Fin (k + 2),
      ¬ IsBinaryAffineSupport
        ⟨k + 1, (caiFuActualOrderedCopyTrace
          k source copyOne port).sourceValue⟩
  · obtain ⟨port, hport⟩ := ht
    by_cases hscaledTrace : CaiFuScaledBooleanTable
        (caiFuActualOrderedCopyTrace
          k source copyOne port).sourceValue
    · exact Or.inl ⟨caiFuActualOrderedCopyTrace
        k source copyOne port, hscaledTrace, hport⟩
    · have hpair : DistinctNonzeroValueSupport
          (caiFuActualOrderedCopyTrace
            k source copyOne port).sourceValue :=
        (caiFu_not_scaledBooleanTable_iff _).mp hscaledTrace
      have hratio := caiFuActualOrderedCopyTrace_ratioTwo
        P k source copyOne port hscaled
      exact Or.inr (by
        simpa only [CaiFuPhysicalRatioTwoTerminal] using
          (caiFuActualScaledPins_distinctValues_ratioTwoQuery
            P zero_pin onePin zeroScalar oneScalar
            hzeroScalar honeScalar hzero honePin copyOne
            (k + 1) (caiFuActualOrderedCopyTrace
              k source copyOne port) hpair hratio))
  have hsectionAffine : ∀ port : Fin (k + 2),
      ∀ state : Fin 2,
        IsBinaryAffineSupport
          ⟨k + 1, caiFuBooleanSectionAt normalized port state⟩ := by
    intro port state
    fin_cases state
    · have hphysical : IsBinaryAffineSupport
          ⟨k + 1, (caiFuActualOrderedScaledZeroSection
            k source zero_pin port).sourceValue⟩ := by
        by_contra hnot
        exact hz ⟨port, hnot⟩
      apply isBinaryAffineSupport_of_sameNonzero
        (caiFuActualOrderedScaledZeroSection
          k source zero_pin port).sourceValue
        (caiFuBooleanSectionAt normalized port 0)
      · intro bits
        rw [caiFuActualOrderedScaledZeroSection_value
          k source zero_pin zeroScalar hzero port bits]
        exact (mul_ne_zero_iff_right hzeroScalar).trans
          (hnonzero _)
      · exact hphysical
    · have hphysical : IsBinaryAffineSupport
          ⟨k + 1, (caiFuActualOrderedOneSection
            k source onePin port).sourceValue⟩ := by
        by_contra hnot
        exact ho ⟨port, hnot⟩
      have hsource : IsBinaryAffineSupport
          ⟨k + 1, caiFuBooleanSectionAt source.sourceValue port 1⟩ :=
        (caiFuActualOrderedOneSection_affineSupport_iff
          k source onePin oneScalar honeScalar honePin port).mp hphysical
      apply isBinaryAffineSupport_of_sameNonzero
        (caiFuBooleanSectionAt source.sourceValue port 1)
        (caiFuBooleanSectionAt normalized port 1)
      · intro bits
        exact hnonzero _
      · exact hsource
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
  have hchar : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  obtain ⟨port, hnotScaled⟩ :=
    @caiFuBoolean_zeroVacuum_selectedTrace_notScaled P.K _ hchar (k + 1)
      normalized (fun bits => hboolean bits)
      first second third hfirstOne hsecondOne hthirdOne
      hmissing hsectionAffine htraceAffine
  have hpairNormalized :=
    (caiFu_not_scaledBooleanTable_iff
      (fun bits =>
        caiFuBooleanSectionAt normalized port 0 bits +
          caiFuBooleanSectionAt normalized port 1 bits)).mp hnotScaled
  obtain ⟨u, v, hu, hv, hdiff⟩ := hpairNormalized
  have htrace (bits : Fin (k + 1) → Fin 2) :
      (caiFuActualOrderedCopyTrace
        k source copyOne port).sourceValue bits =
      (caiFuBooleanSectionAt normalized port 0 bits +
        caiFuBooleanSectionAt normalized port 1 bits) * scalar := by
    rw [caiFuActualOrderedCopyTrace_value]
    dsimp [caiFuBooleanSectionAt, normalized]
    rw [← add_div]
    field_simp [hscalar]
  have hpairPhysical : DistinctNonzeroValueSupport
      (caiFuActualOrderedCopyTrace
        k source copyOne port).sourceValue := by
    refine ⟨u, v, ?_, ?_, ?_⟩
    · rw [htrace]
      exact mul_ne_zero hu hscalar
    · rw [htrace]
      exact mul_ne_zero hv hscalar
    · rw [htrace, htrace]
      intro heq
      exact hdiff (mul_right_cancel₀ hscalar heq)
  exact Or.inr (by
    have hratio := caiFuActualOrderedCopyTrace_ratioTwo
      P k source copyOne port hscaled
    simpa only [CaiFuPhysicalRatioTwoTerminal] using
      (caiFuActualScaledPins_distinctValues_ratioTwoQuery
        P zero_pin onePin zeroScalar oneScalar
        hzeroScalar honeScalar hzero honePin copyOne
        (k + 1) (caiFuActualOrderedCopyTrace k source copyOne port)
        hpairPhysical hratio))

/-- A scaled-Boolean actual right boundary with nonaffine support
reaches a projective unary of exact ratio two or one half. All
recursive physical children retain a nonzero Boolean scale. -/
theorem caiFuActual_scaledBoolean_nonaffineSupport_ratioTwoTerminal_actualZero
    (P : Presentation 2)
    (zero_pin : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => true))
    (zeroScalar : P.K) (hzeroScalar : zeroScalar ≠ 0)
    (hzero : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (onePin : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => true))
    (oneScalar : P.K) (honeScalar : oneScalar ≠ 0)
    (honePin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then oneScalar else 0)
    (copyOne : CaiFuNamedLeftCopyOne P.palette) :
    ∀ (arity : ℕ)
      (source : PaletteFormalBoundary P.palette
        (fun _ : Fin arity => false)),
      CaiFuScaledBooleanTable source.sourceValue →
      ¬ IsBinaryAffineSupport ⟨arity, source.sourceValue⟩ →
      CaiFuPhysicalRatioTwoTerminal P := by
  intro arity
  induction arity using Nat.strong_induction_on with
  | ind arity ih =>
    intro source hscaled hnonaffine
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
        rcases caiFuActual_scaledBoolean_supportStep_ratioTwo_actualZero
            P k source zero_pin zeroScalar hzeroScalar hzero
            onePin oneScalar honeScalar honePin
            copyOne hscaled hnonaffine with
          ⟨child, hscaledChild, hchild⟩ | hterminal
        · exact ih (k + 1) (by omega) child
            hscaledChild hchild
        · exact hterminal


end SymPlGH.Bridge
