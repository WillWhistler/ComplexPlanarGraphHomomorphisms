module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOnePinRatioTwoOneFace

/-!
# Supported all-ones tableau with one actual one pin

The complemented Boolean support argument selects only ordered one
sections and copy traces. Both are physical boundaries built from
the original palette. Every recursive child keeps a supported
all-ones word, and the first non-Boolean trace gives the actual left
ratio-two unary from the one-pin face.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsBinaryAffineSupport binaryXor)

private theorem caiFuOneSection_ones
    {K : Type} {n : ℕ}
    (table : (Fin (n + 1) → Fin 2) → K)
    (port : Fin (n + 1)) :
    caiFuBooleanSectionAt table port 1 (fun _ => 1) =
      table (fun _ => 1) := by
  change table (port.insertNth 1 (fun _ => 1)) =
    table (fun _ => 1)
  congr 1
  apply Fin.insertNth_eq_iff.mpr
  constructor <;> rfl

/-- The all-ones vacuum of a scaled Boolean table survives any
physical copy trace: its value is one or two copies of the original
nonzero scale. -/
theorem caiFuActualOrderedCopyTrace_ones_nonzero_of_scaledBoolean
    (P : Presentation 2) (k : ℕ)
    (source : PaletteFormalBoundary P.palette
      (fun _ : Fin (k + 2) => false))
    (copyOne : CaiFuNamedLeftCopyOne P.palette)
    (port : Fin (k + 2))
    (hscaled : CaiFuScaledBooleanTable source.sourceValue)
    (hones : source.sourceValue (fun _ => 1) ≠ 0) :
    (caiFuActualOrderedCopyTrace k source copyOne port).sourceValue
      (fun _ => 1) ≠ 0 := by
  haveI : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  obtain ⟨scalar, hscalar, hvalues⟩ := hscaled
  have hsource : source.sourceValue (fun _ => 1) = scalar :=
    (hvalues (fun _ => 1)).resolve_left hones
  rw [caiFuActualOrderedCopyTrace_value]
  have hone := caiFuOneSection_ones source.sourceValue port
  change source.sourceValue (port.insertNth 1 (fun _ => 1)) =
    source.sourceValue (fun _ => 1) at hone
  rw [hone, hsource]
  rcases hvalues (port.insertNth 0 (fun _ => 1)) with h | h
  · simp [h, hscalar]
  · rw [h]
    have htwo : (2 : P.K) ≠ 0 := by norm_num
    simpa [two_mul] using mul_ne_zero htwo hscalar

/-- A single supported all-ones tableau step either lowers physical
arity or reads an exact ratio-two left unary. -/
theorem caiFuActual_scaledBoolean_ones_onePinStep
    (P : Presentation 2) (k : ℕ)
    (source : PaletteFormalBoundary P.palette
      (fun _ : Fin (k + 2) => false))
    (onePin : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => true))
    (oneScalar : P.K) (honeScalar : oneScalar ≠ 0)
    (honePin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then oneScalar else 0)
    (copyOne : CaiFuNamedLeftCopyOne P.palette)
    (gate : ∀ width : ℕ, width ≤ k + 1 →
      CaiFuCopyReadoutGateResource P.palette width)
    (hscaled : CaiFuScaledBooleanTable source.sourceValue)
    (hones : source.sourceValue (fun _ => 1) ≠ 0)
    (hnonaffine : ¬ IsBinaryAffineSupport
      ⟨k + 2, source.sourceValue⟩) :
    (∃ child : PaletteFormalBoundary P.palette
        (fun _ : Fin (k + 1) => false),
      CaiFuScaledBooleanTable child.sourceValue ∧
      child.sourceValue (fun _ => 1) ≠ 0 ∧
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
  have hnormalOnes : normalized (fun _ => 1) = 1 :=
    (hboolean (fun _ => 1)).resolve_left
      (div_ne_zero hones hscalar)
  have terminal (port : Fin (k + 2))
      (hnot : ¬ CaiFuScaledBooleanTable
        (caiFuActualOrderedCopyTrace
          k source copyOne port).sourceValue) :
      CaiFuOnePinRatioTwoLeftTerminal P := by
    let trace := caiFuActualOrderedCopyTrace k source copyOne port
    have hpairTrace : DistinctNonzeroValueSupport trace.sourceValue :=
      (caiFu_not_scaledBooleanTable_iff trace.sourceValue).mp hnot
    have htraceOnes : trace.sourceValue (fun _ => 1) ≠ 0 :=
      caiFuActualOrderedCopyTrace_ones_nonzero_of_scaledBoolean
        P k source copyOne port hscaled hones
    have hratio : CaiFuRatioTwoNonzero trace.sourceValue :=
      caiFuActualOrderedCopyTrace_ratioTwo
        P k source copyOne port hscaled
    exact caiFuActualFree_onePin_ratioTwo_leftReadout
      P onePin oneScalar honeScalar honePin
      (k + 1) trace gate htraceOnes hpairTrace hratio
  by_cases ho : ∃ port : Fin (k + 2),
      ¬ IsBinaryAffineSupport
        ⟨k + 1, (caiFuActualOrderedOneSection
          k source onePin port).sourceValue⟩
  · obtain ⟨port, hnonaffineChild⟩ := ho
    let child := caiFuActualOrderedOneSection k source onePin port
    have hchildOnes : child.sourceValue (fun _ => 1) ≠ 0 := by
      rw [caiFuActualOrderedOneSection_value
        k source onePin oneScalar honePin port]
      have hone := caiFuOneSection_ones source.sourceValue port
      change source.sourceValue (port.insertNth 1 (fun _ => 1)) =
        source.sourceValue (fun _ => 1) at hone
      rw [hone]
      exact mul_ne_zero hones honeScalar
    exact Or.inl ⟨child,
      caiFuActualOrderedOneSection_scaledBoolean
        P k source onePin oneScalar honeScalar honePin
        port hscaled,
      hchildOnes, hnonaffineChild⟩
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
        caiFuActualOrderedCopyTrace_ones_nonzero_of_scaledBoolean
          P k source copyOne port hscaled hones,
        hnonaffineTrace⟩
    · exact Or.inr (terminal port hscaledTrace)
  have honeAffine : ∀ port : Fin (k + 2),
      IsBinaryAffineSupport
        ⟨k + 1, caiFuBooleanSectionAt normalized port 1⟩ := by
    intro port
    have hphysical : IsBinaryAffineSupport
        ⟨k + 1, (caiFuActualOrderedOneSection
          k source onePin port).sourceValue⟩ := by
      by_contra hnot
      exact ho ⟨port, hnot⟩
    have hsource : IsBinaryAffineSupport
        ⟨k + 1, caiFuBooleanSectionAt
          source.sourceValue port 1⟩ :=
      (caiFuActualOrderedOneSection_affineSupport_iff
        k source onePin oneScalar honeScalar honePin port).mp
        hphysical
    exact isBinaryAffineSupport_of_sameNonzero
      (caiFuBooleanSectionAt source.sourceValue port 1)
      (caiFuBooleanSectionAt normalized port 1)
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
    caiFuBoolean_oneVacuum_selectedTrace_notScaled
      normalized (fun bits => hboolean bits)
      hnormalOnes hnonaffineNormalized honeAffine htraceAffine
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

/-- Full supported all-ones one-pin descent, with copy fan size
bounded by the original source arity. -/
theorem caiFuActual_scaledBoolean_ones_onePinLeftTerminal
    (P : Presentation 2)
    (onePin : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => true))
    (oneScalar : P.K) (honeScalar : oneScalar ≠ 0)
    (honePin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then oneScalar else 0)
    (copyOne : CaiFuNamedLeftCopyOne P.palette)
    (bound : ℕ)
    (gate : ∀ m : ℕ, m ≤ bound →
      CaiFuCopyReadoutGateResource P.palette m) :
    ∀ (arity : ℕ) (_hle : arity ≤ bound)
      (source : PaletteFormalBoundary P.palette
        (fun _ : Fin arity => false)),
      CaiFuScaledBooleanTable source.sourceValue →
      source.sourceValue (fun _ => 1) ≠ 0 →
      ¬ IsBinaryAffineSupport ⟨arity, source.sourceValue⟩ →
      CaiFuOnePinRatioTwoLeftTerminal P := by
  intro arity
  induction arity using Nat.strong_induction_on with
  | ind arity ih =>
    intro hle source hscaled hones hnonaffine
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
        rcases caiFuActual_scaledBoolean_ones_onePinStep
            P k source onePin oneScalar honeScalar honePin
            copyOne (fun width hwidth => gate width (by omega))
            hscaled hones hnonaffine with
          ⟨child, hscaledChild, honesChild, hchild⟩ |
            hterminal
        · exact ih (k + 1) (by omega) (by omega)
            child hscaledChild honesChild hchild
        · exact hterminal

end SymPlGH.Bridge
