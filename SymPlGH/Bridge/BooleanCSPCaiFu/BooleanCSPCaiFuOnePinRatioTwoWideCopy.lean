module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOnePinRatioTwoOneTableau
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedZeroBranch

/-!
# Bounded-copy resources for the one-pin Boolean tableau

A source of arity `n` is evaluated in the fixed copy palette of
bound `max 4 n`. The named equality fan at every intermediate arity,
and the small copy-one/copy-two rows used by the missing-vacuum
branches, are literal rows in this one fixed palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsBinaryAffineSupport)

/-- The zero-input equality fan is the named left EQ₁ row at any
direct-copy bound. -/
def caiFuBoundedCopyNamedOneAtBound
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2)) (bound : ℕ) :
    CaiFuNamedLeftCopyOne (caiFuBoundedCopyPalette right bound) := by
  let gate := caiFuBoundedCopyReadoutGate right bound 0
    (Nat.zero_le bound)
  refine ⟨gate.label, gate.arityEq, ?_⟩
  intro state
  have h := gate.table state (fun i : Fin 0 => i.elim0)
  have hword : Fin.append ![state]
      ((fun i : Fin 0 => i.elim0) ∘ Fin.revPerm) =
        ![state] := by
    funext index
    fin_cases index
    rfl
  have hempty : (fun i : Fin 0 => i.elim0) =
      (fun _ => state) := by
    funext index
    exact index.elim0
  rw [hword, hempty] at h
  simpa using h

/-- The one-input equality fan is the named left EQ₂ row at every
positive direct-copy bound. -/
def caiFuBoundedCopyNamedTwoAtBound
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2)) (bound : ℕ)
    (hbound : 1 ≤ bound) :
    CaiFuNamedLeftCopyTwo (caiFuBoundedCopyPalette right bound) := by
  let gate := caiFuBoundedCopyReadoutGate right bound 1 hbound
  refine ⟨gate.label, gate.arityEq, ?_⟩
  intro first second
  have h := gate.table first ![second]
  have hreverse : (![second] ∘ Fin.revPerm) =
      (![second] : Fin 1 → Fin 2) := by
    funext index
    fin_cases index
    rfl
  have hword : Fin.append ![first] (![second] ∘ Fin.revPerm) =
      ![first, second] := by
    rw [hreverse]
    funext index
    fin_cases index <;> rfl
  have htest : (![second] : Fin 1 → Fin 2) =
      (fun _ => first) ↔ first = second := by
    constructor
    · intro heq
      have hv := congrFun heq (0 : Fin 1)
      exact hv.symm
    · intro heq
      subst second
      funext index
      fin_cases index
      rfl
  simpa only [hword, htest] using h

/-- A single actual zero pin reaches the paid ratio-two terminal for
every vacuum choice. When zero vacuum is absent the physical source
creates the opposite pin by minimum-support capping; when it is
present, only zero sections and copy traces are used. The sole
right-shore equality is explicit in the supported-vacuum arm. -/
theorem caiFuBoundedCopy_actualZeroPin_onePinRatioTwoTerminal
    (P : Presentation 2) (arity : ℕ)
    (source : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right (max 4 arity))
      (fun _ : Fin arity => false))
    (zero_pin : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right (max 4 arity))
      (fun _ : Fin 1 => true))
    (zeroScalar : P.K) (hzeroScalar : zeroScalar ≠ 0)
    (hzeroPin : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (rightEquality : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right (max 4 arity))
      (fun _ : Fin 2 => false))
    (hequality : ∀ x y : Fin 2,
      rightEquality.sourceValue ![x, y] =
        if x = y then 1 else 0)
    (hscaled : CaiFuScaledBooleanTable source.sourceValue)
    (hnonaffine : ¬ IsBinaryAffineSupport
      ⟨arity, source.sourceValue⟩) :
    CaiFuPhysicalRatioTwoTerminal
      (caiFuBoundedCopyPresentation P (max 4 arity)) := by
  let bound := max 4 arity
  let Q := caiFuBoundedCopyPresentation P bound
  let copyOne := caiFuBoundedCopyNamedOneAtBound
    P.palette.right bound
  let copyTwo := caiFuBoundedCopyNamedTwoAtBound
    P.palette.right bound (by dsimp [bound]; omega)
  by_cases hvacuum : source.sourceValue (fun _ => 0) = 0
  · have hnonempty := caiFuNonaffineSupport_nonempty
      source.sourceValue hnonaffine
    obtain ⟨onePin, oneScalar, honeScalar, honePin⟩ :=
      caiFuActualFree_zeroVacuum_leftOnePin
        Q.palette zero_pin zeroScalar hzeroScalar hzeroPin
        copyOne copyTwo arity source hnonempty hvacuum
    exact caiFuActual_scaledBoolean_nonaffineSupport_ratioTwoTerminal_actualZero
      Q zero_pin zeroScalar hzeroScalar hzeroPin
      onePin oneScalar honeScalar honePin copyOne
      arity source hscaled hnonaffine
  · have hleft : CaiFuOnePinRatioTwoLeftTerminal Q :=
      caiFuActual_scaledBoolean_vacuumOne_onePinLeftTerminal
        Q zero_pin zeroScalar hzeroScalar hzeroPin copyOne
        bound
        (fun m hm point =>
          caiFuBoundedCopyReadoutGate P.palette.right
            bound (booleanHammingWeight point)
            ((booleanHammingWeight_le_arity point).trans hm))
        arity (by dsimp [bound]; omega) source
        hscaled hvacuum hnonaffine
    exact hleft.right_query Q rightEquality hequality

/-- Symmetric one-pin terminal when the available actual pin is
δ₁. A missing all-ones vacuum creates δ₀; otherwise the physical
one sections and copy traces read an exact ratio-two left unary. -/
theorem caiFuBoundedCopy_actualOnePin_onePinRatioTwoTerminal
    (P : Presentation 2) (arity : ℕ)
    (source : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right (max 4 arity))
      (fun _ : Fin arity => false))
    (onePin : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right (max 4 arity))
      (fun _ : Fin 1 => true))
    (oneScalar : P.K) (honeScalar : oneScalar ≠ 0)
    (honePin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then oneScalar else 0)
    (rightEquality : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right (max 4 arity))
      (fun _ : Fin 2 => false))
    (hequality : ∀ x y : Fin 2,
      rightEquality.sourceValue ![x, y] =
        if x = y then 1 else 0)
    (hscaled : CaiFuScaledBooleanTable source.sourceValue)
    (hnonaffine : ¬ IsBinaryAffineSupport
      ⟨arity, source.sourceValue⟩) :
    CaiFuPhysicalRatioTwoTerminal
      (caiFuBoundedCopyPresentation P (max 4 arity)) := by
  let bound := max 4 arity
  let Q := caiFuBoundedCopyPresentation P bound
  let copyOne := caiFuBoundedCopyNamedOneAtBound
    P.palette.right bound
  let copyTwo := caiFuBoundedCopyNamedTwoAtBound
    P.palette.right bound (by dsimp [bound]; omega)
  by_cases hones : source.sourceValue (fun _ => 1) = 0
  · have hnonempty := caiFuNonaffineSupport_nonempty
      source.sourceValue hnonaffine
    obtain ⟨zero_pin, zeroScalar, hzeroScalar, hzeroPin⟩ :=
      caiFuActualFree_oneVacuum_leftZeroPin
        Q.palette onePin oneScalar honeScalar honePin
        copyOne copyTwo arity source hnonempty hones
    exact caiFuActual_scaledBoolean_nonaffineSupport_ratioTwoTerminal_actualZero
      Q zero_pin zeroScalar hzeroScalar hzeroPin
      onePin oneScalar honeScalar honePin copyOne
      arity source hscaled hnonaffine
  · have hleft : CaiFuOnePinRatioTwoLeftTerminal Q :=
      caiFuActual_scaledBoolean_ones_onePinLeftTerminal
        Q onePin oneScalar honeScalar honePin copyOne
        bound
        (fun m hm =>
          caiFuBoundedCopyReadoutGate P.palette.right bound m hm)
        arity (by dsimp [bound]; omega) source
        hscaled hones hnonaffine
    exact hleft.right_query Q rightEquality hequality

end SymPlGH.Bridge
