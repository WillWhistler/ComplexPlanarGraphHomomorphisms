module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenDiagonalDoubledEdge
public import SymPlGH.Bridge.PaletteActual.PaletteActualBoundaryMirrorTurnCycle

/-!
# Transfer of an actual right ternary parity row to the left shore

Three consecutive unit equality collars turn the three right ports
of a ternary boundary into left ports.  Each turn is planar and the
complete turn returns the exact original tensor without a scalar.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Unit left EQ₂ supplied by an actual left EQ₄ and an actual right
EQ₂; both diagonal values of the right cap remain exactly one. -/
theorem caiFuEvenDiagonalCopyPair_unit
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (rightEq : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (hfour : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (hright : ∀ x y : Fin 2, rightEq.sourceValue ![x, y] =
      if x = y then 1 else 0)
    (x y : Fin 2) :
    (caiFuEvenDiagonalCopyPair eqFour rightEq).sourceValue ![x, y] =
      if x = y then 1 else 0 := by
  rw [caiFuEvenDiagonalCopyPair_value eqFour rightEq hfour x y]
  split_ifs with hxy
  · subst y
    simpa using hright x x
  · rfl

/-- Both actual equality caps packaged for the checked turn cycle.
The three steps below use the left cap; the right cap is retained as
the source resource from which that left cap was made. -/
noncomputable def caiFuTernaryParityTransferCaps
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (rightEq : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (hfour : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (hright : ∀ x y : Fin 2, rightEq.sourceValue ![x, y] =
      if x = y then 1 else 0) :
    ActualEqualityCaps palette where
  cap
    | false => caiFuEvenDiagonalCopyPair eqFour rightEq
    | true => rightEq
  value := by
    intro side
    cases side
    · funext bits
      have hbits : bits = ![bits 0, bits 1] := by
        funext i
        fin_cases i <;> rfl
      rw [hbits]
      exact caiFuEvenDiagonalCopyPair_unit eqFour rightEq hfour hright _ _
    · funext bits
      have hbits : bits = ![bits 0, bits 1] := by
        funext i
        fin_cases i <;> rfl
      rw [hbits]
      exact hright _ _

theorem ternaryTurnWord_three
    (caps : ActualEqualityCaps palette)
    (right : PaletteFormalBoundary palette (fun _ : Fin 3 => false)) :
    ((⟨fun _ : Fin 3 => false, right⟩ : ActualWordBoundary palette 3).turnRotateN
      caps 3).word = (fun _ : Fin 3 => true) := by
  funext i
  fin_cases i <;>
    rfl

/-- Three actual adjacent equality collars transfer a right ternary
boundary to an all-left ternary boundary with its original numerical
port order and exact coefficient table. -/
noncomputable def caiFuActualLeftTernaryOfRight
    (caps : ActualEqualityCaps palette)
    (right : PaletteFormalBoundary palette (fun _ : Fin 3 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin 3 => true) :=
  (((⟨fun _ : Fin 3 => false, right⟩ : ActualWordBoundary palette 3).turnRotateN
      caps 3).diagram).relabelColour (ternaryTurnWord_three caps right)

/-- The left ternary boundary obtained from a right ternary boundary by the equality caps has the
    same values as the right boundary. -/
theorem caiFuActualLeftTernaryOfRight_value
    (caps : ActualEqualityCaps palette)
    (right : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (bits : Fin 3 → Fin 2) :
    (caiFuActualLeftTernaryOfRight caps right).sourceValue bits =
      right.sourceValue bits := by
  unfold caiFuActualLeftTernaryOfRight
  rw [PaletteFormalBoundary.sourceValue_relabelColour]
  have h := (⟨fun _ : Fin 3 => false, right⟩ :
    ActualWordBoundary palette 3).sourceValue_turnRotateN_full caps
  exact congrFun h bits

end SymPlGH.Bridge
