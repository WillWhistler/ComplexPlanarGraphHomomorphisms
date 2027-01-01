module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFreeZeroFace
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualCopyReadoutPair

/-!
# Exact equality readout after an actual zero-pin face

This is the physical f(0) nonzero arm of Cai–Fu Lemma 3.9. The
readout has a left terminal: a separate CSP variable-fusion printer
must turn it into the paper's adjoined right unary source.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {F : Type} [Field F]

/-- Pin zero coordinates of a chosen right word, then connect the
remaining right ports to a literal left equality corolla. The
resulting left unary has exactly the original vacuum and chosen
values multiplied by one common nonzero scale. -/
theorem caiFuActualFree_zeroFace_copyReadout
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
    (point : Fin arity → Fin 2)
    (positive : 0 < booleanHammingWeight point)
    (gate : CaiFuCopyReadoutGateResource palette
      (booleanHammingWeight point)) :
    ∃ (leftUnary : PaletteFormalBoundary palette
        (fun _ : Fin 1 => true)) (scale : F),
      scale ≠ 0 ∧
      leftUnary.sourceValue ![(0 : Fin 2)] =
        right.sourceValue (fun _ => 0) * scale ∧
      leftUnary.sourceValue ![(1 : Fin 2)] =
        right.sourceValue point * scale := by
  obtain ⟨residual, scale, hscale, hzero, hone⟩ :=
    caiFuActualFree_zeroPinFace palette zero_pin
      zeroScalar hzeroScalar hzeroPin arity right
      point positive
  let leftUnary := caiFuActualParityReadoutBoundary palette
    (booleanHammingWeight point) gate.boundary residual
  refine ⟨leftUnary, scale, hscale, ?_, ?_⟩
  · rw [gate.actualReadout_value]
    exact hzero
  · rw [gate.actualReadout_value]
    exact hone

end SymPlGH.Bridge
