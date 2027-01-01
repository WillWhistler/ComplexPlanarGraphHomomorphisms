module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenScaledIndicatorHardness
public import SymPlGH.Problem.Binary.BinaryAffineXorShift

/-!
# Recenter an actual even indicator at a supported word

The physical normalization delivers a scalar times an XOR shift. The
support and phase class are transported before applying the checked
nonzero-vacuum even-indicator theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsCFGWBinaryAffine binaryXor binaryXor_zero_left
  binaryXorShiftSignature isCFGWBinaryAffine_xorShift_iff binaryOneCount_xor_mod_two)

/-- A nonzero scalar and an input shift cannot make an actual
nonaffine table affine. -/
theorem caiFuActualXorShift_nonaffine (P : Presentation 2) {arity : ℕ}
    (source shifted : PaletteFormalBoundary P.palette (fun _ : Fin arity => false))
    (point : Fin arity → Fin 2) (scale : P.K) (nonzero : scale ≠ 0)
    (value : ∀ word, shifted.sourceValue word = scale * source.sourceValue (binaryXor word point))
    (nonaffine : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P shifted) := by
  let embed := presentationComplexEmbedding P
  have nonzeroScale : embed scale ≠ 0 := (map_ne_zero embed).mpr nonzero
  have divided : (fun word => embed (shifted.sourceValue word) / embed scale) =
      (fun word => embed (source.sourceValue (binaryXor word point))) := by
    funext word
    rw [value, map_mul, mul_div_cancel_left₀ _ nonzeroScale]
  intro affine
  have normalized := affine.divide Complex.I (caiFuComplexBoundarySignature P shifted) (embed scale)
  change IsCFGWBinaryAffine Complex.I
    ⟨arity, fun word => embed (shifted.sourceValue word) / embed scale⟩ at normalized
  rw [divided] at normalized
  exact nonaffine ((isCFGWBinaryAffine_xorShift_iff Complex.I
    (caiFuComplexBoundarySignature P source) point).mp normalized)

/-- Normalization by an even mask retains even parity. -/
theorem caiFuActualXorShift_even (P : Presentation 2) {arity : ℕ}
    (source shifted : PaletteFormalBoundary P.palette (fun _ : Fin arity => false))
    (point : Fin arity → Fin 2) (scale : P.K)
    (value : ∀ word, shifted.sourceValue word = scale * source.sourceValue (binaryXor word point))
    (pointEven : booleanHammingWeight point % 2 = 0)
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0) :
    ∀ word, booleanHammingWeight word % 2 ≠ 0 → shifted.sourceValue word = 0 := by
  intro word odd
  have count := binaryOneCount_xor_mod_two word point
  simp only [← caiFuHammingWeight_eq_binaryOneCount] at count
  have oddShift : booleanHammingWeight (binaryXor word point) % 2 ≠ 0 := by omega
  rw [value, even _ oddShift, mul_zero]

end SymPlGH.Bridge
