module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualIndicatorDescent
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma48SelectedFibreEquiv
public import SymPlGH.Problem.Binary.BinaryAffineChartFibre
public import SymPlGH.Problem.Binary.BinaryAffineRealSignChart
public import SymPlGH.Problem.Binary.BinaryAffineXorShift
public import SymPlGH.Core.Boolean.BooleanQuadraticPuncturedCube

/-!
# Physical zero-coordinate sections of a signed affine support

A cap at one literal free port is the corresponding zero-coordinate
section of the chart. If the resulting smaller table is affine, its
real sign is a quadratic refinement on that coordinate hyperplane.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core SymPlGH.Core.CaiFu
  SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement (BinaryAffineCoordinateChart IsCFGWBinaryAffine binaryWordBits binaryWordBitsEquiv)
open LinearMap (BilinForm)

noncomputable section

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Cap an original right port after cutting the ordered disk there. -/
def caiFuActualSelectedZeroCap (n : ℕ) (slot : Fin (n + 2))
    (source : PaletteFormalBoundary palette (fun _ : Fin (n + 2) => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true)) :
    PaletteFormalBoundary palette (fun _ : Fin (n + 1) => false) :=
  let steps := (n + 2) - slot.val
  caiFuActualFirstZeroCap n ((source.rotateN steps).relabelColour
    (caiFuAllNegative_rotateWord steps (n + 2))) pin

/-- With a pin supported on `0`, capping a selected port gives at `tail` the source value on the
    word with `0` inserted at that port. -/
theorem caiFuActualSelectedZeroCap_value (n : ℕ) (slot : Fin (n + 2))
    (source : PaletteFormalBoundary palette (fun _ : Fin (n + 2) => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (pinValue : ∀ bit : Fin 2, pin.sourceValue (fun _ : Fin 1 => bit) = if bit = 0 then 1 else 0)
    (tail : Fin (n + 1) → Fin 2) :
    (caiFuActualSelectedZeroCap n slot source pin).sourceValue tail =
      source.sourceValue (caiFuSelectedRightFibreWord (n + 1) slot 0 tail) := by
  rw [caiFuActualSelectedZeroCap, caiFuActualFirstZeroCap_value _ _ _ pinValue,
    PaletteFormalBoundary.sourceValue_relabelColour, PaletteFormalBoundary.sourceValue_rotateN]
  rfl

/-- Capping one free port of an even boundary with a zero pin gives an even boundary. -/
theorem caiFuActualSelectedZeroCap_even (n : ℕ) (slot : Fin (n + 2))
    (source : PaletteFormalBoundary palette (fun _ : Fin (n + 2) => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (pinValue : ∀ bit : Fin 2, pin.sourceValue (fun _ : Fin 1 => bit) = if bit = 0 then 1 else 0)
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (tail : Fin (n + 1) → Fin 2) (odd : booleanHammingWeight tail % 2 ≠ 0) :
    (caiFuActualSelectedZeroCap n slot source pin).sourceValue tail = 0 := by
  rw [caiFuActualSelectedZeroCap_value n slot source pin pinValue]
  apply even
  rw [caiFuSelectedRightFibreWord, booleanHammingWeight_rotateAssignmentN]
  simpa [booleanHammingWeight, Fin.sum_univ_succ] using odd

/-- Read the surviving bits of a cyclic cut as a linear map over
the Boolean coordinate field. -/
def caiFuSelectedTailLinear (n : ℕ) (slot : Fin (n + 2)) :
    (Fin (n + 2) → ZMod 2) →ₗ[ZMod 2] (Fin (n + 1) → ZMod 2) where
  toFun x j := x (((finRotate (n + 2))^[slot.val]) j.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The linear selector is the bit representation of the inverse
ordered source fibre. -/
theorem caiFuSelectedRightFibreEquiv_inverse_bits (n : ℕ) (slot : Fin (n + 2)) (bit : Fin 2)
    (word : {word : Fin (n + 2) → Fin 2 // word slot = bit}) :
    binaryWordBits ((caiFuSelectedRightFibreEquiv (n + 1) slot bit).symm word) =
      caiFuSelectedTailLinear n slot (binaryWordBits word.val) := by
  change binaryWordBits (Fin.tail (rotateAssignmentN slot.val word.val)) = _
  rw [rotateAssignmentN_eq_iterate (domainCardinality := 2) (n := n + 2)]
  rfl

private theorem realBooleanSign_injective : Function.Injective (booleanSign (K := ℂ)) := by
  intro x y equal
  have binary : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases binary x with rfl | rfl <;> rcases binary y with rfl | rfl <;>
    norm_num [booleanSign] at equal <;> rfl

/-- The affine table of an actual zero cap yields the quadratic
sign of that zero-coordinate restriction of the original chart. -/
theorem caiFuActualSelectedZeroCap_chartQuadratic
    (P : Presentation 2) (n : ℕ)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (pin : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true))
    (pinValue : ∀ bit : Fin 2, pin.sourceValue (fun _ : Fin 1 => bit) = if bit = 0 then 1 else 0)
    (chart : BinaryAffineCoordinateChart (caiFuComplexBoundarySignature P source))
    (exponent : (Fin chart.dimension → ZMod 2) → ZMod 2)
    (scale : ℂ) (scaleNZ : scale ≠ 0) (normalized : exponent 0 = 0)
    (signed : ∀ x, (caiFuComplexBoundarySignature P source).table (chart.word x) =
      scale * booleanSign (exponent x))
    (i : Fin chart.dimension)
    (affine : IsCFGWBinaryAffine Complex.I
      (caiFuComplexBoundarySignature P (caiFuActualSelectedZeroCap n (chart.ports i) source pin))) :
    ∃ (B : BilinForm (ZMod 2) (booleanZeroCoordinate i))
      (phase : BooleanQuadraticRefinement B), ∀ x, phase x = exponent x.val := by
  let slot : Fin (n + 2) := chart.ports i
  let capped := caiFuActualSelectedZeroCap n slot source pin
  let capSignature := caiFuComplexBoundarySignature P capped
  let g : SymPlGH.Statement.Signature ℂ 2 := ⟨n + 1, fun word => capSignature.table word / scale⟩
  let tailChart := (caiFuSelectedTailLinear n slot).comp (chart.lift.comp (booleanZeroCoordinate i).subtype)
  have capValue (x : booleanZeroCoordinate i) :
      g.table ((binaryWordBitsEquiv (n + 1)).symm (tailChart x)) = booleanSign (exponent x.val) := by
    have zero : chart.word x.val slot = 0 := by
      have zeroCoord : x.val i = 0 := x.property
      change chart.word x.val (chart.ports i) = 0
      rw [chart.word_apply_port, ite_eq_left zeroCoord]
    let original : {word : Fin (n + 2) → Fin 2 // word slot = 0} := ⟨chart.word x.val, zero⟩
    let fibre := caiFuSelectedRightFibreEquiv (n + 1) slot 0
    have eqTail : (binaryWordBitsEquiv (n + 1)).symm (tailChart x) = fibre.symm original := by
      apply (binaryWordBitsEquiv (n + 1)).injective
      change (binaryWordBitsEquiv (n + 1)) ((binaryWordBitsEquiv (n + 1)).symm (tailChart x)) =
        binaryWordBits ((caiFuSelectedRightFibreEquiv (n + 1) slot 0).symm original)
      rw [Equiv.apply_symm_apply]
      rw [caiFuSelectedRightFibreEquiv_inverse_bits n slot 0 original]
      change tailChart x = caiFuSelectedTailLinear n slot (binaryWordBits (chart.word x.val))
      exact congrArg (caiFuSelectedTailLinear n slot) (chart.bits_word x.val).symm
    have recover : caiFuSelectedRightFibreWord (n + 1) slot 0 (fibre.symm original) = chart.word x.val :=
      congrArg Subtype.val (fibre.apply_symm_apply original)
    change presentationComplexEmbedding P
      (capped.sourceValue ((binaryWordBitsEquiv (n + 1)).symm (tailChart x))) / scale = _
    rw [eqTail, caiFuActualSelectedZeroCap_value n slot source pin pinValue, recover]
    change (caiFuComplexBoundarySignature P source).table (chart.word x.val) / scale = _
    first | rw [signed] | (dsimp only; rw [signed])
    exact mul_div_cancel_left₀ _ scaleNZ
  have atZero : g.table (fun _ => 0) = 1 := by
    have zero := capValue (0 : booleanZeroCoordinate i)
    rw [map_zero] at zero
    have bitsZero : (binaryWordBitsEquiv (n + 1)).symm 0 = fun _ => 0 := by
      rfl
    rw [bitsZero] at zero
    simpa [normalized, booleanSign] using zero
  obtain ⟨B, phase, phaseValue⟩ :=
    IsCFGWBinaryAffine.exists_realSign_on_linearChart g (affine.divide Complex.I capSignature scale)
      atZero tailChart (fun x => by
        rw [capValue]
        by_cases zero : exponent x.val = 0 <;> simp [booleanSign, zero])
      (fun x => by
        rw [capValue]
        by_cases zero : exponent x.val = 0 <;> simp [booleanSign, zero])
  exact ⟨B, phase, fun x => realBooleanSign_injective ((phaseValue x).symm.trans (capValue x))⟩

end

end SymPlGH.Bridge
