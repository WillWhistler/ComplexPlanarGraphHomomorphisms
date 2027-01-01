module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardPaidCrossingCopy
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSparseCrossRectangularSwap

/-!
# A projective rectangular crossing after Hadamard

Two scaled left equality collars bend a right crossing into the
standard two-input, two-output operator. The operator weight is the
crossing scalar times the square of the collar scalar.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {palette : Palette F 2}

theorem hadamard_scaled_swap_first_word :
    Fin.snoc (Fin.init (fun _ : Fin 4 => false))
      (!(fun _ : Fin 4 => false) (Fin.last 3)) =
      ![false, false, false, true] := by
  funext port
  fin_cases port <;> decide

theorem hadamard_scaled_swap_rotated_word :
    rotateBoundaryColour ![false, false, false, true] =
      ![true, false, false, false] := by
  funext port
  fin_cases port <;> decide

theorem hadamard_scaled_swap_second_word :
    Fin.snoc (Fin.init ![true, false, false, false])
      (!((![true, false, false, false] : Fin 4 → Bool) (Fin.last 3))) =
      ![true, false, false, true] := by
  funext port
  fin_cases port <;> decide

theorem hadamard_scaled_swap_final_word :
    rotateBoundaryColour
      (rotateBoundaryColour
        (rotateBoundaryColour ![true, false, false, true])) =
      PaletteFlagGadget.standardColour 2 2 := by
  funext port
  fin_cases port <;> decide

/-- Bend two ordered right legs through the same scaled left
binary equality. The two original boundary positions become the
standard two-input, two-output rectangular operator. -/
noncomputable def caiFuScaledAllRightFourToRectangular
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (leftEq : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    PaletteFormalBoundary palette
      (PaletteFlagGadget.standardColour 2 2) :=
  let first := (source.turnLastByCap leftEq).relabelColour
    hadamard_scaled_swap_first_word
  let moved := first.rotate.relabelColour hadamard_scaled_swap_rotated_word
  let second := (moved.turnLastByCap leftEq).relabelColour
    hadamard_scaled_swap_second_word
  (second.rotate.rotate.rotate).relabelColour
    hadamard_scaled_swap_final_word

/-- Both physical equality collars contribute their scalar. -/
theorem caiFuScaledAllRightFourToRectangular_value
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (leftEq : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (scale : F)
    (heq : leftEq.sourceValue =
      fun bits : Fin 2 → Fin 2 =>
        if bits 0 = bits 1 then scale else 0) :
    (caiFuScaledAllRightFourToRectangular source leftEq).sourceValue =
      scale ^ 2 • source.sourceValue := by
  let first := (source.turnLastByCap leftEq).relabelColour
    hadamard_scaled_swap_first_word
  let moved := first.rotate.relabelColour hadamard_scaled_swap_rotated_word
  let second := (moved.turnLastByCap leftEq).relabelColour
    hadamard_scaled_swap_second_word
  have hfirst : first.sourceValue = scale • source.sourceValue := by
    dsimp only [first]
    rw [PaletteFormalBoundary.sourceValue_relabelColour]
    exact PaletteFormalBoundary.sourceValue_turnLastByScaledEqualityCap
      source leftEq scale heq
  have hmoved : moved.sourceValue =
      rotateBoundaryTensorLinear 4 first.sourceValue := by
    dsimp only [moved]
    rw [PaletteFormalBoundary.sourceValue_relabelColour,
      PaletteFormalBoundary.sourceValue_rotate]
  have hsecond : second.sourceValue = scale • moved.sourceValue := by
    dsimp only [second]
    rw [PaletteFormalBoundary.sourceValue_relabelColour]
    exact PaletteFormalBoundary.sourceValue_turnLastByScaledEqualityCap
      moved leftEq scale heq
  change ((second.rotate.rotate.rotate).relabelColour
      hadamard_scaled_swap_final_word).sourceValue = _
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotate,
    PaletteFormalBoundary.sourceValue_rotate,
    PaletteFormalBoundary.sourceValue_rotate, hsecond, hmoved, hfirst]
  simp only [map_smul]
  have hrotate := rotateBoundaryTensor_iterate_width 4 source.sourceValue
  simp only [Function.iterate_succ_apply, Function.iterate_zero,
    id_eq] at hrotate
  rw [hrotate]
  simp [pow_two, mul_smul]

/-- The rectangular boundary obtained from a quaternary right boundary and a left equality is an
    allowed two-by-two rectangular gadget. -/
theorem caiFuScaledAllRightFourToRectangular_actual
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (leftEq : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    (caiFuScaledAllRightFourToRectangular source leftEq).gadget ∈
      (paletteRectangularGadgetClass palette).allowed 2 2 := by
  let child := caiFuScaledAllRightFourToRectangular source leftEq
  exact ⟨child.planar, ⟨child.cert, child.word⟩⟩

private theorem hadamardScaledCrossingBits_iff_swap
    (output input : Fin 2 → Fin 2) :
    (operatorAssignment 2 output input 0 =
        operatorAssignment 2 output input 2 ∧
      operatorAssignment 2 output input 1 =
        operatorAssignment 2 output input 3) ↔
      output = input ∘ Fin.revPerm := by
  constructor
  · rintro ⟨hzero, hone⟩
    change input 0 = output 1 at hzero
    change input 1 = output 0 at hone
    funext port
    fin_cases port
    · exact hone.symm
    · exact hzero.symm
  · intro h
    constructor
    · have := congrFun h 1
      change output 1 = input 0 at this
      change input 0 = output 1
      exact this.symm
    · have := congrFun h 0
      change output 0 = input 1 at this
      change input 1 = output 0
      exact this.symm

/-- For a scaled crossing and a scaled left equality, the rectangular boundary has the weighted
    swap matrix with every weight `crossScale * eqScale ^ 2`. -/
theorem caiFuScaledAllRightFourToRectangular_swapMatrix
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (leftEq : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (crossScale eqScale : F)
    (hcross : ∀ bits : Fin 4 → Fin 2,
      source.sourceValue bits =
        if bits 0 = bits 2 ∧ bits 1 = bits 3 then crossScale else 0)
    (heq : leftEq.sourceValue =
      fun bits : Fin 2 → Fin 2 =>
        if bits 0 = bits 1 then eqScale else 0) :
    (caiFuScaledAllRightFourToRectangular source leftEq).gadget.rectangularOperatorMatrix =
      weightedSwapMatrix (fun _ _ => crossScale * eqScale ^ 2) := by
  ext output input
  change (caiFuScaledAllRightFourToRectangular source leftEq).sourceValue
    (operatorAssignment 2 output input) =
      weightedSwapMatrix (fun _ _ => crossScale * eqScale ^ 2)
        output input
  rw [caiFuScaledAllRightFourToRectangular_value source leftEq eqScale heq,
    Pi.smul_apply, smul_eq_mul, hcross]
  simp only [weightedSwapMatrix,
    hadamardScaledCrossingBits_iff_swap]
  by_cases h : output = input ∘ Fin.revPerm <;>
    simp [h, mul_comm]

/-- The transformed appended crossing has scale `1/4`, and each
transformed binary parity collar has scale `2`. Two bends cancel
those factors to give an actual unit weighted swap. -/
theorem caiFuHadamardAppendedCrossing_unitSwap
    [CharZero F]
    (original : Palette F 2)
    (eqTwo : CaiFuEvenParityGateResource original 1) :
    weightedSwapMatrix (fun _ _ => (1 : F)) ∈
      actualRectangularValues
        (Holographic.palette (caiFuHadamardMatrix (F := F))
          (original.extend [] [caiFuSparseCrossingSignature (K := F)]))
        2 2 := by
  let extra := [caiFuSparseCrossingSignature (K := F)]
  let eqTwo' : CaiFuEvenParityGateResource
      (original.extend [] extra) 1 := eqTwo.extendRight extra
  let crossing := caiFuHadamardAppendedCrossing original
  let leftEq := caiFuHadamardNamedBinaryEquality eqTwo'
  have hcross (bits : Fin 4 → Fin 2) :
      crossing.sourceValue bits =
        if bits 0 = bits 2 ∧ bits 1 = bits 3 then
          (4 : F)⁻¹ else 0 :=
    caiFuHadamardAppendedCrossing_value original bits
  have heq : leftEq.sourceValue =
      fun bits : Fin 2 → Fin 2 =>
        if bits 0 = bits 1 then (2 : F) else 0 := by
    funext bits
    exact caiFuHadamardNamedBinaryEquality_value eqTwo' bits
  apply (mem_actualRectangularValues_iff _ 2 2 _).2
  refine ⟨(caiFuScaledAllRightFourToRectangular
      crossing leftEq).gadget,
    caiFuScaledAllRightFourToRectangular_actual crossing leftEq, ?_⟩
  rw [caiFuScaledAllRightFourToRectangular_swapMatrix
    crossing leftEq (4 : F)⁻¹ 2 hcross heq]
  have hscalar : (4 : F)⁻¹ * (2 : F) ^ 2 = 1 := by
    norm_num
  simp only [hscalar]

end SymPlGH.Bridge
