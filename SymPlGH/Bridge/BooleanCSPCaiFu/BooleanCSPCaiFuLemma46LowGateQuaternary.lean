module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma46LowGateTernary
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma46QuaternaryHard
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57ThreePointTernary

/-!
# Quaternary fourth-root charts with named left parity

The two adjacent faces give inverse fourth-root diagonals with
explicit scales. After dressing, physical pair contraction and a
zero cap give a ternary with three equal-magnitude signed entries.
Its ordered two-copy readout has ratio two up to sign.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (BinaryAffineCoordinateChart IsCFGWBinaryAffine)

/-- The full even four-port chart of Lemma 4.6 gives an actual
non-fourth-root diagonal, using the named left zero pin and binary
equality with an actual unit right equality. -/
theorem caiFuActualEvenQuaternary_diagonal_of_threeFree
    (P : Presentation 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (chart : BinaryAffineCoordinateChart (caiFuComplexBoundarySignature P source))
    (dimension : chart.dimension = 3)
    (roots : ∀ word, source.sourceValue word ≠ 0 →
      (source.sourceValue word / source.sourceValue (fun _ => 0)) ^ 4 = 1)
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (sections : ∀ slot bit, IsCFGWBinaryAffine Complex.I (caiFuSelectedFibreSignature P 2 source slot bit))
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source))
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (wireValue : ∀ x y : Fin 2, wire.sourceValue ![x,y] = if x = y then 1 else 0) :
    ∃ (diagonal : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false)) (scale ratio : P.K),
      scale ≠ 0 ∧ ratio ≠ 0 ∧ ratio ^ 4 ≠ 1 ∧
      ∀ x y : Fin 2, diagonal.sourceValue ![x,y] =
        if x = y then (if x = 0 then scale else scale * ratio) else 0 := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  have full := caiFuActualEvenFull_of_chart_card P 4 source chart even (by rw [dimension]; decide)
  let scale := source.sourceValue (fun _ => 0)
  let a (word : Fin 4 → Fin 2) := source.sourceValue word / scale
  have scaleNZ : scale ≠ 0 := (full _).mpr (by decide)
  have recover (word : Fin 4 → Fin 2) : source.sourceValue word = scale * a word := by
    dsimp only [a]
    rw [mul_comm, div_mul_cancel₀ _ scaleNZ]
  obtain ⟨e₁, e₂, e₃, e₄, he₁, he₂, he₃, he₄, signs, sourceA, sourceG, sourceC, sourceD⟩ :=
    caiFuEvenQuaternary_phaseSigns P source full roots sections outside
  let b := a ![0,0,1,1]
  let c := a ![1,1,0,0]
  let A := a ![0,1,1,0]
  let B := a ![0,1,0,1]
  let D := a ![1,0,0,1]
  let G := a ![1,0,1,0]
  let d := a ![1,1,1,1]
  let u := b ^ 2
  let v := D ^ 2
  let alpha := b * D
  have bRoot : b ^ 4 = 1 := roots _ ((full _).mpr (by decide))
  have cRoot : c ^ 4 = 1 := roots _ ((full _).mpr (by decide))
  have BRoot : B ^ 4 = 1 := roots _ ((full _).mpr (by decide))
  have DRoot : D ^ 4 = 1 := roots _ ((full _).mpr (by decide))
  obtain ⟨hu, hv, alphaSq, phaseB, phaseA, phaseD, phaseG, phaseTop⟩ :=
    caiFuLemma46Quaternary_dressedPhases b c A B G D d e₁ e₂ e₃ e₄
      bRoot BRoot DRoot he₃ sourceA sourceG sourceC sourceD
  have vac : source.sourceValue ![0,0,0,0] = scale := congrArg source.sourceValue (by decide)
  have leftWire (x y : Fin 2) : binary.boundary.sourceValue ![x,y] = if x = y then 1 else 0 := by
    simpa using congrFun (binary.binary_cap_table P.palette) ![x,y]
  let faceC := caiFuLemma46QuaternaryFace12 source pin.boundary
  let faceB := caiFuLemma46QuaternaryFace34 source pin.boundary
  have readFaceC (x y : Fin 2) : faceC.sourceValue ![x,y] =
      if x = y then scale * (if x = 0 then 1 else c) else 0 := by
    dsimp only [faceC]
    rw [caiFuLemma46QuaternaryFace12_value source pin.boundary pin.boundary_table]
    fin_cases x <;> fin_cases y <;>
      simp [vac, show source.sourceValue ![1,1,0,0] = scale * c from recover _,
        even ![0,1,0,0] (by decide), even ![1,0,0,0] (by decide)]
  have readFaceB (x y : Fin 2) : faceB.sourceValue ![x,y] =
      if x = y then scale * (if x = 0 then 1 else b) else 0 := by
    dsimp only [faceB]
    rw [caiFuLemma46QuaternaryFace34_value source pin.boundary pin.boundary_table]
    fin_cases x <;> fin_cases y <;>
      simp [vac, show source.sourceValue ![0,0,1,1] = scale * b from recover _,
        even ![0,0,0,1] (by decide), even ![0,0,1,0] (by decide)]
  let caps := binary.actualEqualityCaps wire wireValue
  let cubeC := caiFuRightDiagonalPowerBoundary P faceC binary.boundary [(), ()]
  let cubeB := caiFuRightDiagonalPowerBoundary P faceB binary.boundary [(), ()]
  let first := caiFuActualRightDiagonalAt caps 3 1 source cubeC
  let dressed := caiFuActualRightDiagonalAt caps 3 3 first cubeB
  let t := scale ^ 7
  have readDressed (word : Fin 4 → Fin 2) : dressed.sourceValue word =
      t * (a word * (if word 1 = 0 then 1 else c ^ 3) * (if word 3 = 0 then 1 else b ^ 3)) := by
    dsimp only [dressed, first]
    rw [caiFuActualRightDiagonalAt_scaledValue caps 3 3 _ cubeB (scale ^ 3) (b ^ 3)
      (caiFuRightDiagonalCube_value P faceB binary.boundary leftWire scale b readFaceB),
      caiFuActualRightDiagonalAt_scaledValue caps 3 1 source cubeC (scale ^ 3) (c ^ 3)
        (caiFuRightDiagonalCube_value P faceC binary.boundary leftWire scale c readFaceC),
      recover word]
    dsimp only [t]
    ring
  have dressedEven (word : Fin 4 → Fin 2) (odd : booleanHammingWeight word % 2 ≠ 0) :
      dressed.sourceValue word = 0 := by
    rw [readDressed]
    simp [a, even word odd]
  have inverse (z : P.K) (root : z ^ 4 = 1) : z * z ^ 3 = 1 := by
    calc
      _ = z ^ 4 := by ring
      _ = 1 := root
  have read0000 : dressed.sourceValue ![0,0,0,0] = t := by
    rw [readDressed]
    simp [a, vac, scaleNZ]
  have read0011 : dressed.sourceValue ![0,0,1,1] = t := by
    rw [readDressed]
    change t * (b * 1 * b ^ 3) = t
    rw [mul_one, inverse b bRoot, mul_one]
  have read1100 : dressed.sourceValue ![1,1,0,0] = t := by
    rw [readDressed]
    change t * (c * c ^ 3 * 1) = t
    rw [mul_one, inverse c cRoot, mul_one]
  have read0101 : dressed.sourceValue ![0,1,0,1] = t * (e₃ * u * v * alpha) := by
    rw [readDressed]
    exact congrArg (t * ·) phaseB
  have read0110 : dressed.sourceValue ![0,1,1,0] = t * (e₁ * e₃ * v * alpha) := by
    rw [readDressed]
    change t * (A * c ^ 3 * 1) = _
    rw [mul_one, phaseA]
  have read1001 : dressed.sourceValue ![1,0,0,1] = t * (u * alpha) := by
    rw [readDressed]
    change t * (D * 1 * b ^ 3) = _
    rw [mul_one, phaseD]
  have read1010 : dressed.sourceValue ![1,0,1,0] = t * (e₂ * alpha) := by
    rw [readDressed]
    change t * (G * 1 * 1) = _
    rw [mul_one, mul_one, phaseG]
  have read1111 : dressed.sourceValue ![1,1,1,1] = t * (e₃ * e₄) := by
    rw [readDressed]
    exact congrArg (t * ·) phaseTop
  let child := caiFuLemma46QuaternaryZeroChild dressed binary.boundary binary.boundary pin.boundary
  obtain ⟨read000, read011, read101, read110⟩ :=
    caiFuLemma46QuaternaryZeroChild_scaledEvenEntries dressed binary.boundary binary.boundary pin.boundary
      leftWire leftWire pin.boundary_table t
      (e₃ * u * v * alpha) (e₁ * e₃ * v * alpha) (u * alpha) (e₂ * alpha) (e₃ * e₄)
      read0000 read0011 read0101 read0110 read1001 read1010 read1100 read1111 dressedEven
  have childEven (word : Fin 3 → Fin 2) (odd : booleanHammingWeight word % 2 = 1) :
      child.sourceValue word = 0 := by
    have hword : word = ![word 0,word 1,word 2] := by
      funext i
      fin_cases i <;> rfl
    exact (congrArg child.sourceValue hword).trans
      (caiFuLemma46QuaternaryZeroChild_oddZero dressed binary.boundary binary.boundary pin.boundary
        leftWire leftWire pin.boundary_table dressedEven (word 0) (word 1) (word 2) (by rw [← hword, odd]; decide))
  let factor := t ^ 2 * 2
  have factorNZ : factor ≠ 0 := mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ scaleNZ)) (by norm_num)
  have h000 : child.sourceValue ![0,0,0] = factor := read000
  have h101 : child.sourceValue ![1,0,1] = factor * (e₁ * v) := by
    rw [read101, mul_assoc (2 : P.K),
      caiFuLemma46QuaternaryPair_middleProduct e₁ e₃ u v alpha he₃ hu hv alphaSq]
    exact (mul_assoc _ _ _).symm
  have h110 : child.sourceValue ![1,1,0] = t ^ 2 * (e₃ * (e₁ + e₂)) := by
    rw [read110, caiFuLemma46QuaternaryPair_crossSum e₁ e₂ e₃ u v alpha hu hv alphaSq]
  obtain ⟨x₁, x₂, hx₁, hx₂, shape⟩ : ∃ x₁ x₂ : P.K, x₁ ^ 2 = 1 ∧ x₂ ^ 2 = 1 ∧
      ((child.sourceValue ![0,1,1] = 0 ∧
        child.sourceValue ![1,0,1] = factor * x₁ ∧ child.sourceValue ![1,1,0] = factor * x₂) ∨
       (child.sourceValue ![0,1,1] = factor * x₁ ∧
        child.sourceValue ![1,0,1] = factor * x₂ ∧ child.sourceValue ![1,1,0] = 0)) := by
    have hv' : (e₁ * v) ^ 2 = 1 := by rw [mul_pow, he₁, hv, one_mul]
    rcases caiFuLemma46QuaternaryPair_signAlternatives e₁ e₂ e₃ e₄ he₁ he₂ he₃ he₄ signs with h | h
    · refine ⟨e₁ * v, e₃ * e₁, hv', by rw [mul_pow, he₃, he₁, one_mul], Or.inl ⟨?_, h101, ?_⟩⟩
      · rw [read011, h.1, mul_zero]
      · rw [h110, h.2]
        exact (mul_assoc _ _ _).symm
    · refine ⟨1, e₁ * v, one_pow _, hv', Or.inr ⟨?_, h101, ?_⟩⟩
      · rw [read011, h.1, mul_one]
      · rw [h110, h.2, mul_zero]
  obtain ⟨diagonal, read⟩ := caiFuThreePointEvenTernary_exists_scaledDiagonal child
    binary.boundary leftWire childEven factor (factor * x₁) (factor * x₂) h000
    (shape.imp id Or.inr)
  let ratio := 2 * x₁ * x₂
  have ratioSquare : ratio ^ 2 = 4 := by
    dsimp only [ratio]
    rw [mul_pow, mul_pow, hx₁, hx₂]
    norm_num
  have ratioNZ : ratio ≠ 0 := by
    intro zero
    norm_num [zero] at ratioSquare
  have notRoot : ratio ^ 4 ≠ 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, ratioSquare]
    norm_num
  refine ⟨diagonal, factor ^ 2, ratio, pow_ne_zero _ factorNZ, ratioNZ, notRoot, fun x y => ?_⟩
  rw [read, show (2 : P.K) * (factor * x₁) * (factor * x₂) = factor ^ 2 * ratio by
    dsimp only [ratio]
    ring]

end SymPlGH.Bridge
