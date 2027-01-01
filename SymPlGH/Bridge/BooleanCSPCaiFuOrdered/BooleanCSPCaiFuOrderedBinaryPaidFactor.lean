module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedBinaryCorrection
public import SymPlGH.Bridge.Gadget.GadgetCircleBudgetMachine
public import SymPlGH.Statement.FieldPowerProgram

/-!
# Source-paid projective and circle factor for uniform binary replacement

The physical final code stores its circle count in binary. A fixed
block of unary markers per original appended right row pays for that
count; taking its prefix yields exactly one marker per circle. The
same initial marker list pays for the fixed inverse scalar power.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

noncomputable abbrev BooleanCSPCaiFuOrderedBinaryPaidFactor.SourceBits
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K) :=
  caiFuEQcRawSourceBitEncoding
    (P.palette.right ++ [caiFuBinaryCoreSignature table])
open BooleanCSPCaiFuOrderedBinaryPaidFactor

/-- The paid initial physical source has one unit marker per literal
appended right occurrence. -/
noncomputable def caiFuEQcBinaryInitialMarkersProgram
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    (small : ℕ) :
    Program
      (CaiFuEQcRawSource
        (P.palette.right ++ [caiFuBinaryCoreSignature table]))
      (List Unit) (SourceBits P table)
      (listBitEncoding unitBitEncoding) :=
  (caiFuEQcBinaryLiteralMarkerProgram P).comp
    (caiFuEQcBinaryInitialHostProgram P table small)

/-- The initial markers program computes the initial markers. -/
@[simp] theorem caiFuEQcBinaryInitialMarkersProgram_run
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    (small : ℕ)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuBinaryCoreSignature table])) :
    (caiFuEQcBinaryInitialMarkersProgram P table small).run input =
      List.replicate
        (caiFuEQcBinaryForeignCount P
          (caiFuEQcBinaryInitialState P table small input).val) () := by
  simp [caiFuEQcBinaryInitialMarkersProgram]
  rfl

/-- Every final physical circle is paid by a fixed number of marker
frames per original binary occurrence, including empty sources. -/
theorem caiFuEQcBinaryFinalPhysical_circles_le_budget
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuBinaryCoreSignature table])) :
    ((caiFuEQcBinaryFinalPhysicalSourceProgram P table actual scalar
      hscalar htable).run input).shape.circles ≤
      ((caiFuEQcBinaryInitialMarkersProgram P table small).run
        input).length * (actual.cert.labelledCode.shape.circles + 3) := by
  rw [caiFuEQcBinaryFinalPhysicalSourceProgram_run,
    caiFuEQcBinaryInitialMarkersProgram_run]
  have h := caiFuEQcBinaryStateAfter_circles_le
    P table actual scalar hscalar htable
    (caiFuEQcBinaryInitialState P table small input)
    (List.replicate
      (caiFuEQcBinaryForeignCount P
        (caiFuEQcBinaryInitialState P table small input).val) ())
  have hzero :
      (caiFuEQcBinaryInitialState P table small input).val.shape.circles =
        0 := by
    unfold caiFuEQcBinaryInitialState
    exact canonicalExtendedHost_circles
      (caiFuBoundedEQcPresentation P
        (caiFuEQcBinarySharedBound P table small input)) []
      [caiFuBinaryCoreSignature table]
      (caiFuEQcBinaryInitialPlaneInput P table small input)
  simpa [hzero] using h

/-- The fixed physical budget is printed by expanding each paid
source occurrence marker by the fixed gadget circle allowance. -/
noncomputable def caiFuEQcBinaryCircleBudgetProgram
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false)) :
    Program
      (CaiFuEQcRawSource
        (P.palette.right ++ [caiFuBinaryCoreSignature table]))
      (List Unit) (SourceBits P table)
      (listBitEncoding unitBitEncoding) :=
  (expandUnitMarkersProgram
    (actual.cert.labelledCode.shape.circles + 3)).comp
      (caiFuEQcBinaryInitialMarkersProgram P table small)

/-- The final numeric circle count is read from the same complete
physical code that the paid query printer uses. -/
noncomputable def caiFuEQcBinaryFinalCircleCountProgram
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    Program
      (CaiFuEQcRawSource
        (P.palette.right ++ [caiFuBinaryCoreSignature table]))
      ℕ (SourceBits P table) natBitEncoding :=
  closedLabelledCirclesProgram.comp
    (caiFuEQcBinaryFinalPhysicalSourceProgram P table actual scalar
      hscalar htable)

/-- A source-paid unary list of exactly the final physical circle
count; the binary count is used only to select a paid prefix. -/
noncomputable def caiFuEQcBinaryFinalCircleMarkersProgram
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    Program
      (CaiFuEQcRawSource
        (P.palette.right ++ [caiFuBinaryCoreSignature table]))
      (List Unit) (SourceBits P table)
      (listBitEncoding unitBitEncoding) :=
  (takeFramedList unitBitEncoding).comp
    ((caiFuEQcBinaryFinalCircleCountProgram
      P table actual scalar hscalar htable).fanout
        (caiFuEQcBinaryCircleBudgetProgram P table actual))

/-- The circle markers program lists one marker per circle of the final source. -/
theorem caiFuEQcBinaryFinalCircleMarkersProgram_length
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuBinaryCoreSignature table])) :
    ((caiFuEQcBinaryFinalCircleMarkersProgram P table actual scalar
      hscalar htable).run input).length =
      ((caiFuEQcBinaryFinalPhysicalSourceProgram P table actual scalar
        hscalar htable).run input).shape.circles := by
  change ((caiFuEQcBinaryCircleBudgetProgram P table actual).run
      input |>.take
        ((caiFuEQcBinaryFinalPhysicalSourceProgram P table actual
          scalar hscalar htable).run input).shape.circles).length = _
  rw [List.length_take]
  have hbudget := expandUnitMarkersProgram_length
    (actual.cert.labelledCode.shape.circles + 3)
    ((caiFuEQcBinaryInitialMarkersProgram P table small).run input)
  change ((caiFuEQcBinaryCircleBudgetProgram P table actual).run
      input).length = _ at hbudget
  rw [hbudget]
  exact min_eq_left (by
    simpa [Nat.mul_comm] using
      (caiFuEQcBinaryFinalPhysical_circles_le_budget
        P table actual scalar hscalar htable input))

/-- The projective correction is a paid power of the fixed inverse
scalar over the literal source occurrence markers. -/
noncomputable def caiFuEQcBinaryScalarPowerProgram
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    (small : ℕ) (scalar : P.K) :
    Program
      (CaiFuEQcRawSource
        (P.palette.right ++ [caiFuBinaryCoreSignature table]))
      P.K (SourceBits P table) P.bitEncoding :=
  P.fieldPowerMarkersProgram.comp
    ((constant (SourceBits P table) P.bitEncoding scalar⁻¹).fanout
      (caiFuEQcBinaryInitialMarkersProgram P table small))

/-- The scalar power program returns the inverse scalar to the number of replaced vertices. -/
@[simp] theorem caiFuEQcBinaryScalarPowerProgram_run
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    (small : ℕ) (scalar : P.K)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuBinaryCoreSignature table])) :
    (caiFuEQcBinaryScalarPowerProgram P table small scalar).run input =
      scalar⁻¹ ^
        ((caiFuEQcBinaryInitialMarkersProgram P table small).run
          input).length := by
  simp [caiFuEQcBinaryScalarPowerProgram]

/-- The free-circle factor is a paid field power, with its unary
exponent selected from the complete physical code. -/
noncomputable def caiFuEQcBinaryCirclePowerProgram
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    Program
      (CaiFuEQcRawSource
        (P.palette.right ++ [caiFuBinaryCoreSignature table]))
      P.K (SourceBits P table) P.bitEncoding :=
  P.fieldPowerMarkersProgram.comp
    ((constant (SourceBits P table) P.bitEncoding (2 : P.K)).fanout
      (caiFuEQcBinaryFinalCircleMarkersProgram
        P table actual scalar hscalar htable))

/-- The circle power program returns `2` to the number of circles. -/
@[simp] theorem caiFuEQcBinaryCirclePowerProgram_run
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuBinaryCoreSignature table])) :
    (caiFuEQcBinaryCirclePowerProgram P table actual scalar hscalar
      htable).run input =
      (2 : P.K) ^
        ((caiFuEQcBinaryFinalPhysicalSourceProgram P table actual scalar
          hscalar htable).run input).shape.circles := by
  simp [caiFuEQcBinaryCirclePowerProgram,
    caiFuEQcBinaryFinalCircleMarkersProgram_length]

/-- Multiply the two independently paid physical factors. -/
noncomputable def caiFuEQcBinaryPaidFactorProgram
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    Program
      (CaiFuEQcRawSource
        (P.palette.right ++ [caiFuBinaryCoreSignature table]))
      P.K (SourceBits P table) P.bitEncoding :=
  P.multiplicationProgram.comp
    ((caiFuEQcBinaryScalarPowerProgram P table small scalar).fanout
      (caiFuEQcBinaryCirclePowerProgram P table actual scalar
        hscalar htable))

/-- The binary factor program computes the factor. -/
@[simp] theorem caiFuEQcBinaryPaidFactorProgram_run
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuBinaryCoreSignature table])) :
    (caiFuEQcBinaryPaidFactorProgram P table actual scalar hscalar
      htable).run input =
      scalar⁻¹ ^
        ((caiFuEQcBinaryInitialMarkersProgram P table small).run
          input).length *
      (2 : P.K) ^
        ((caiFuEQcBinaryFinalPhysicalSourceProgram P table actual scalar
          hscalar htable).run input).shape.circles := by
  simp [caiFuEQcBinaryPaidFactorProgram]

end SymPlGH.Bridge
