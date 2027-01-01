module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRecursiveRightStarterLabelProgram
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFourStarterSpectrum
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF3M2ActualInterpolation
public import SymPlGH.Diagram.OrderedGadgetCorollaCoordinateMachine

@[expose] public section

attribute [local simp] Function.swap

/-!
# Common paid right starter for actual left binary factors

The one-port transfer attaches an actual right boundary to the first
port of a symmetric actual left factor. Its ordered raw matrix is the
left matrix times the right matrix. The right starter uses the
transposed transition.
-/

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Matrix

noncomputable section

variable {K : Type} [Field K]

section Factors

variable (palette : Palette K 2)
variable (start : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
variable (factor : PaletteFormalBoundary palette (fun _ : Fin 2 => true))

/-- The two-wire physical factor determines the fixed one-wire
operator, with a literal chosen palette certificate. -/
def chosenWidthOneFactorTransfer : ChosenActualFixedWidthOperator palette 1 := by
  let transfer : PaletteFormalBoundary palette
      (PaletteFlagGadget.standardColour 1 1) :=
    (factor.attachTwoPortAtFirst start (by decide)).relabelColour (by
      funext i
      fin_cases i <;> decide)
  exact {
    actual := ⟨transfer.gadget, ⟨transfer.planar, ⟨transfer.cert, transfer.word⟩⟩⟩
    certificate := transfer.cert
    standard := transfer.word }

/-- The chosen width-one factor transfer uses only allowed labels. -/
theorem chosenWidthOneFactorTransfer_usesLabels {allowed : Bool × ℕ → Prop}
    (startUses : start.UsesLabels allowed) (factorUses : factor.UsesLabels allowed) :
    PaletteCodeUsesLabels allowed (chosenWidthOneFactorTransfer palette start factor).certificate.labelledCode :=
  PaletteFormalBoundary.usesLabels_relabelColour _
    (PaletteFormalBoundary.usesLabels_attachTwoPortAtFirst factorUses startUses (by decide))

/-- The factor transfer has the circles of the factor and of the start. -/
theorem chosenWidthOneFactorTransfer_circles :
    (chosenWidthOneFactorTransfer palette start factor).actual.val.shape.circles =
      factor.gadget.shape.circles + start.gadget.shape.circles := by
  change ((factor.attachTwoPortAtFirst start (by decide)).relabelColour
    (newWord := PaletteFlagGadget.standardColour 1 1) _).gadget.shape.circles = _
  rw [PaletteFormalBoundary.relabelColour_circles]
  exact attachFirst_circles palette factor start _
    factor.uniform_boundaryVertexEnded start.uniform_boundaryVertexEnded

/-- The factor transfer has operator matrix `B * A`. -/
theorem chosenWidthOneFactorTransfer_matrix
    (A B : Matrix (Fin 2) (Fin 2) K) (symmetric : B.IsSymm)
    (startTable : ∀ x y, start.sourceValue ![x,y] = A x y)
    (factorTable : ∀ x y, factor.sourceValue ![x,y] = B x y)
    (row column : Fin 1 → Fin 2) :
    (chosenWidthOneFactorTransfer palette start factor).actual.val.operatorMatrix row column =
      (B * A) (row 0) (column 0) := by
  change ((factor.attachTwoPortAtFirst start (by decide)).relabelColour
      (newWord := PaletteFlagGadget.standardColour 1 1) _).sourceValue (operatorAssignment 1 row column) = _
  have assign : operatorAssignment 1 row column = ![column 0, row 0] := by
    funext i
    fin_cases i <;> rfl
  rw [assign, PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst]
  have leftBits (z : Fin 2) : Fin.cons z (Fin.tail ![column 0,row 0]) = ![z,row 0] := by
    funext i
    fin_cases i <;> rfl
  have rightBits (z : Fin 2) :
      Fin.cons z (fun _ : Fin 1 => (![column 0,row 0] : Fin 2 → Fin 2) 0) = ![z,column 0] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [leftBits, rightBits, factorTable, startTable]
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro z _
  exact congrArg (fun x => x * A z (column 0))
    (symmetric.apply (row 0) z)

private theorem factor_right_power
    (A B : Matrix (Fin 2) (Fin 2) K) (startSymm : A.IsSymm) (factorSymm : B.IsSymm)
    (startTable : ∀ x y, start.sourceValue ![x,y] = A x y)
    (factorTable : ∀ x y, factor.sourceValue ![x,y] = B x y) (i : ℕ) :
    (show Matrix (Fin 2) (Fin 2) K from fun row column =>
      ((chosenWidthOneFactorTransfer palette start factor).actual.val.operatorMatrix ^ i) ![column] ![row]) =
      (A * B) ^ i := by
  let M := (chosenWidthOneFactorTransfer palette start factor).actual.val.operatorMatrix
  have matrix : (show Matrix (Fin 2) (Fin 2) K from fun row column => M ![row] ![column]) =
      B * A := by
    ext row column
    exact chosenWidthOneFactorTransfer_matrix palette start factor A B factorSymm
      startTable factorTable ![row] ![column]
  change (show Matrix (Fin 2) (Fin 2) K from fun row column => (M ^ i) ![column] ![row]) = _
  calc
    _ = (show Matrix (Fin 2) (Fin 2) K from fun row column => (M ^ i) ![row] ![column])ᵀ := rfl
    _ = ((show Matrix (Fin 2) (Fin 2) K from fun row column => M ![row] ![column]) ^ i)ᵀ := by
      rw [guoWilliams_widthOne_matrix_pow]
    _ = _ := by
      rw [Matrix.transpose_pow, matrix, Matrix.transpose_mul, startSymm, factorSymm]

variable (bits : (arity : ℕ) → BitEncoding (SymPlGH.Signature K 2 arity))

/-- Prints the starter and its powers of the fixed transfer as a literal label word. -/
def chosenWidthOneFactorStarterProgram :
    Program (List Unit) (PaletteLabelledOpenBoundary palette (fun _ : Fin 2 => false))
      (listBitEncoding unitBitEncoding)
      (paletteLabelledOpenBoundaryEncoding palette (fun _ : Fin 2 => false)) :=
  let transfer := chosenWidthOneFactorTransfer palette start factor
  (chosenWidthOneRightStarterLabelledProgram palette start bits transfer).certifyOutput
    (fun markers => ⟨chosenWidthOneRightStarterBoundary palette start transfer markers, rfl⟩)

/-- The factor starter program prints the width-one right starter built from the factor transfer. -/
theorem chosenWidthOneFactorStarterProgram_exact (markers : List Unit) :
    (chosenWidthOneFactorStarterProgram palette start factor bits).run markers =
      PaletteLabelledOpenBoundary.ofBoundary (chosenWidthOneRightStarterBoundary palette start
        (chosenWidthOneFactorTransfer palette start factor) markers) :=
  Subtype.ext rfl

include bits in
/-- If the start and factor boundaries have symmetric value matrices `A` and `B`, the factor
    starter with `m` markers has value matrix `(A B)ᵐ A`. -/
theorem chosenWidthOneFactorStarter_value
    (A B : Matrix (Fin 2) (Fin 2) K) (startSymm : A.IsSymm) (factorSymm : B.IsSymm)
    (startTable : ∀ x y, start.sourceValue ![x,y] = A x y)
    (factorTable : ∀ x y, factor.sourceValue ![x,y] = B x y)
    (markers : List Unit) (x y : Fin 2) :
    (chosenWidthOneRightStarterBoundary palette start
      (chosenWidthOneFactorTransfer palette start factor) markers).sourceValue ![x,y] =
      (((A * B) ^ markers.length) * A) x y := by
  let transfer := chosenWidthOneFactorTransfer palette start factor
  change (chosenWidthOneRightStarterBoundary palette start transfer markers).gadget.evaluate ![x,y] = _
  rw [chosenWidthOneRightStarterBoundary_gadget palette start bits transfer]
  have value := actualWidthOneRightStarterPowerProgram_value palette start bits transfer.actual markers x y
  change ((actualWidthOneRightStarterPowerProgram palette start bits transfer.actual).run markers).val.evaluate ![x,y] = _ at value
  have matrix : actualRightStarterGMatrix start = A := Matrix.ext startTable
  rw [factor_right_power palette start factor A B startSymm factorSymm startTable factorTable, matrix] at value
  exact value

include bits in
/-- The factor starter with `m` markers has the circles of the start plus `m` times the circles of
    the factor transfer. -/
theorem chosenWidthOneFactorStarter_circles (markers : List Unit) :
    (chosenWidthOneRightStarterBoundary palette start
      (chosenWidthOneFactorTransfer palette start factor) markers).gadget.shape.circles =
      start.gadget.shape.circles +
        markers.length * (chosenWidthOneFactorTransfer palette start factor).actual.val.shape.circles := by
  rw [chosenWidthOneRightStarterBoundary_gadget palette start bits,
    actualWidthOneRightStarterPowerProgram_circles, actualFixedPowerWidthOneProgram_circles]

end Factors

/-- The chosen width-one transfer of a left binary factor. -/
def guoWilliamsChosenFactorTransfer (a b : K)
    (factor : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true)) :
    ChosenActualFixedWidthOperator (guoWilliamsF2Palette a b) 1 :=
  chosenWidthOneFactorTransfer (guoWilliamsF2Palette a b) (guoWilliamsF2GeneratorBoundary a b) factor

/-- The chosen factor transfer has as many closed circles as its factor. -/
theorem guoWilliamsChosenFactorTransfer_circles (a b : K)
    (factor : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true)) :
    (guoWilliamsChosenFactorTransfer a b factor).actual.val.shape.circles = factor.gadget.shape.circles := by
  change (chosenWidthOneFactorTransfer _ _ _).actual.val.shape.circles = _
  have generatorFree : (guoWilliamsF2GeneratorBoundary a b).gadget.shape.circles = 0 :=
    PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _
  rw [chosenWidthOneFactorTransfer_circles, generatorFree, Nat.add_zero]

variable (P : Presentation 2) (a b : P.K)
variable (factor : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true))

private def factorSignatureEncoding (arity : ℕ) : BitEncoding (SymPlGH.Signature P.K 2 arity) :=
  canonicalSignatureEncoding (valueBitEncoding P) 2 arity

/-- The actual right starter for one fixed factor, with a paid-length
iteration list. -/
def guoWilliamsStarterFactorBoundary (markers : List Unit) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false) :=
  chosenWidthOneRightStarterBoundary (guoWilliamsF2Palette a b)
    (guoWilliamsF2GeneratorBoundary a b) (guoWilliamsChosenFactorTransfer a b factor) markers

/-- For a factor with symmetric table `B`, the starter factor boundary on `markers` is `(G * B) ^
    markers.length * G`, with `G` the generator. -/
theorem guoWilliamsStarterFactorBoundary_value
    (B : Matrix (Fin 2) (Fin 2) P.K) (symmetric : B.IsSymm)
    (factorTable : ∀ x y, factor.sourceValue ![x,y] = B x y)
    (markers : List Unit) (x y : Fin 2) :
    (guoWilliamsStarterFactorBoundary P a b factor markers).sourceValue ![x,y] =
      (((guoWilliamsGenerator a b * B) ^ markers.length) * guoWilliamsGenerator a b) x y :=
  chosenWidthOneFactorStarter_value _ _ factor (factorSignatureEncoding P) _ B
    (guoWilliamsGenerator_isSymm a b) symmetric
    (fun x y => congrFun (guoWilliamsF2GeneratorBoundary_sourceValue a b) ![x,y])
    factorTable markers x y

/-- The common starter preserves circle freedom once its fixed
transfer has that property. -/
theorem guoWilliamsStarterFactorBoundary_circles_of_transfer
    (transferFree : (guoWilliamsChosenFactorTransfer a b factor).actual.val.shape.circles = 0)
    (markers : List Unit) :
    (guoWilliamsStarterFactorBoundary P a b factor markers).gadget.shape.circles = 0 := by
  have generatorFree : (guoWilliamsF2GeneratorBoundary a b).gadget.shape.circles = 0 :=
    PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _
  unfold guoWilliamsStarterFactorBoundary guoWilliamsChosenFactorTransfer
  rw [chosenWidthOneFactorStarter_circles _ _ _ (factorSignatureEncoding P),
    ← guoWilliamsChosenFactorTransfer, transferFree, generatorFree, Nat.mul_zero, Nat.zero_add]

end

end SymPlGH.Bridge
