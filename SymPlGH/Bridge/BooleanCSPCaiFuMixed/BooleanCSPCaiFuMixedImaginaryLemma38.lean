module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma38ActualUnary
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuImaginaryUnaryLeftResources
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57EncodedEven

/-!
# The imaginary mixed-parity branch supplies Lemma 3.8

The exact Hadamard roster supplies an outside-affine ordered right
table. Two copies of the imaginary unary supply the left one pin
and the left binary disequality. The named parity gates provide
the unit zero pin and the positive fourth-root probe.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.GHStatement (IsCFGWBinaryAffine)

theorem zero_pin_vector_table {K : Type} [Field K] {palette : Palette K 2}
    (zero : CaiFuZeroPinResource palette) (bit : Fin 2) :
    zero.boundary.sourceValue ![bit] = if bit = 0 then (1 : K) else 0 := by
  have wordEq : ∀ bit : Fin 2, (![bit] : Fin 1 → Fin 2) = fun _ => bit := by decide
  rw [wordEq, zero.boundary_table]

/-- A nonaffine language gives an actual right boundary outside the affine class. -/
theorem caiFuHadamardNonaffine_exists_actualRight
    (P : Presentation 2) (bound : ℕ)
    (notAffine : ¬ Nonempty (FixedLanguageCaiFuComplexAffineData P (languageOfList P.palette.right))) :
    let B := caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation P) bound
    ∃ (arity : ℕ) (source : PaletteFormalBoundary B.palette (fun _ : Fin arity => false)),
      ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature B source) := by
  let Q := caiFuHadamardRightOnlyPresentation P
  let B := caiFuBoundedEQcPresentation Q bound
  obtain ⟨label, outside⟩ := caiFuHadamardRightOnly_exists_literalNonaffine P notAffine
  let row := Q.palette.right.get label
  let source := caiFuActualRightSourceBoundary B.palette label row.arity rfl
  have table := caiFuNamedRightBoundary_value_of_lookup B label row rfl
  have same : caiFuComplexBoundarySignature B source = row.map (presentationComplexEmbedding Q) := by
    change (⟨row.arity, fun word => presentationComplexEmbedding B (source.sourceValue word)⟩ :
      SymPlGH.Statement.Signature ℂ 2) = ⟨row.arity, fun word => presentationComplexEmbedding Q (row.table word)⟩
    apply congrArg (fun weights => (⟨row.arity, weights⟩ : SymPlGH.Statement.Signature ℂ 2))
    funext word
    exact congrArg (presentationComplexEmbedding B) (congrFun table word)
  exact ⟨row.arity, source, same.symm ▸ outside⟩

/-- If the language is not affine, the bounded Hadamard-transformed palette has an actual unary
    whose ratio is not a fourth root of unity. -/
theorem caiFuHadamardNonaffine_exists_actualNonFourthUnary
    (P : Presentation 2) (bound : ℕ)
    (resources : CaiFuLemma38PinResources
      (caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation P) bound).palette)
    (probe : PaletteFormalBoundary
      (caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation P) bound).palette
      (fun _ : Fin 1 => true))
    (weight scale : P.K) (root : weight ^ 4 = 1) (scaleNe : scale ≠ 0)
    (probeRead : ∀ bit : Fin 2, probe.sourceValue ![bit] = scale * (if bit = 0 then 1 else weight))
    (notAffine : ¬ Nonempty (FixedLanguageCaiFuComplexAffineData P (languageOfList P.palette.right))) :
    let B := caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation P) bound
    ∃ (unary : PaletteFormalBoundary B.palette (fun _ : Fin 1 => false)) (scalar ratio : P.K),
      scalar ≠ 0 ∧ ratio ≠ 0 ∧ ratio ^ 4 ≠ 1 ∧
        ∀ bit : Fin 2, unary.sourceValue ![bit] = scalar * (if bit = 0 then 1 else ratio) := by
  obtain ⟨arity, source, outside⟩ := caiFuHadamardNonaffine_exists_actualRight P bound notAffine
  exact resources.exists_nonFourthRightUnary probe weight scale root scaleNe probeRead source outside

/-- A positive probe built from a unary of the bounded `EQ` presentation. -/
def caiFuBoundedEQcPositiveProbe
    (Q : Presentation 2) (bound : ℕ) (wide : 1 ≤ bound)
    (unary : PaletteFormalBoundary (caiFuBoundedEQcPresentation Q bound).palette (fun _ : Fin 1 => false)) :
    PaletteFormalBoundary (caiFuBoundedEQcPresentation Q bound).palette (fun _ : Fin 1 => true) :=
  turnOneNegativePort _ unary (caiFuBoundedEQcEvenParity Q.palette.right bound 1 wide).boundary

/-- The positive probe in the bounded equality presentation has the values of the given unary. -/
theorem caiFuBoundedEQcPositiveProbe_table
    (Q : Presentation 2) (bound : ℕ) (wide : 1 ≤ bound)
    (unary : PaletteFormalBoundary (caiFuBoundedEQcPresentation Q bound).palette (fun _ : Fin 1 => false))
    (bit : Fin 2) :
    (caiFuBoundedEQcPositiveProbe Q bound wide unary).sourceValue ![bit] = unary.sourceValue ![bit] := by
  let B := caiFuBoundedEQcPresentation Q bound
  let binary := caiFuBoundedEQcEvenParity Q.palette.right bound 1 wide
  have read := congrFun (caiFuRightUnary_throughEquality B.palette unary binary.boundary
    (fun word => congrFun (binary.binary_cap_table B.palette) word)) ![bit]
  exact read

/-- The pin resources in the imaginary branch. -/
noncomputable def caiFuBoundedEQcImaginaryPinResources
    (Q : Presentation 2) (bound : ℕ) (wide : 3 ≤ bound)
    (unary : PaletteFormalBoundary (caiFuBoundedEQcPresentation Q bound).palette (fun _ : Fin 1 => false))
    (scalar weight : Q.K) (scalarNe : scalar ≠ 0) (square : weight ^ 2 = -1)
    (table : ∀ bit : Fin 2, unary.sourceValue ![bit] = scalar * (if bit = 0 then 1 else weight)) :
    CaiFuLemma38PinResources (caiFuBoundedEQcPresentation Q bound).palette := by
  let _ : CharZero Q.K := algebraRat.charZero Q.K
  let zero := caiFuBoundedEQcZeroPin Q.palette.right bound
  let ternary := caiFuBoundedEQcEvenParity Q.palette.right bound 2 (by omega)
  let quaternary := caiFuBoundedEQcEvenParity Q.palette.right bound 3 wide
  let one := caiFuImaginaryLeftOneProbe ternary unary
  let swap := caiFuImaginaryLeftDisequality quaternary unary
  let capScale := 2 * scalar ^ 2 * weight
  have capNe := caiFuImaginaryTwoCaps_scale_ne_zero scalar weight scalarNe square
  have readSwap (output input : Fin 2) :
      swap.sourceValue ![output,input] = if input = output + 1 then capScale else 0 := by
    rw [caiFuImaginaryLeftDisequality_table quaternary unary scalar weight square table]
    fin_cases output <;> fin_cases input <;> norm_num [capScale]
  exact ⟨zero.boundary, one, swap, 1, capScale, capScale, one_ne_zero, capNe, capNe, zero_pin_vector_table zero,
    caiFuImaginaryLeftOneProbe_readOne ternary unary scalar weight square table, readSwap⟩

/-- The pin resources from a right one-boundary. -/
noncomputable def caiFuBoundedEQcRightOnePinResources
    (Q : Presentation 2) (bound : ℕ) (wide : 2 ≤ bound)
    (rightOne : PaletteFormalBoundary (caiFuBoundedEQcPresentation Q bound).palette (fun _ : Fin 1 => false))
    (scalar : Q.K) (scalarNe : scalar ≠ 0)
    (table : ∀ bit : Fin 2, rightOne.sourceValue ![bit] = if bit = 1 then scalar else 0) :
    CaiFuLemma38PinResources (caiFuBoundedEQcPresentation Q bound).palette := by
  let B := caiFuBoundedEQcPresentation Q bound
  let zero := caiFuBoundedEQcZeroPin Q.palette.right bound
  let ternary := caiFuBoundedEQcEvenParity Q.palette.right bound 2 wide
  let leftOne := caiFuBoundedEQcPositiveProbe Q bound (by omega) rightOne
  have read (bit : Fin 2) : leftOne.sourceValue ![bit] = if bit = 1 then scalar else 0 :=
    (caiFuBoundedEQcPositiveProbe_table Q bound (by omega) rightOne bit).trans (table bit)
  exact CaiFuLemma38PinResources.ofRightOne (P := B) zero.boundary leftOne 1 scalar one_ne_zero scalarNe
    (zero_pin_vector_table zero) read rightOne scalar scalarNe table ternary

/-- An imaginary unary with a nonaffine language gives a right unary with ratio not a fourth root
    of unity. -/
theorem caiFuHadamardImaginaryUnary_nonaffine_exists_nonFourthRightUnary
    (P : Presentation 2) (bound : ℕ) (wide : 3 ≤ bound)
    (unary : PaletteFormalBoundary
      (caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation P) bound).palette
      (fun _ : Fin 1 => false))
    (scalar weight : P.K) (scalarNe : scalar ≠ 0) (square : weight ^ 2 = -1)
    (table : ∀ bit : Fin 2, unary.sourceValue ![bit] = scalar * (if bit = 0 then 1 else weight))
    (notAffine : ¬ Nonempty (FixedLanguageCaiFuComplexAffineData P (languageOfList P.palette.right))) :
    let B := caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation P) bound
    ∃ (right : PaletteFormalBoundary B.palette (fun _ : Fin 1 => false)) (s w : P.K),
      s ≠ 0 ∧ w ≠ 0 ∧ w ^ 4 ≠ 1 ∧
        ∀ bit : Fin 2, right.sourceValue ![bit] = s * (if bit = 0 then 1 else w) := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  let Q := caiFuHadamardRightOnlyPresentation P
  let resources := caiFuBoundedEQcImaginaryPinResources Q bound wide unary scalar weight scalarNe square table
  let probe := caiFuBoundedEQcPositiveProbe Q bound (by omega) unary
  have probeRead (bit : Fin 2) : probe.sourceValue ![bit] = scalar * (if bit = 0 then 1 else weight) := by
    exact (caiFuBoundedEQcPositiveProbe_table Q bound (by omega) unary bit).trans (table bit)
  have root : weight ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, square]
    norm_num
  exact caiFuHadamardNonaffine_exists_actualNonFourthUnary P bound resources probe weight scalar root scalarNe
    probeRead notAffine

end SymPlGH.Bridge
