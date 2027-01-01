module

public import SymPlGH.Problem.EvenLocalNonzeroRouting
public import SymPlGH.Problem.Flat.FlatCorePaidCyclicFrame
public import SymPlGH.Problem.Native.NativeSchurPumpOddQuotient
public import SymPlGH.Problem.Induction
/-!
# Assemble the even cyclic evaluator and the flat-core branch

The primary reduction and the other tractable cases supply paid
inputs to the even cyclic theorem. Its connected solver works over
the field of the displayed local palette.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Complexity (FP BitEncoding)
open SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Reduction.Exact
open SymPlGH.Record
open scoped Classical BigOperators

abbrev V_routeSAssembly (E : ExactFieldPresentation) := valueBitEncoding E.toValueCodecPresentation

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {frame : FramedProductData P R} {period : ℕ}

namespace FramedCyclicPresentation

/-- The two-power cyclic datum and the even field laws. Periods here
are those of the actual local language associated to the cyclic query. -/
structure IsEvenDatum (frame : FramedProductData P R) (period : ℕ) : Prop where
  entryPower : ∃ a : ℕ, period = 2^a
  leftPower : ∃ a : ℕ, (localPalette frame period).leftOrder = 2^a
  rightPower : ∃ a : ℕ, (localPalette frame period).rightOrder = 2^a
  leftEven : Even (localPalette frame period).leftOrder
  rightEven : Even (localPalette frame period).rightOrder
  leftOddZero : ∀ word, Odd (word.map (localPalette frame period).left_grade).sum →
    gradedProductTable frame.presentation.leftFields word = 0
  rightOddZero : ∀ word, Odd (word.map (localPalette frame period).right_grade).sum →
    gradedProductTable frame.presentation.rightFields word = 0

variable (C : FramedCyclicPresentation frame period)

/-- The exact cyclic input and output encodings, including the
normalizing square-root field of the cyclic presentation. -/
abbrev ValueInFP := FP (BitEncoding.ofLocal C.inputBits) (BitEncoding.ofLocal (V_routeSAssembly C.field)) C.value

/-- A finite-type cyclic language can be evaluated directly or reduced
by a paid query to the even cyclic language used by the checkerboard
algorithm. The second presentation can have a smaller carrier and a
different fixed coefficient field. -/
inductive EvenEvaluationRoute : Prop where
  | direct (algorithm : C.ValueInFP)
  | descend {q' : ℕ} {P' : Presentation q' q'} {R' : ResiduePalette P'}
      {targetFrame : FramedProductData P' R'} {period' : ℕ}
      (target : FramedCyclicPresentation targetFrame period')
      (even : IsEvenDatum targetFrame period') (finite : target.HasFiniteRawType)
      (forward : Nonempty (StructuredFiniteQuery C.inputBits target.inputBits
        (V_routeSAssembly C.field) (V_routeSAssembly target.field) C.value target.value))

end FramedCyclicPresentation

namespace FramedCyclicPresentation

end FramedCyclicPresentation

namespace TwinPhaseCompletionData

open SymPlGH.GHStatement

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
