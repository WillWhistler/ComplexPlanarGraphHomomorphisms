module

public import SymPlGH.Core.Finite.FiniteCableAmplitudeGramContraction
public import SymPlGH.Bridge.Group.GroupCopyScaledMarkDiagonal
public import SymPlGH.Problem.GraphMatrix.GraphMatrixCableCode

/-!
# Conditional actual amplitude-Gram cable effect

The local actual resources have complete ordered tables. A separate
embedding certificate says that one actual ordered network contracts
these resources with the displayed incidences. From that precise
physical hypothesis, the finite contraction theorem gives the
amplitude Gram effect and its projective scalar.

The embedding certificate is not constructed in this module. It is
the remaining planar gluing obligation. The
conjugate mark is likewise an actual resource of the chosen palette;
its construction in a conjugate extension is separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d width : ℕ}

/-- Complete local physical resources for one fixed-width amplitude
Gram. `combine` is the supplied cable multiplication table; no group
law is needed to prove the contraction identity. -/
structure ActualCableAmplitudeGramLocals
    (palette : Palette F d) (width : ℕ)
    (combine : (Fin width → Domain d) →
      (Fin width → Domain d) → (Fin width → Domain d))
    (mark conjugateMark : (Fin width → Domain d) → F) where
  uniformCode : OrderedGadget F d (0 + width)
  uniformActual : uniformCode ∈
    (paletteRectangularGadgetClass palette).allowed 0 width
  copyCode : OrderedGadget F d (width + (width + width))
  copyActual : copyCode ∈
    (paletteRectangularGadgetClass palette).allowed
      width (width + width)
  multiplyCode : OrderedGadget F d ((width + width) + width)
  multiplyActual : multiplyCode ∈
    (paletteRectangularGadgetClass palette).allowed
      (width + width) width
  uniformScalar : Fˣ
  copyScalar : Fˣ
  multiplyScalar : Fˣ
  markScalar : Fˣ
  conjugateScalar : Fˣ
  markCode : OrderedGadget F d (width + 0)
  markActual : markCode ∈
    (paletteRectangularGadgetClass palette).allowed width 0
  conjugateCode : OrderedGadget F d (width + 0)
  conjugateActual : conjugateCode ∈
    (paletteRectangularGadgetClass palette).allowed width 0
  markTable : ∀ state : Fin width → Domain d,
    markCode.evaluate (state ∘ Fin.cast (by omega)) =
      (markScalar : F) * mark state
  conjugateTable : ∀ state : Fin width → Domain d,
    conjugateCode.evaluate (state ∘ Fin.cast (by omega)) =
      (conjugateScalar : F) * conjugateMark state
  uniformTable : ∀ state : Fin width → Domain d,
    uniformCode.rectangularOperatorMatrix state
      (fun index : Fin 0 => index.elim0) = uniformScalar
  copyTable : ∀ state first second : Fin width → Domain d,
    copyCode.rectangularOperatorMatrix (Fin.append first second) state =
      if first = state ∧ second = state then (copyScalar : F) else 0
  multiplyTable : ∀ state input output : Fin width → Domain d,
    multiplyCode.rectangularOperatorMatrix output
      (Fin.append state input) =
      if output = combine state input then (multiplyScalar : F) else 0

namespace ActualCableAmplitudeGramLocals

variable {palette : Palette F d}
variable {combine : (Fin width → Domain d) →
  (Fin width → Domain d) → (Fin width → Domain d)}
variable {mark conjugateMark : (Fin width → Domain d) → F}

/-- The value of the uniform code at a state. -/
def uniformValue
    (R : ActualCableAmplitudeGramLocals palette width combine mark conjugateMark)
    (state : Fin width → Domain d) : F :=
  R.uniformCode.rectangularOperatorMatrix state
    (fun index : Fin 0 => index.elim0)

/-- The value of the copy code at a state. -/
def copyValue
    (R : ActualCableAmplitudeGramLocals palette width combine mark conjugateMark)
    (state first second : Fin width → Domain d) : F :=
  R.copyCode.rectangularOperatorMatrix (Fin.append first second) state

/-- The value of the multiplication code at a state. -/
def multiplyValue
    (R : ActualCableAmplitudeGramLocals palette width combine mark conjugateMark)
    (state boundary output : Fin width → Domain d) : F :=
  R.multiplyCode.rectangularOperatorMatrix output
    (Fin.append state boundary)

/-- The value of the mark code at a state. -/
def markValue
    (R : ActualCableAmplitudeGramLocals palette width combine mark conjugateMark)
    (state : Fin width → Domain d) : F :=
  R.markCode.evaluate (state ∘ Fin.cast (by omega))

/-- The value of the conjugate mark code at a state. -/
def conjugateValue
    (R : ActualCableAmplitudeGramLocals palette width combine mark conjugateMark)
    (state : Fin width → Domain d) : F :=
  R.conjugateCode.evaluate (state ∘ Fin.cast (by omega))

/-- The amplitude at a state. -/
def amplitudeValue
    (R : ActualCableAmplitudeGramLocals palette width combine mark conjugateMark)
    (state : Fin width → Domain d) : F :=
  SymPlGH.Core.cableAmplitudeContraction
    R.copyValue R.markValue R.conjugateValue state

/-- The contraction value of two states. -/
def contractionValue
    (R : ActualCableAmplitudeGramLocals palette width combine mark conjugateMark)
    (left right : Fin width → Domain d) : F :=
  SymPlGH.Core.cableGramContraction
    R.uniformValue R.copyValue R.multiplyValue R.amplitudeValue
    left right

/-- The scalar of the entire network before the final diagonal-copy
closure. Projective bend and route factors are recorded separately
by the embedding certificate. -/
def scalar
    (R : ActualCableAmplitudeGramLocals palette width combine mark conjugateMark) :
    Fˣ :=
  R.uniformScalar * R.copyScalar * R.multiplyScalar ^ 2 *
    (R.copyScalar * R.markScalar * R.conjugateScalar) ^ 2

/-- The numerical cable matrix on the full alphabet, including all
zero mark entries. -/
def matrix
    (_R : ActualCableAmplitudeGramLocals palette width combine mark conjugateMark)
    (colour : Fin (d ^ width) ≃ (Fin width → Domain d)) :
    Fin (d ^ width) → Fin (d ^ width) → F :=
  fun left right =>
    ∑ state : Fin width → Domain d,
      (mark (combine state (colour left)) *
        conjugateMark (combine state (colour left))) *
      (mark (combine state (colour right)) *
        conjugateMark (combine state (colour right)))

end ActualCableAmplitudeGramLocals

/-- This is the *explicit remaining physical embedding hypothesis*.
The actual code must have ordered boundary `[left,right]` and the
finite contraction of the supplied local actual codes. -/
structure ActualCableAmplitudeGramEmbedding
    {palette : Palette F d}
    {combine : (Fin width → Domain d) →
      (Fin width → Domain d) → (Fin width → Domain d)}
    {mark conjugateMark : (Fin width → Domain d) → F}
    (R : ActualCableAmplitudeGramLocals palette width combine mark conjugateMark)
    where
  code : OrderedGadget F d ((width + width) + 0)
  actual : code ∈
    (paletteRectangularGadgetClass palette).allowed (width + width) 0
  routeScalar : Fˣ
  contraction : ∀ left right : Fin width → Domain d,
    code.evaluate
      ((Fin.append left right) ∘ Fin.cast (by omega)) =
      (routeScalar : F) * R.contractionValue left right

namespace ActualCableAmplitudeGramEmbedding

variable {palette : Palette F d}
variable {combine : (Fin width → Domain d) →
  (Fin width → Domain d) → (Fin width → Domain d)}
variable {mark conjugateMark : (Fin width → Domain d) → F}
variable {R : ActualCableAmplitudeGramLocals palette width combine mark conjugateMark}

end ActualCableAmplitudeGramEmbedding

end SymPlGH.Bridge
