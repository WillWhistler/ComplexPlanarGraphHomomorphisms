module

public import SymPlGH.Problem.ConjugateEdgeOddParity


/-!
# Conjugate interpolation inside the even-degree planar promise

This is the typed Eulerian form.
The source and all oracle queries have the same planar and even-degree
promise. The public words are the underlying mixed-code words, so the
query and recovery programs pay for the complete printed transcript.
-/

@[expose] public section

namespace SymPlGH.ConjugateInterpolation

open PlanarHom.Complexity
open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

variable {K : Type} [Field K] [Algebra ℚ K] [DecidableEq K]
variable {q u d : ℕ}

/-- Planar valid mixed codes with all degrees even. -/
abbrev EvenPlaneInput (u : ℕ) :=
  {g : MixedCode // g.PlanarValid 2 u ∧ EvenDegree g}

/-- An even plane input as a mixed plane input. -/
def EvenPlaneInput.toPlane (input : EvenPlaneInput u) : MixedPlaneInput u :=
  ⟨input.val, input.property.1⟩

/-- The bit encoding of even plane inputs. -/
def evenSourceBits (u : ℕ) :
    PlanarHom.Complexity.BitEncoding (EvenPlaneInput u) :=
  MixedCode.encoding.restrict (fun g => g.PlanarValid 2 u ∧ EvenDegree g)

/-- The bit encoding of `EvenPlaneInput u`. -/
def evenPlaneBits (u : ℕ) : SymPlGH.BitEncoding (EvenPlaneInput u) :=
  (evenSourceBits u).toFinEncoding

/-- The conjugate-edge value of an even input. -/
def evenConjugateValue (A : Matrix (Fin q) (Fin q) K)
    (conj : K →+* K) (U : Fin u → Fin q → K)
    (w : Fin q → K) (input : EvenPlaneInput u) : K :=
  conjugateValue A conj U w input.toPlane

/-- The plain value of an even input. -/
def evenPlainValue (A : Matrix (Fin q) (Fin q) K)
    (U : Fin u → Fin q → K) (w : Fin q → K)
    (input : EvenPlaneInput u) : K :=
  plainValue A U w input.toPlane

end
end SymPlGH.ConjugateInterpolation
