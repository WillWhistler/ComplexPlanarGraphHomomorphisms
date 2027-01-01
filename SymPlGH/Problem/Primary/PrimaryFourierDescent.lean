module

public import SymPlGH.Statement.ComplexUnaryExtension
public import SymPlGH.Core.Finite.FiniteRationalPhaseNormalization
public import SymPlGH.Bridge.PresentationComplexEmbedding
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import SymPlGH.Core.PrimaryFourierOrbitMoments
public import SymPlGH.Problem.Primary.PrimaryFourierMomentRealization
public import SymPlGH.Problem.Primary.PrimaryPhaseFieldMap
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Data.PNat.Prime
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# A smaller public block carrying the projected primary moments

One pure retained matrix is accompanied by fixed physical phase
multiplicities carrying all its original projected moments. The
inputs to the parent use legal original words, and the given
public twin measure decreases independently of the phase counts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement
open SymPlGH.Bridge (qbarComplexEmbedding)
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r q m p : ℕ}
    (D : TwinPhaseCompletionData F l r q q)
    (row column : Fin q ≃ Fin m × Fin p) (modulus copies : ℕ)

/-- The reduced quotient and the physical fibres realise the
projected original moment at a chosen same-residue degree. -/
structure PrimaryFourierChild where
  field : ExactFieldPresentation
  old : F.K →ₐ[ℚ] field.K
  fieldCompatible : ∀ x, field.intoQbar (old x) = F.intoQbar x
  leftCount : ℕ
  rightCount : ℕ
  data : TwinPhaseCompletionData field leftCount rightCount p p
  reduced : data.HasReducedCore
  widths : data.UniformZerothMoments
  coreRead : ∀ i j, old (D.core i j) ^ copies = data.core (row i).2 (column j).2
  modulus_dvd : modulus ∣ data.period
  coupon : data.couponExponent = modulus
  degree : Fin modulus → Fin data.period
  degreeGrade : ∀ s, (degree s).val ≡ s.val [MOD modulus]
  neutralDegree : ∀ s, s.val = 0 → (degree s).val = modulus
  scale : ℕ
  scalePositive : 0 < scale
  leftRead : ∀ d i, classMoment data.leftClass data.leftPhase i (degree d).val =
    (scale : field.K) * ∑ a : Fin m, old (D.normalizedMomentAt false d.val (row.symm (a,i))) ^ copies
  rightRead : ∀ d j, classMoment data.rightClass data.rightPhase j (degree d).val =
    (scale : field.K) * ∑ a : Fin m, old (D.normalizedMomentAt true d.val (column.symm (a,j))) ^ copies
  leftPhaseOne : ∀ i, ∃ x, data.leftClass x = i ∧ data.leftPhase x = 1
  rightPhaseOne : ∀ j, ∃ y, data.rightClass y = j ∧ data.rightPhase y = 1
  smaller : twinMeasure data.originalPresentation.symmetricBlockPresentation.interaction <
    twinMeasure D.originalPresentation.symmetricBlockPresentation.interaction
  query : PublicFiniteQuery data.originalPresentation.symmetricBlockPresentation
    D.originalPresentation.symmetricBlockPresentation

end SymPlGH.TwoSorted.TwinPhaseCompletionData
