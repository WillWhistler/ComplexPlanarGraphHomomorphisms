module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPolynomialAffineParityConversion
public import SymPlGH.Problem.Binary.BinaryAffineRealSignChart

/-!
# Quadratic phases on affine support

Expand the quadratic on its free coordinates, use the
Cai–Fu polynomial to parity-row conversion, and read those rows at
the literal selected source ports.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open SymPlGH.Statement SymPlGH.Core
open LinearMap (BilinForm)

noncomputable section

/-- A mod-four quadratic on the selected free coordinates is a
Cai–Fu affine phase on the full supported signature. -/
theorem BinaryAffineCoordinateChart.isCFGWBinaryAffine_of_fourthQuadratic
    {K : Type} [Field K] (ι scale : K)
    {f : Statement.Signature K 2} (chart : BinaryAffineCoordinateChart f)
    (affine : IsBinaryAffineSupport f)
    {B : BilinForm (ZMod 2) (Fin chart.dimension → ZMod 2)}
    (phase : BooleanModFourQuadratic B)
    (exactTable : ∀ x, f.table (chart.word x) = scale * fourthPhase ι (phase x)) :
    IsCFGWBinaryAffine ι f := by
  let polynomial : CaiFuAffinePolynomial chart.dimension :=
    ⟨0, fun i => phase (Pi.single i 1), fun i j => B (Pi.single i 1) (Pi.single j 1)⟩
  let terms := affineParityTermsOnPorts chart.ports (affinePolynomialTerms polynomial)
  have exponent (x : Fin chart.dimension → ZMod 2) : polynomial.rawExponent x = phase x := by
    simpa only [polynomial, CaiFuAffinePolynomial.rawExponent, zero_add] using (phase.coordinateExpansion x).symm
  obtain ⟨rows, support⟩ := affine
  refine ⟨scale, rows, terms, fun word => ?_⟩
  by_cases inside : BinaryAffineSupport rows word
  · obtain ⟨x, lifted⟩ := (chart.support_iff word).mp ((support word).mpr inside)
    have same : chart.word x = word := (binaryWordBitsEquiv f.arity).injective
      ((chart.bits_word x).trans lifted)
    have coordinates : binaryWordBits word ∘ chart.ports = x := by
      funext i
      exact (congrFun lifted (chart.ports i)).symm.trans (chart.selected x i)
    rw [ite_eq_left inside, ← same, exactTable, same]
    simp only [terms, affineParityTermsOnPorts_rawExponent, coordinates, affinePolynomialTerms_rawExponent, exponent]
  · rw [ite_eq_right inside]
    by_contra nonzero
    exact inside ((support word).mp nonzero)

/-- An ordinary quadratic sign is the even mod-four case of the
same affine phase conversion. -/
theorem BinaryAffineCoordinateChart.isCFGWBinaryAffine_of_realQuadratic
    {K : Type} [Field K] (ι scale : K) (root : ι ^ 2 = -1)
    {f : Statement.Signature K 2} (chart : BinaryAffineCoordinateChart f)
    (affine : IsBinaryAffineSupport f)
    {B : BilinForm (ZMod 2) (Fin chart.dimension → ZMod 2)}
    (phase : BooleanQuadraticRefinement B)
    (signed : ∀ x, f.table (chart.word x) = scale * booleanSign (phase x)) :
    IsCFGWBinaryAffine ι f := by
  let lifted : BooleanModFourQuadratic B := {
    toFun := fun x => evenLift (phase x)
    polar := by
      intro x y
      rw [phase.polar, evenLift_add, evenLift_add] }
  apply chart.isCFGWBinaryAffine_of_fourthQuadratic ι scale affine lifted
  intro x
  change f.table (chart.word x) = scale * fourthPhase ι (evenLift (phase x))
  rw [fourthPhase_evenLift _ root]
  exact signed x

end

end SymPlGH.GHStatement
