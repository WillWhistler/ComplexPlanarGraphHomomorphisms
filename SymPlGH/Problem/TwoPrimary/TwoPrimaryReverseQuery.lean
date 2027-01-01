module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryReverseValue
public import SymPlGH.Problem.Odd.OddCyclicQuadraticNetworkProgram
public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductLocalValue
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# The reverse query with an exact odd quadratic packet printer

The fixed-product evaluator sums the supplied local odd packets over
their common affine support. The oracle sees only the retained
two-primary palette, on the original legal plane graph.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical

noncomputable section

abbrev TwoPrimaryReverseQuery.ValueBits (F : ExactFieldPresentation) := valueBitEncoding F.toValueCodecPresentation
open TwoPrimaryReverseQuery

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : TwoPrimaryMarkLift (m := m) (n := n) P R}
  {O : TwoPrimaryOriginalBlock D} (F : WholeWordOddFields O)
  {A : Type} [AddCommGroup A]

/-- A source-specific packet printer and its exact odd table laws.
The fixed-product extension evaluator supplies the actual sum. -/
structure WholeWordOddPackets (C : FixedAffineProductPresentation A) (basis : Fin m ≃ A) where
  printer : Program (ResidueInput R)
    (FixedProductLocalQuadraticNetworkWord (P.field.cyclicNetworkCodecPresentation m))
    (residueInputBits R)
    (fixedProductLocalQuadraticNetworkEncoding (P.field.cyclicNetworkCodecPresentation m))
  width : ∀ input, (printer.run input).2.1 = (printer.run input).1 * C.factorCount
  quadratic : ∀ input,
    C.FixedProductLocalNetworkEasy (P.field.cyclicNetworkCodecPresentation m)
      (qbarComplexEmbedding.comp P.field.intoQbar) (printer.run input)
  semantics : ∀ input,
    C.fixedProductLocalNetworkValue (P.field.cyclicNetworkCodecPresentation m) basis (printer.run input) =
      oddGraphValue F input.val

namespace WholeWordOddPackets

variable {F} {C : FixedAffineProductPresentation A} {basis : Fin m ≃ A}
  (packets : WholeWordOddPackets F C basis)

end WholeWordOddPackets

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate all original legal words using one retained-palette
oracle query. The other exact factor is computed in the fixed field. -/
theorem exists_reverseFiniteQuery_of_oddProgram
    (program : Program (ResidueInput R) P.field.K (residueInputBits R) (ValueBits P.field))
    (program_read : ∀ input, program.run input = oddGraphValue F input.val) :
    ∃ Q : StructuredFiniteQuery (residueInputBits R) (residueInputBits D.inducedGrading)
      (ValueBits P.field) (ValueBits P.field)
      (residueValue R) (residueValue (P := D.inducedPalette) D.inducedGrading),
      ∀ input, (Q.queries input).length = 1 := by
  let source := projectFirst (residueInputBits R) (ValueBits P.field)
  let answer := projectSecond (residueInputBits R) (ValueBits P.field)
  let recover := (bitizedFieldMultiplicationProgram P.field.toValueCodecPresentation).comp
    ((program.comp source).fanout answer)
  refine ⟨(ProgramRecovery.toStructuredFiniteQuery {
    transformProgram := D.projectInputProgram,
    recoverProgram := recover,
    correct := fun input => ?_ } 0),fun _ => rfl⟩
  change Mul.mul (α := P.field.K) (program.run input)
    (residueValue (P := D.inducedPalette) D.inducedGrading (D.projectInput input)) = residueValue R input
  rw [program_read]
  exact (residueValue_factor F input).symm

namespace WholeWordOddPackets

variable {F} {C : FixedAffineProductPresentation A} {basis : Fin m ≃ A}
  (packets : WholeWordOddPackets F C basis)

end WholeWordOddPackets
end
end SymPlGH.TwoSorted.TwoPrimaryMarkLift
