module

public import SymPlGH.Problem.CommonMomentProfileProgram
public import SymPlGH.Problem.AmplitudeMultiplicityMoment

/-!
# Physical scalar programs for amplitude multiplicity profiles

Both scalar sequences in the multiplicity-lift value identity are
fixed-residue exponential sums. The original sequence uses the
amplitude bases; the lifted sequence uses base one and the chosen
integer multiplicities. Their complete vertex products have physical
programs on the bitized public plane-graph input.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarHom.Complexity
open scoped BigOperators

variable {m n : ℕ} (P : Presentation m)
variable (h : ℕ) (hh : 0 < h)
variable (profile : Fin h → Fin n → P.field.K)

/-- The amplitude profile scalar is computable in polynomial time from a unary input. -/
theorem amplitudeProfileScalar_localFP
    (base : Fin n → P.field.K) :
    FP BitEncoding.unaryNat
      (numberFieldEncoding P.field.planarHomBasis)
      (amplitudeProfileScalar h hh profile base) := by
  have hprogram := residueProfileScalar_polytime
    P.field.planarHomBasis h hh base profile
  exact hprogram.congr (fun _ => rfl)

/-- The multiplicity profile scalar is computable in polynomial time from a unary input. -/
theorem multiplicityProfileScalar_localFP
    (ν : Fin n → ℕ) :
    FP BitEncoding.unaryNat
      (numberFieldEncoding P.field.planarHomBasis)
      (multiplicityProfileScalar h hh profile ν) := by
  have hprogram := residueProfileScalar_polytime
    P.field.planarHomBasis h hh
    (fun _ : Fin n => (1 : P.field.K))
    (fun r a => (ν a : P.field.K) * profile r a)
  apply hprogram.congr
  intro degree
  simp [residueProfileScalar, multiplicityProfileScalar,
    PlanarHom.RankOneEvaluationMachine.factor]

/-- The degree scalar product of the amplitude profile scalar is computable in polynomial time from
    the public input. -/
theorem amplitudeProfileScalar_product_publicFP
    (base : Fin n → P.field.K) :
    FP publicInputBits
      (numberFieldEncoding P.field.planarHomBasis)
      (degreeScalarProduct P
        (amplitudeProfileScalar h hh profile base)) :=
  degreeScalarProduct_publicFP_of_local P _
    (amplitudeProfileScalar_localFP P h hh profile base)

/-- The degree scalar product of the multiplicity profile scalar is computable in polynomial time
    from the public input. -/
theorem multiplicityProfileScalar_product_publicFP
    (ν : Fin n → ℕ) :
    FP publicInputBits
      (numberFieldEncoding P.field.planarHomBasis)
      (degreeScalarProduct P
        (multiplicityProfileScalar h hh profile ν)) :=
  degreeScalarProduct_publicFP_of_local P _
    (multiplicityProfileScalar_localFP P h hh profile ν)

end SymPlGH.GHStatement
