module

public import SymPlGH.Paper.FiniteQueryReductions
public import SymPlGH.Paper.FormHardnessMultiplicities
public import SymPlGH.Paper.FormHardnessMultiplicitiesSorted

/-!
# Lemma 20.4, the reduction: a block reduces to its block without magnitudes

For a purified block that satisfies the profile law and admissible multiplicities, the
bipartite problem of `B` reduces to that of `B̂`, and for a nonbipartite block `Pl-GH(B)`
reduces to `Pl-GH(B̂)`; in particular the problem of `B` is in FP if that of `B̂` is. For a
nonbipartite block the reduction asks one question, on the same graph: the value of `B` is a
product over the vertices of a factor of the degree times the value of `B̂`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.WithoutMagnitudesReduces

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Structure
open PlanarHom.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open SymPlGH.Paper.FormHardness
open scoped Classical

/-- **Lemma 20.4, the reduction**, a nonbipartite block: `Pl-GH(B)` reduces to `Pl-GH(B̂)`
for admissible multiplicities `ν`, by one question on the same graph (the value identity), and
the problem of `B` is in FP if that of `B̂` is. -/
theorem lemma20_4_nonbipartite {q : ℕ} (I : OrdinaryLift.Input q) (ν : Fin I.n → ℕ)
    (hν : AdmissibleProfileMultiplicity I.p ν) :
    Nonempty (PublicFiniteQuery I.P (I.liftWith ν hν)) ∧
    (∀ input : PlaneGraphInput, SymPlGH.GHStatement.value I.P input =
      if degreeScalarProduct (twinQuotientPresentation I.P)
          (multiplicityProfileScalar I.h I.h_pos I.p ν) input = 0 then 0
      else degreeScalarProduct (twinQuotientPresentation I.P)
          (amplitudeProfileScalar I.h I.h_pos I.p (fun a => ((I.b a : ℚ) : I.P.field.K))) input /
        degreeScalarProduct (twinQuotientPresentation I.P)
          (multiplicityProfileScalar I.h I.h_pos I.p ν) input *
        SymPlGH.GHStatement.value (I.liftWith ν hν) input) ∧
    (HasPolynomialTimeAlgorithm (I.liftWith ν hν) → HasPolynomialTimeAlgorithm I.P) :=
  ⟨⟨I.blockQuery ν hν⟩, I.value_eq_liftWith ν hν, I.fp_of_liftWith ν hν⟩

/-- **Lemma 20.4, the reduction**, the bipartite problem: the bipartite problem of `B`
reduces to that of `B̂` for admissible multiplicities on the two sides, and the problem of `B`
is in FP if that of `B̂` is. -/
theorem lemma20_4_bipartite {l r : ℕ} (I : SortedLift.Input l r) (νL : Fin I.rows.n → ℕ)
    (νR : Fin I.cols.n → ℕ) (admissibleL : AdmissibleProfileMultiplicity (I.rows.p I.H) νL)
    (admissibleR : AdmissibleProfileMultiplicity (I.cols.p I.H) νR) :
    Nonempty (PublicFiniteQuery (EdgeProblem.sorted I.F I.B).member.2
      (I.liftWith νL νR).member.2) ∧
    (HasPolynomialTimeAlgorithm (I.liftWith νL νR).member.2 →
      HasPolynomialTimeAlgorithm (EdgeProblem.sorted I.F I.B).member.2) :=
  ⟨I.blockQuery νL νR admissibleL admissibleR, I.fp_of_liftWith νL νR admissibleL admissibleR⟩

end SymPlGH.Paper.WithoutMagnitudesReduces
