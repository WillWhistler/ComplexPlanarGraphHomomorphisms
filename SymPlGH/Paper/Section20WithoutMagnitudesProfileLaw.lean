module

public import SymPlGH.Paper.Section20WithoutMagnitudesReduces
public import SymPlGH.Paper.ProfileLawReduces
public import SymPlGH.Structure.Lift.Reduction

/-!
# Lemmas 20.4 and 20.5 for a block with the printed hypotheses

Lemmas 20.4 and 20.5 for a purified block without zero entry, on a nonempty set of colours,
that satisfies the profile law on both sides, and admissible multiplicities: no other
hypothesis. The block without magnitudes is that of `OrdinaryLift.Input.ofProfileLaws`; the
bipartite block is `SortedLift.Input` itself, whose fields are these hypotheses.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.WithoutMagnitudesProfileLaw

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Structure
open PlanarHom.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open SymPlGH.Paper.FormHardness
open scoped Classical

/-- **Lemma 20.4**, a nonbipartite block with the printed hypotheses: a purified block `P`
without zero entry that satisfies the profile law. For admissible multiplicities `ν`,
`Pl-GH(B)` reduces to `Pl-GH(B̂)` by one question on the same graph (the value identity), and
the problem of `B` is in FP if that of `B̂` is. -/
theorem lemma20_4_nonbipartite_of_laws {q : ℕ} (P : Presentation q) (positive : 0 < q)
    (zeroFree : (EdgeProblem.ordinary P).ZeroFree)
    (purified : (EdgeProblem.ordinary P).Specialized)
    (laws : (EdgeProblem.ordinary P).ProfileLaws)
    (ν : Fin (OrdinaryLift.Input.ofProfileLaws P positive zeroFree purified laws).n → ℕ)
    (hν : AdmissibleProfileMultiplicity
      (OrdinaryLift.Input.ofProfileLaws P positive zeroFree purified laws).p ν) :
    let I := OrdinaryLift.Input.ofProfileLaws P positive zeroFree purified laws
    Nonempty (PublicFiniteQuery P (I.liftWith ν hν)) ∧
    (∀ input : PlaneGraphInput, SymPlGH.GHStatement.value P input =
      if degreeScalarProduct (twinQuotientPresentation I.P)
          (multiplicityProfileScalar I.h I.h_pos I.p ν) input = 0 then 0
      else degreeScalarProduct (twinQuotientPresentation I.P)
          (amplitudeProfileScalar I.h I.h_pos I.p (fun a => ((I.b a : ℚ) : I.P.field.K))) input /
        degreeScalarProduct (twinQuotientPresentation I.P)
          (multiplicityProfileScalar I.h I.h_pos I.p ν) input *
        SymPlGH.GHStatement.value (I.liftWith ν hν) input) ∧
    (HasPolynomialTimeAlgorithm (I.liftWith ν hν) → HasPolynomialTimeAlgorithm P) :=
  WithoutMagnitudesReduces.lemma20_4_nonbipartite
    (OrdinaryLift.Input.ofProfileLaws P positive zeroFree purified laws) ν hν

/-- **Lemma 20.4**, the bipartite problem with the printed hypotheses: a purified block `B`
without zero entry, with nonempty sides, that satisfies the profile law on both sides. For
admissible multiplicities on the two sides the bipartite problem of `B` reduces to that of
`B̂`, and the problem of `B` is in FP if that of `B̂` is. -/
theorem lemma20_4_bipartite_of_laws {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (posL : 0 < l) (posR : 0 < r) (zeroFree : (EdgeProblem.sorted F B).ZeroFree)
    (purified : (EdgeProblem.sorted F B).Specialized)
    (laws : (EdgeProblem.sorted F B).ProfileLaws) :
    let I : SortedLift.Input l r := ⟨F, B, posL, posR, zeroFree, purified, laws⟩
    ∀ (νL : Fin I.rows.n → ℕ) (νR : Fin I.cols.n → ℕ),
      AdmissibleProfileMultiplicity (I.rows.p I.H) νL →
      AdmissibleProfileMultiplicity (I.cols.p I.H) νR →
      Nonempty (PublicFiniteQuery (EdgeProblem.sorted F B).member.2
        (I.liftWith νL νR).member.2) ∧
      (HasPolynomialTimeAlgorithm (I.liftWith νL νR).member.2 →
        HasPolynomialTimeAlgorithm (EdgeProblem.sorted F B).member.2) :=
  fun νL νR admissibleL admissibleR =>
    WithoutMagnitudesReduces.lemma20_4_bipartite ⟨F, B, posL, posR, zeroFree, purified, laws⟩
      νL νR admissibleL admissibleR

/-- **Lemma 20.5**, a nonbipartite block with the printed hypotheses: if the profile law holds,
the problem of the block without magnitudes `B̂` (with any admissible multiplicities) reduces to
that of `B`: it is in FP if that of `B` is, and the problem of `B` is `#P`-hard if that of `B̂`
is. -/
theorem lemma20_5_nonbipartite {q : ℕ} (P : Presentation q) (positive : 0 < q)
    (zeroFree : (EdgeProblem.ordinary P).ZeroFree)
    (purified : (EdgeProblem.ordinary P).Specialized)
    (laws : (EdgeProblem.ordinary P).ProfileLaws)
    (ν : Fin (OrdinaryLift.Input.ofProfileLaws P positive zeroFree purified laws).n → ℕ)
    (hν : AdmissibleProfileMultiplicity
      (OrdinaryLift.Input.ofProfileLaws P positive zeroFree purified laws).p ν) :
    let I := OrdinaryLift.Input.ofProfileLaws P positive zeroFree purified laws
    (HasPolynomialTimeAlgorithm P → HasPolynomialTimeAlgorithm (I.liftWith ν hν)) ∧
      (IsTuringHard (I.liftWith ν hν) → IsTuringHard P) :=
  (OrdinaryLift.Input.ofProfileLaws P positive zeroFree purified laws).liftWith_reduces ν hν

/-- **Lemma 20.5**, the bipartite problem with the printed hypotheses: if the profile law holds
on both sides, the bipartite problem of `B̂` (with any multiplicities on the two sides) reduces
to that of `B`: it is in FP if that of `B` is, and the problem of `B` is `#P`-hard if that of
`B̂` is. -/
theorem lemma20_5_bipartite {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (posL : 0 < l) (posR : 0 < r) (zeroFree : (EdgeProblem.sorted F B).ZeroFree)
    (purified : (EdgeProblem.sorted F B).Specialized)
    (laws : (EdgeProblem.sorted F B).ProfileLaws) :
    let I : SortedLift.Input l r := ⟨F, B, posL, posR, zeroFree, purified, laws⟩
    ∀ (νL : Fin I.rows.n → ℕ) (νR : Fin I.cols.n → ℕ),
      (HasPolynomialTimeAlgorithm (EdgeProblem.sorted F B).member.2 →
          HasPolynomialTimeAlgorithm (I.liftWith νL νR).member.2) ∧
        (IsTuringHard (I.liftWith νL νR).member.2 →
          IsTuringHard (EdgeProblem.sorted F B).member.2) :=
  fun νL νR => SortedLift.Input.liftWith_reduces ⟨F, B, posL, posR, zeroFree, purified, laws⟩ νL νR

end SymPlGH.Paper.WithoutMagnitudesProfileLaw
