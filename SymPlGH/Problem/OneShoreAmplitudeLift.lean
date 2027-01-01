module

public import SymPlGH.Problem.OneShoreAmplitudeLiftValue
public import SymPlGH.Problem.TwoSorted.TwoSortedOneShoreDegreeProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicForwardAll
public import SymPlGH.Problem.Bipartite.BipartitePublicReverseAll

/-!
# Costed one-shore amplitude lift

Admissibility permits recovery of the original block from the
multiplicity lift. The other direction queries a regularized block
with the same normalized class moments.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.LeftAmplitudeChart

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement (PublicFiniteQuery MultiplicityFibre AdmissibleProfileMultiplicity
  amplitudeProfileScalar multiplicityProfileScalar)
open PlanarHom.Complexity
open SymPlGH.Reduction.Exact
open scoped Classical

variable {field : ExactFieldPresentation} {l n h c : ℕ}
    {Fibre : Fin c → Type} [∀ i, Fintype (Fibre i)] (D : LeftAmplitudeChart field l n h Fibre)
variable {r d m : ℕ} (rightClass : Fin r → Fin d) (rightWeight : Fin r → field.K)
    (core : Fin c → Fin d → field.K)
variable (ν : Fin n → ℕ) (numbering : Fin m ≃ (Σ i, MultiplicityFibre D.level ν i))

theorem amplitudeScalar_localFP (base : Fin n → field.K) :
    FP BitEncoding.unaryNat (numberFieldEncoding field.planarHomBasis)
      (amplitudeProfileScalar h D.positive D.profile base) :=
  (SymPlGH.GHStatement.residueProfileScalar_polytime
    field.planarHomBasis h D.positive base D.profile).congr (fun _ => rfl)

theorem liftScalar_localFP :
    FP BitEncoding.unaryNat (numberFieldEncoding field.planarHomBasis)
      (multiplicityProfileScalar h D.positive D.profile ν) := by
  apply (SymPlGH.GHStatement.residueProfileScalar_polytime
    field.planarHomBasis h D.positive (fun _ => 1)
    (fun residue a => (ν a : field.K) * D.profile residue a)).congr
  intro degree
  simp [SymPlGH.GHStatement.residueProfileScalar, multiplicityProfileScalar,
    PlanarHom.RankOneEvaluationMachine.factor]

set_option backward.isDefEq.respectTransparency false in
/-- The exact output of the original block follows from one typed
query of the admissible lift. The original amplitude profile may
have additional zeros. -/
def amplitudeToLiftFiniteQuery (base : Fin n → field.K)
    (admissible : AdmissibleProfileMultiplicity D.profile ν) :
    PublicFiniteQuery (D.amplitudePresentation rightClass rightWeight core base).symmetricBlockPresentation
      (D.liftPresentation rightClass rightWeight core ν numbering).symmetricBlockPresentation := by
  let P := D.amplitudePresentation rightClass rightWeight core base
  let Q := D.liftPresentation rightClass rightWeight core ν numbering
  let s := amplitudeProfileScalar h D.positive D.profile base
  let t := multiplicityProfileScalar h D.positive D.profile ν
  have compare := leftDegreeFactor_recovery (bareValue P) (bareValue Q)
    (leftDegreeQuotientValue rightClass rightWeight core (fun degree i => D.gauge i degree))
    s t (D.amplitudeValue_eq_degreeFactor rightClass rightWeight core base)
    (D.liftValue_eq_degreeFactor rightClass rightWeight core ν numbering)
    (fun degree zero => SymPlGH.GHStatement.amplitudeProfileScalar_zero_of_multiplicity_zero
      h D.positive D.profile ν admissible base degree zero)
  let query := leftDegreeFactorFiniteQuery field s t
    (D.amplitudeScalar_localFP base)
    (D.liftScalar_localFP ν)
    (bareValue P) (bareValue Q) compare
  exact ((publicBlockForwardFiniteQuery Q).comp
      (query.comp (SymPlGH.GHStatement.publicBlockReverseFiniteQuery P))).recodeValues
    (SymPlGH.GHStatement.ghPublicAnswerReader field) (SymPlGH.GHStatement.ghFieldAnswerToPublic field)
    (SymPlGH.GHStatement.ghPublicAnswerReader_run field) (SymPlGH.GHStatement.ghFieldAnswerToPublic_run field)

set_option backward.isDefEq.respectTransparency false in
/-- The lift reduces back to a regularized amplitude presentation by
one typed query and exact recovery at the original left degrees. -/
def liftToRegularFiniteQuery (base : Fin n → field.K) (regular : D.RegularBase base) :
    PublicFiniteQuery (D.liftPresentation rightClass rightWeight core ν numbering).symmetricBlockPresentation
      (D.amplitudePresentation rightClass rightWeight core base).symmetricBlockPresentation := by
  let P := D.amplitudePresentation rightClass rightWeight core base
  let Q := D.liftPresentation rightClass rightWeight core ν numbering
  let s := multiplicityProfileScalar h D.positive D.profile ν
  let t := amplitudeProfileScalar h D.positive D.profile base
  have compare := leftDegreeFactor_recovery (bareValue Q) (bareValue P)
    (leftDegreeQuotientValue rightClass rightWeight core (fun degree i => D.gauge i degree))
    s t (D.liftValue_eq_degreeFactor rightClass rightWeight core ν numbering)
    (D.amplitudeValue_eq_degreeFactor rightClass rightWeight core base)
    (D.multiplicityScalar_zero_of_regular_zero ν base regular)
  let query := leftDegreeFactorFiniteQuery field s t
    (D.liftScalar_localFP ν)
    (D.amplitudeScalar_localFP base)
    (bareValue Q) (bareValue P) compare
  exact ((publicBlockForwardFiniteQuery P).comp
      (query.comp (SymPlGH.GHStatement.publicBlockReverseFiniteQuery Q))).recodeValues
    (SymPlGH.GHStatement.ghPublicAnswerReader field) (SymPlGH.GHStatement.ghFieldAnswerToPublic field)
    (SymPlGH.GHStatement.ghPublicAnswerReader_run field) (SymPlGH.GHStatement.ghFieldAnswerToPublic_run field)

end SymPlGH.TwoSorted.LeftAmplitudeChart
