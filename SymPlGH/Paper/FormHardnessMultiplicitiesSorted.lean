module

public import SymPlGH.Structure.Lift.SortedReduction
public import SymPlGH.Paper.FormHardnessMultiplicities

@[expose] public section

attribute [local simp] Function.swap

/-!
# The block without magnitudes on two sides, for any admissible multiplicities

Section 20 in sorted mode. The library's sorted lift
(`SortedLift.Input.lift`) takes the multiplicities `(D L_a)^k` on both
sides. Here the two sides take any multiplicities admissible for their
residue profiles.

On one side, the lifts with two multiplicities have values related by a
product over the vertices of that side of the ratio of the two multiplicity
scalars at the degree (`LeftAmplitudeChart.swapQuery`). Changing first the
right and then the left multiplicities connects the lift with any
admissible multiplicities to the declared lift in both directions, so
polynomial time descends from it and hardness ascends from it.
-/

noncomputable section

namespace SymPlGH.TwoSorted.LeftAmplitudeChart

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement (PublicFiniteQuery MultiplicityFibre AdmissibleProfileMultiplicity
  multiplicityProfileScalar)
open PlanarHom.Complexity
open SymPlGH.Reduction.Exact
open scoped Classical

variable {field : ExactFieldPresentation} {l n h c : ℕ}
    {Fibre : Fin c → Type} [∀ i, Fintype (Fibre i)] (D : LeftAmplitudeChart field l n h Fibre)
variable {r d : ℕ} (rightClass : Fin r → Fin d) (rightWeight : Fin r → field.K)
    (core : Fin c → Fin d → field.K)

theorem multiplicityScalar_localFP (ν : Fin n → ℕ) :
    FP BitEncoding.unaryNat (numberFieldEncoding field.planarHomBasis)
      (multiplicityProfileScalar h D.positive D.profile ν) := by
  apply (SymPlGH.GHStatement.residueProfileScalar_polytime
    field.planarHomBasis h D.positive (fun _ => 1)
    (fun residue a => (ν a : field.K) * D.profile residue a)).congr
  intro degree
  simp [SymPlGH.GHStatement.residueProfileScalar, multiplicityProfileScalar,
    PlanarHom.RankOneEvaluationMachine.factor]

/-- **Changing the multiplicities on one side.** One query of the lift with
admissible multiplicities `ν'` computes the lift with multiplicities `ν`:
the two values differ by the product over left vertices of the ratio of the
multiplicity scalars at the degree, and the first is zero where the scalar
of `ν'` vanishes. -/
def swapQuery {m m' : ℕ} (ν ν' : Fin n → ℕ)
    (numbering : Fin m ≃ (Σ i, MultiplicityFibre D.level ν i))
    (numbering' : Fin m' ≃ (Σ i, MultiplicityFibre D.level ν' i))
    (admissible : AdmissibleProfileMultiplicity D.profile ν') :
    PublicFiniteQuery
      (D.liftPresentation rightClass rightWeight core ν numbering).symmetricBlockPresentation
      (D.liftPresentation rightClass rightWeight core ν'
        numbering').symmetricBlockPresentation := by
  let P := D.liftPresentation rightClass rightWeight core ν numbering
  let Q := D.liftPresentation rightClass rightWeight core ν' numbering'
  let s := multiplicityProfileScalar h D.positive D.profile ν
  let t := multiplicityProfileScalar h D.positive D.profile ν'
  have compare := leftDegreeFactor_recovery (bareValue P) (bareValue Q)
    (leftDegreeQuotientValue rightClass rightWeight core (fun degree i => D.gauge i degree))
    s t (D.liftValue_eq_degreeFactor rightClass rightWeight core ν numbering)
    (D.liftValue_eq_degreeFactor rightClass rightWeight core ν' numbering')
    (fun degree zero => SymPlGH.Paper.FormHardness.multiplicityProfileScalar_zero_of_admissible
      D.positive D.profile ν ν' admissible degree zero)
  let query := leftDegreeFactorFiniteQuery field s t
    (D.multiplicityScalar_localFP ν) (D.multiplicityScalar_localFP ν')
    (bareValue P) (bareValue Q) compare
  exact ((publicBlockForwardFiniteQuery Q).comp
      (query.comp (SymPlGH.GHStatement.publicBlockReverseFiniteQuery P))).recodeValues
    (SymPlGH.GHStatement.ghPublicAnswerReader field) (SymPlGH.GHStatement.ghFieldAnswerToPublic field)
    (SymPlGH.GHStatement.ghPublicAnswerReader_run field)
      (SymPlGH.GHStatement.ghFieldAnswerToPublic_run field)

end SymPlGH.TwoSorted.LeftAmplitudeChart

namespace SymPlGH.Structure.SortedLift

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.Assembly
open scoped BigOperators Classical

namespace Shore

variable {l r : ℕ} (S : Shore l r)

/-- The copies of a shore for multiplicities `ν`: each row is taken `ν_a`
times, `a` its level. -/
abbrev CopiesWith (ν : Fin S.n → ℕ) : Type :=
  Σ i, MultiplicityFibre (Fibre := S.Fibre) (fun _ x => S.levIdx x.val) ν i

end Shore

namespace Input

variable {l r : ℕ} (I : Input l r)

/-- The row copies for multiplicities `ν`. -/
def copiesLWith (ν : Fin I.rows.n → ℕ) :
    Fin (Fintype.card (I.rows.CopiesWith ν)) ≃ I.rows.CopiesWith ν :=
  (Fintype.equivFin _).symm

/-- The column copies for multiplicities `ν`. -/
def copiesRWith (ν : Fin I.cols.n → ℕ) :
    Fin (Fintype.card (I.cols.CopiesWith ν)) ≃ I.cols.CopiesWith ν :=
  (Fintype.equivFin _).symm

/-- The paired lift with multiplicities `νL` on the rows and `νR` on the
columns. -/
abbrev liftPresWith (νL : Fin I.rows.n → ℕ) (νR : Fin I.cols.n → ℕ) :=
  pairedLiftPresentation (I.L (0 + 1)) (I.R (0 + 1)) (I.core 0) νL νR
    (I.copiesLWith νL) (I.copiesRWith νR)

/-- **The block without magnitudes on two sides, with multiplicities `νL`
and `νR`**: every row is taken `νL_a` times and every column `νR_b` times,
`a`, `b` their levels, and the entries are divided by the bases of both
sides. -/
def liftWith (νL : Fin I.rows.n → ℕ) (νR : Fin I.cols.n → ℕ) : EdgeProblem :=
  .sorted I.F (I.liftPresWith νL νR).block

/-- The declared lift at power `k` is the lift with the multiplicities
`(D L_a)^k` on both sides. -/
theorem lift_eq_liftWith (k : ℕ) : I.lift k = I.liftWith (I.rows.νAt k) (I.cols.νAt k) := rfl

/-- Changing the column multiplicities, by one query. -/
def swapRightQuery (νL : Fin I.rows.n → ℕ) (νR νR' : Fin I.cols.n → ℕ)
    (admissible : AdmissibleProfileMultiplicity (I.cols.p I.H) νR') :
    PublicFiniteQuery (I.liftPresWith νL νR).symmetricBlockPresentation
      (I.liftPresWith νL νR').symmetricBlockPresentation := by
  let Lc := I.L (0 + 1)
  let Rc := I.R (0 + 1)
  let colorL (x : Fin (Fintype.card (I.rows.CopiesWith νL))) := ((I.copiesLWith νL) x).1
  let weightL (x : Fin (Fintype.card (I.rows.CopiesWith νL))) :=
    multiplicityAmplitude Lc.level νL Lc.torsion ((I.copiesLWith νL) x).1 ((I.copiesLWith νL) x).2
  let kernel (i : Fin I.cols.c) (j : Fin I.rows.c) := I.core 0 j i
  let Q := I.liftPresWith νL νR
  let Q' := I.liftPresWith νL νR'
  have e : Q.transpose = Rc.liftPresentation colorL weightL kernel νR (I.copiesRWith νR) :=
    phasedPresentation_transpose I.F _ _ _ _ _
  have e' : Q'.transpose = Rc.liftPresentation colorL weightL kernel νR' (I.copiesRWith νR') :=
    phasedPresentation_transpose I.F _ _ _ _ _
  have swapT : PublicFiniteQuery Q.transpose.symmetricBlockPresentation
      Q'.transpose.symmetricBlockPresentation := by
    rw [e, e']
    exact Rc.swapQuery colorL weightL kernel νR νR' (I.copiesRWith νR) (I.copiesRWith νR')
      admissible
  exact publicFiniteQueryOfTranspose Q Q' swapT

/-- Changing the row multiplicities, by one query. -/
def swapLeftQuery (νL νL' : Fin I.rows.n → ℕ) (νR : Fin I.cols.n → ℕ)
    (admissible : AdmissibleProfileMultiplicity (I.rows.p I.H) νL') :
    PublicFiniteQuery (I.liftPresWith νL νR).symmetricBlockPresentation
      (I.liftPresWith νL' νR).symmetricBlockPresentation :=
  (I.L (0 + 1)).swapQuery (fun y => ((I.copiesRWith νR) y).1)
    (fun y => multiplicityAmplitude (I.R (0 + 1)).level νR (I.R (0 + 1)).torsion
      ((I.copiesRWith νR) y).1 ((I.copiesRWith νR) y).2)
    (I.core 0) νL νL' (I.copiesLWith νL) (I.copiesLWith νL') admissible

/-- One lift with multiplicities computes another whose multiplicities are
admissible on both sides. -/
def swapQuery (νL νL' : Fin I.rows.n → ℕ) (νR νR' : Fin I.cols.n → ℕ)
    (admissibleL : AdmissibleProfileMultiplicity (I.rows.p I.H) νL')
    (admissibleR : AdmissibleProfileMultiplicity (I.cols.p I.H) νR') :
    PublicFiniteQuery (I.liftWith νL νR).member.2 (I.liftWith νL' νR').member.2 :=
  (I.swapLeftQuery νL νL' νR' admissibleL).comp (I.swapRightQuery νL νR νR' admissibleR)

variable (νL : Fin I.rows.n → ℕ) (νR : Fin I.cols.n → ℕ)
  (admissibleL : AdmissibleProfileMultiplicity (I.rows.p I.H) νL)
  (admissibleR : AdmissibleProfileMultiplicity (I.cols.p I.H) νR)

include admissibleL admissibleR in
/-- **Polynomial time descends from the lift with any admissible
multiplicities** (Section 20, sorted mode). -/
theorem fp_of_liftWith (fp : HasPolynomialTimeAlgorithm (I.liftWith νL νR).member.2) :
    HasPolynomialTimeAlgorithm (EdgeProblem.sorted I.F I.B).member.2 := by
  obtain ⟨k, _, hk⟩ := I.exists_powerOK
  refine I.fp_of_lift k hk ?_
  rw [I.lift_eq_liftWith k]
  exact hasPolynomialTimeAlgorithm_of_publicFiniteQuery _ _
    (I.swapQuery _ νL _ νR admissibleL admissibleR) fp

/-- **Hardness ascends from the lift with any multiplicities** (Lemmas 20.4 and 20.5,
sorted mode); admissibility is not needed in this direction. -/
theorem hard_of_liftWith (hard : IsTuringHard (I.liftWith νL νR).member.2) :
    IsTuringHard (EdgeProblem.sorted I.F I.B).member.2 := by
  obtain ⟨k, _, hk⟩ := I.exists_powerOK
  refine I.hard_of_lift k ?_
  rw [I.lift_eq_liftWith k]
  exact isTuringHard_of_publicFiniteQuery _ _
    (I.swapQuery νL _ νR _ (I.rows.admissible_at I.H k hk.1) (I.cols.admissible_at I.H k hk.2)) hard

include admissibleL admissibleR in
/-- Both transfers between the edge and its lift with admissible
multiplicities on both sides. -/
theorem transfers_liftWith : Transfers (.sorted I.F I.B) (I.liftWith νL νR) :=
  ⟨I.fp_of_liftWith νL νR admissibleL admissibleR, I.hard_of_liftWith νL νR⟩

end Input

end SymPlGH.Structure.SortedLift

end
