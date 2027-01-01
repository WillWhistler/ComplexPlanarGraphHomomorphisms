module

public import SymPlGH.Paper.Classification.ReductionsPrintedQueries
public import SymPlGH.Paper.Classification.B3ForwardPart
public import SymPlGH.Paper.Classification.B3LiftOrdinary
public import SymPlGH.Paper.FiniteQueryReductions
public import SymPlGH.Paper.FormHardnessMultiplicitiesSorted
public import SymPlGH.Paper.NormalForm.TypesForm
public import SymPlGH.Problem.TwoSorted.TwoSortedOneShoreDegreeProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicSwapWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedSwap
public import SymPlGH.Problem.OneShoreAmplitudeLiftValue
public import SymPlGH.Problem.AmplitudeMultiplicityMoment
public import SymPlGH.Structure.Lift.SortedLift

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 20.4 and Corollary 4.6 as reductions

* **Lemma 20.4**, last sentence: the problem of `B` reduces to that of the
  block without magnitudes, with one question to the oracle, on the same
  graph; in particular it is in FP if that of the block without magnitudes
  is. For a nonbipartite block (`withoutMagnitudes_reduces`) the reduction asks
  the value of the input graph itself. For a bipartite block
  (`withoutMagnitudes_reduces_bipartite`) the bipartite problem of `B` reduces
  to that of the block without magnitudes by one question on the same graph
  with its sides named, by the value formula `bareValue_eq_withoutMagnitudes`
  with the degree factors of the rows at the left vertices and of the columns
  at the right vertices; the problem of `B`, that of its bipartite double,
  reduces to that of the block without magnitudes.
* **Corollary 4.6**: let `A` be a block in normal form, nonbipartite or
  bipartite, `D` a Hadamard part of it and `μ` a nonzero algebraic number;
  then the problem of `A` reduces to that of `μ D`; in particular, if the
  problem of `μ D` is in FP, then so is the problem of `A`
  (`partTransfer_reduces`). The problem of a bipartite block is that of its
  bipartite double, for `A` and for `μ D` alike; `μ D` is presented over some
  exact field, its colours numbered by an equivalence with those of `D`.
-/

noncomputable section

namespace SymPlGH.Structure.OrdinaryLift.Input

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Classification

variable {q : ℕ} (I : Input q)

/-- **Lemma 20.4, last sentence, nonbipartite blocks.** For admissible
multiplicities `ν`, the problem of the block `B` reduces to that of the block
without magnitudes, with one question to the oracle, on the same graph; in
particular it is in FP if that of the block without magnitudes is. -/
theorem withoutMagnitudes_reduces (ν : Fin I.n → ℕ) (hν : AdmissibleProfileMultiplicity I.p ν) :
    (∃ R : OracleReduction encodePlaneGraphInput (encodeValue I.P.field) encodePlaneGraphInput
        (encodeValue (I.liftWith ν hν).field) (SymPlGH.GHStatement.value (I.liftWith ν hν))
        (SymPlGH.GHStatement.value I.P),
      R.roundPolynomial = 1 ∧ ∀ input answers, R.next (input, answers) = some [input]) ∧
      Reduces I.P (I.liftWith ν hν) ∧
      (HasPolynomialTimeAlgorithm (I.liftWith ν hν) → HasPolynomialTimeAlgorithm I.P) :=
  ⟨⟨queryOracleReduction (I.blockQuery ν hν), rfl, fun _ _ => rfl⟩,
    reduces_of_publicFiniteQuery (I.blockQuery ν hν),
    hasPolynomialTimeAlgorithm_of_publicFiniteQuery _ _ (I.blockQuery ν hν)⟩

end SymPlGH.Structure.OrdinaryLift.Input

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Complexity
open SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact

/-- The value bits of the challenge's value word. -/
abbrev valueBits (F : ExactFieldPresentation) := valueBitEncoding F.toValueCodecPresentation

set_option backward.isDefEq.respectTransparency false in
/-- **One query on the same graph, by degree factors on both sides.** If the
value of `source` on a bipartite graph with named sides is the value of
`target` times the quotient of a product over the left vertices and the right
vertices of factors depending on their degrees, the problem of `source` is
computed by one question to that of `target` on the same graph. The right
vertices are the left vertices of the graph with its sides exchanged. -/
def twoShoreDegreeFactorFiniteQuery (F : ExactFieldPresentation) (sL tL sR tR : ℕ → F.K)
    (hsL : FP BitEncoding.unaryNat (numberFieldEncoding F.planarHomBasis) sL)
    (htL : FP BitEncoding.unaryNat (numberFieldEncoding F.planarHomBasis) tL)
    (hsR : FP BitEncoding.unaryNat (numberFieldEncoding F.planarHomBasis) sR)
    (htR : FP BitEncoding.unaryNat (numberFieldEncoding F.planarHomBasis) tR)
    (source target : PlaneInput → F.K)
    (hvalue : ∀ graph, source graph =
      leftDegreeProduct sL graph * leftDegreeProduct sR graph.swapShores /
        (leftDegreeProduct tL graph * leftDegreeProduct tR graph.swapShores) * target graph) :
    StructuredFiniteQuery publicInputBits publicInputBits (valueBits F) (valueBits F)
      source target := by
  let I := publicInputBits
  let V := valueBits F
  let mul := bitizedFieldMultiplicationProgram F.toValueCodecPresentation
  let S := mul.comp ((leftDegreeProductProgram F sL hsL).fanout
    ((leftDegreeProductProgram F sR hsR).comp PlaneInput.swapShoresProgram))
  let T := mul.comp ((leftDegreeProductProgram F tL htL).fanout
    ((leftDegreeProductProgram F tR htR).comp PlaneInput.swapShoresProgram))
  let ratio := (bitizedFieldDivisionProgram F.toValueCodecPresentation).comp
    ((S.fanout T).comp (projectFirst I V))
  let recover := mul.comp (ratio.fanout (projectSecond I V))
  let reduction : ProgramRecovery I I V V source target := {
    transformProgram := Program.identity I
    recoverProgram := recover
    correct := by
      intro graph
      have hS : S.run graph = leftDegreeProduct sL graph * leftDegreeProduct sR graph.swapShores := by
        simp only [S, mul, Program.comp_run, Program.fanout_run, leftDegreeProductProgram_run,
          PlaneInput.swapShoresProgram_run]
        rfl
      have hT : T.run graph = leftDegreeProduct tL graph * leftDegreeProduct tR graph.swapShores := by
        simp only [T, mul, Program.comp_run, Program.fanout_run, leftDegreeProductProgram_run,
          PlaneInput.swapShoresProgram_run]
        rfl
      change (show F.K from S.run graph) / (show F.K from T.run graph) * target graph =
        source graph
      rw [hS, hT]
      exact (hvalue graph).symm
  }
  exact reduction.toStructuredFiniteQuery 0

theorem twoShoreDegreeFactorFiniteQuery_queries (F : ExactFieldPresentation)
    (sL tL sR tR : ℕ → F.K)
    (hsL : FP BitEncoding.unaryNat (numberFieldEncoding F.planarHomBasis) sL)
    (htL : FP BitEncoding.unaryNat (numberFieldEncoding F.planarHomBasis) tL)
    (hsR : FP BitEncoding.unaryNat (numberFieldEncoding F.planarHomBasis) sR)
    (htR : FP BitEncoding.unaryNat (numberFieldEncoding F.planarHomBasis) tR)
    (source target : PlaneInput → F.K)
    (hvalue : ∀ graph, source graph =
      leftDegreeProduct sL graph * leftDegreeProduct sR graph.swapShores /
        (leftDegreeProduct tL graph * leftDegreeProduct tR graph.swapShores) * target graph)
    (graph : PlaneInput) :
    (twoShoreDegreeFactorFiniteQuery F sL tL sR tR hsL htL hsR htR source target
      hvalue).queries graph = [graph] := rfl

end SymPlGH.TwoSorted

namespace SymPlGH.Structure.SortedLift.Input

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Classification
open SymPlGH.TwoSorted (bareValue unmarkedPresentation leftDegreeProduct PlaneInput)
open PlanarHom.Complexity

variable {l r : ℕ} (I : Input l r)

theorem amplitudeScalar_fp {field : ExactFieldPresentation} {l' n h c : ℕ}
    {Fibre : Fin c → Type} [∀ i, Fintype (Fibre i)]
    (D : SymPlGH.TwoSorted.LeftAmplitudeChart field l' n h Fibre) (base : Fin n → field.K) :
    FP BitEncoding.unaryNat (numberFieldEncoding field.planarHomBasis)
      (amplitudeProfileScalar h D.positive D.profile base) :=
  (SymPlGH.GHStatement.residueProfileScalar_polytime
    field.planarHomBasis h D.positive base D.profile).congr (fun _ => rfl)

private theorem zero_of_mul_zero_or {K : Type} [Field K] {a b c d Q Q' X0 X2 : K}
    (h0 : X0 = a * Q) (h1 : b * Q = c * Q') (h2 : X2 = d * Q')
    (cb : b = 0 → a = 0) (cd : d = 0 → c = 0) :
    X0 = a * c / (b * d) * X2 := by
  by_cases hb : b = 0
  · rw [h0, cb hb, hb]
    simp
  by_cases hd : d = 0
  · have hQ : Q = 0 := by
      have := h1
      rw [cd hd, zero_mul] at this
      exact (mul_eq_zero.mp this).resolve_left hb
    rw [h0, hQ, hd]
    simp
  rw [h0, h2]
  have hQ : Q = c * Q' / b := by
    rw [← h1]
    field_simp
  rw [hQ]
  field_simp

set_option backward.isDefEq.respectTransparency false in
/-- **The bipartite value of a block without magnitudes.** For multiplicities
admissible on both sides, the bipartite value of `B` on a bipartite graph with
named sides is that of the block without magnitudes times the quotient of the
products of the degree factors over the left and the right vertices. -/
theorem bareValue_eq_withoutMagnitudes (νL : Fin I.rows.n → ℕ) (νR : Fin I.cols.n → ℕ)
    (admissibleL : AdmissibleProfileMultiplicity (I.rows.p I.H) νL)
    (admissibleR : AdmissibleProfileMultiplicity (I.cols.p I.H) νR) (graph : PlaneInput) :
    bareValue (unmarkedPresentation I.F I.B) graph =
      leftDegreeProduct (amplitudeProfileScalar _ (I.L (0 + 1)).positive (I.L (0 + 1)).profile
          (fun a => I.rows.alg (I.rows.b a ^ (0 + 1)))) graph *
        leftDegreeProduct (amplitudeProfileScalar _ (I.R (0 + 1)).positive (I.R (0 + 1)).profile
          (fun a => I.cols.alg (I.cols.b a ^ (0 + 1)))) graph.swapShores /
      (leftDegreeProduct (multiplicityProfileScalar _ (I.L (0 + 1)).positive
          (I.L (0 + 1)).profile νL) graph *
        leftDegreeProduct (multiplicityProfileScalar _ (I.R (0 + 1)).positive
          (I.R (0 + 1)).profile νR) graph.swapShores) *
      (show I.F.K from bareValue (I.liftPresWith νL νR) graph) := by
  let Lc := I.L (0 + 1)
  let Rc := I.R (0 + 1)
  let baseL := fun a => I.rows.alg (I.rows.b a ^ (0 + 1))
  let baseR := fun a => I.cols.alg (I.cols.b a ^ (0 + 1))
  let rc := fun y => (Rc.colours y).1
  let rw' := fun y => SymPlGH.GHStatement.amplitudeWithLevel Rc.level Rc.torsion baseR
    (Rc.colours y).1 (Rc.colours y).2
  let colorL (x : Fin (Fintype.card (I.rows.CopiesWith νL))) := ((I.copiesLWith νL) x).1
  let weightL (x : Fin (Fintype.card (I.rows.CopiesWith νL))) :=
    multiplicityAmplitude Lc.level νL Lc.torsion ((I.copiesLWith νL) x).1
      ((I.copiesLWith νL) x).2
  let kernel (i : Fin I.cols.c) (j : Fin I.rows.c) := I.core 0 j i
  let P1 := Lc.liftPresentation rc rw' (I.core 0) νL (I.copiesLWith νL)
  have e0 : SymPlGH.TwoSorted.pairedAmplitudePresentation Lc Rc (I.core 0) baseL baseR =
      unmarkedPresentation I.F I.B :=
    (I.paired_eq 0).trans (congrArg _ (funext fun x => funext fun y => I.raised_zero x y))
  have m : P1.transpose = Rc.amplitudePresentation colorL weightL kernel baseR :=
    phasedPresentation_transpose I.F _ _ _ _ _
  have f : (I.liftPresWith νL νR).transpose =
      Rc.liftPresentation colorL weightL kernel νR (I.copiesRWith νR) :=
    phasedPresentation_transpose I.F _ _ _ _ _
  have h0 := Lc.amplitudeValue_eq_degreeFactor rc rw' (I.core 0) baseL graph
  have h1 := Lc.liftValue_eq_degreeFactor rc rw' (I.core 0) νL (I.copiesLWith νL) graph
  have h1' := Rc.amplitudeValue_eq_degreeFactor colorL weightL kernel baseR graph.swapShores
  have h2 := Rc.liftValue_eq_degreeFactor colorL weightL kernel νR (I.copiesRWith νR)
    graph.swapShores
  have t1 : (bareValue P1 graph : I.F.K) =
      bareValue (Rc.amplitudePresentation colorL weightL kernel baseR) graph.swapShores :=
    (SymPlGH.TwoSorted.bareValue_transpose_swapShores P1 graph).symm.trans
      (eq_of_heq (congr_arg_heq (fun Q => bareValue Q graph.swapShores) m))
  have t2 : (bareValue (I.liftPresWith νL νR) graph : I.F.K) =
      bareValue (Rc.liftPresentation colorL weightL kernel νR (I.copiesRWith νR))
        graph.swapShores :=
    (SymPlGH.TwoSorted.bareValue_transpose_swapShores _ graph).symm.trans
      (eq_of_heq (congr_arg_heq (fun Q => bareValue Q graph.swapShores) f))
  have hb : (bareValue (unmarkedPresentation I.F I.B) graph : I.F.K) =
      bareValue (SymPlGH.TwoSorted.pairedAmplitudePresentation Lc Rc (I.core 0) baseL baseR) graph :=
    eq_of_heq (congr_arg_heq (fun Q => bareValue Q graph) e0.symm)
  rw [hb]
  refine zero_of_mul_zero_or h0 (h1.symm.trans (t1.trans h1')) (t2.trans h2) ?_ ?_
  · exact SymPlGH.TwoSorted.leftDegreeProduct_zero_of _ _ (fun d hd =>
      amplitudeProfileScalar_zero_of_multiplicity_zero _ Lc.positive Lc.profile νL admissibleL
        baseL d hd) graph
  · exact SymPlGH.TwoSorted.leftDegreeProduct_zero_of _ _ (fun d hd =>
      amplitudeProfileScalar_zero_of_multiplicity_zero _ Rc.positive Rc.profile νR admissibleR
        baseR d hd) graph.swapShores

/-- The bipartite problem of a block from that of its block without
magnitudes, by one query on the same graph. -/
noncomputable def withoutMagnitudesBipartiteQuery (νL : Fin I.rows.n → ℕ)
    (νR : Fin I.cols.n → ℕ)
    (admissibleL : AdmissibleProfileMultiplicity (I.rows.p I.H) νL)
    (admissibleR : AdmissibleProfileMultiplicity (I.cols.p I.H) νR) :
    SymPlGH.Reduction.Exact.StructuredFiniteQuery SymPlGH.TwoSorted.publicInputBits
      SymPlGH.TwoSorted.publicInputBits (fieldBits I.F) (fieldBits I.F)
      (bareValue (unmarkedPresentation I.F I.B)) (bareValue (I.liftPresWith νL νR)) :=
  (SymPlGH.TwoSorted.twoShoreDegreeFactorFiniteQuery I.F _ _ _ _
    (amplitudeScalar_fp (I.L (0 + 1)) (fun a => I.rows.alg (I.rows.b a ^ (0 + 1))))
    ((I.L (0 + 1)).multiplicityScalar_localFP νL)
    (amplitudeScalar_fp (I.R (0 + 1)) (fun a => I.cols.alg (I.cols.b a ^ (0 + 1))))
    ((I.R (0 + 1)).multiplicityScalar_localFP νR) _ _
    (I.bareValue_eq_withoutMagnitudes νL νR admissibleL admissibleR)).recodeValues
    (ghPublicAnswerReader I.F) (ghFieldAnswerToPublic I.F)
    (ghPublicAnswerReader_run I.F) (ghFieldAnswerToPublic_run I.F)

/-- The one-question reduction of the bipartite problem of a block to that of
its block without magnitudes. -/
noncomputable def withoutMagnitudesBipartiteReduction (νL : Fin I.rows.n → ℕ)
    (νR : Fin I.cols.n → ℕ)
    (admissibleL : AdmissibleProfileMultiplicity (I.rows.p I.H) νL)
    (admissibleR : AdmissibleProfileMultiplicity (I.cols.p I.H) νR) :
    OracleReduction SymPlGH.TwoSorted.encodePlaneInput (encodeValue I.F)
      SymPlGH.TwoSorted.encodePlaneInput (encodeValue I.F)
      (bareValue (I.liftPresWith νL νR)) (bareValue (unmarkedPresentation I.F I.B)) :=
  wordQueryOracleReduction SymPlGH.TwoSorted.encodePlaneInput
    SymPlGH.TwoSorted.encodePlaneInput_injective
    SymPlGH.TwoSorted.wrapped_encodeTwoSortedPlaneInput
    SymPlGH.TwoSorted.encodePlaneInput SymPlGH.TwoSorted.encodePlaneInput_injective
    (I.withoutMagnitudesBipartiteQuery νL νR admissibleL admissibleR)
    (SymPlGH.TwoSorted.bareValue_polynomialOutputSize (I.liftPresWith νL νR))

theorem withoutMagnitudesBipartiteReduction_next (νL : Fin I.rows.n → ℕ)
    (νR : Fin I.cols.n → ℕ)
    (admissibleL : AdmissibleProfileMultiplicity (I.rows.p I.H) νL)
    (admissibleR : AdmissibleProfileMultiplicity (I.cols.p I.H) νR) (input : PlaneInput)
    (answers : List (List I.F.K)) :
    (I.withoutMagnitudesBipartiteReduction νL νR admissibleL admissibleR).next (input, answers) =
      some [input] := rfl

/-- **Lemma 20.4, last sentence, bipartite blocks.** For multiplicities `νL`
on the rows and `νR` on the columns, admissible on both sides, the bipartite
problem of the block `B` reduces to that of the block without magnitudes, with
one question to the oracle, on the same graph; the problem of `B` (that of its
bipartite double) reduces to that of the block without magnitudes; in
particular it is in FP if that of the block without magnitudes is. -/
theorem withoutMagnitudes_reduces_bipartite (νL : Fin I.rows.n → ℕ) (νR : Fin I.cols.n → ℕ)
    (admissibleL : AdmissibleProfileMultiplicity (I.rows.p I.H) νL)
    (admissibleR : AdmissibleProfileMultiplicity (I.cols.p I.H) νR) :
    (∃ R : OracleReduction SymPlGH.TwoSorted.encodePlaneInput (encodeValue I.F)
        SymPlGH.TwoSorted.encodePlaneInput (encodeValue I.F)
        (bareValue (I.liftPresWith νL νR)) (bareValue (unmarkedPresentation I.F I.B)),
      R.roundPolynomial = 1 ∧ ∀ input answers, R.next (input, answers) = some [input]) ∧
    Reduces (SymPlGH.Assembly.EdgeProblem.sorted I.F I.B).member.2 (I.liftWith νL νR).member.2 ∧
      (HasPolynomialTimeAlgorithm (I.liftWith νL νR).member.2 →
        HasPolynomialTimeAlgorithm (SymPlGH.Assembly.EdgeProblem.sorted I.F I.B).member.2) :=
  ⟨⟨I.withoutMagnitudesBipartiteReduction νL νR admissibleL admissibleR, rfl,
      I.withoutMagnitudesBipartiteReduction_next νL νR admissibleL admissibleR⟩,
    reduces_of_nonempty (I.blockQuery νL νR admissibleL admissibleR),
    I.fp_of_liftWith νL νR admissibleL admissibleR⟩

end SymPlGH.Structure.SortedLift.Input

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Classification
open scoped BigOperators

private theorem indexPowerSum_comp_equiv {Y C I : Type} [Fintype Y] [Fintype C] [DecidableEq I]
    (e : Y ≃ C) (index : C → I) (ψ : C → Qbar) (a : I) (d : ℕ) :
    indexPowerSum (index ∘ e) (ψ ∘ e) a d =
      ∑ x ∈ Finset.univ.filter (index · = a), ψ x ^ d :=
  Finset.sum_equiv e (by simp) (by simp)

/-- **Corollary 4.6, nonbipartite blocks.** Let `F` be a normal form of the
matrix of `P`, let `D` be a Hadamard part of it and `μ ≠ 0` an algebraic
number, and let `Q` present the matrix `μ D`. Then the problem of `P` reduces
to that of `Q`, by one query on the same graph. -/
theorem nonempty_query_of_isHadamardPartOf {q m : ℕ} (P : Presentation q)
    (F : NormalForm P.denotation.table) {C : Type} [Fintype C] {D : Matrix C C Qbar}
    (hD : F.IsHadamardPartOf D) {μ : Qbar} (hμ : μ ≠ 0) (Q : Presentation m) (e : Fin m ≃ C)
    (hQ : ∀ y y', Q.denotation.table y y' = μ * D (e y) (e y')) :
    Nonempty (PublicFiniteQuery P Q) := by
  obtain ⟨T, c, hc, -, hpow⟩ := hD
  refine (nonempty_partQuery P Q F (index := T.index ∘ e)
    (ψ := T.phase ∘ e) (μ := μ * T.scale) (mul_ne_zero hμ T.scale_ne_zero)
    (fun y => T.phase_finOrder _)
    (fun y y' => by rw [hQ, T.entry]; simp only [Function.comp_apply]; ring)
    (ε := F.profileLaw.multiplier) (π := F.profileLaw.vector) (c := c)
    (Z := vanishingDegrees F.phase F.magnitude) (fun a d => F.profileLaw.profile_eq a d)
    (fun d hd a => hd a) hc (fun a d => ?_))
  rw [indexPowerSum_comp_equiv, ← hpow a d]
  rfl

/-- **Corollary 4.6, bipartite blocks.** Let `Fb` be a bipartite normal form of
the block `B`, let `D'` be a Hadamard part of it and `μ ≠ 0` an algebraic
number, and let `D` present the block `μ D'`. Then the problem of the
bipartite double of `B` reduces to that of the bipartite double of `D`. -/
theorem nonempty_query_of_isHadamardPartOf_bipartite {l r l₀ r₀ : ℕ} (F F₀ : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (Fb : BipartiteNormalForm fun x y => F.intoQbar (B x y))
    {L' R' : Type} [Fintype L'] [Fintype R'] {D' : Matrix L' R' Qbar} (hD : Fb.IsHadamardPartOf D')
    {μ : Qbar} (hμ : μ ≠ 0) (D : Fin l₀ → Fin r₀ → F₀.K) (e : Fin l₀ ≃ L') (e' : Fin r₀ ≃ R')
    (hDD : ∀ y y', F₀.intoQbar (D y y') = μ * D' (e y) (e' y')) :
    Nonempty (PublicFiniteQuery (SymPlGH.Paper.bipartiteDouble F B)
      (SymPlGH.Paper.bipartiteDouble F₀ D)) := by
  obtain ⟨T, c, c', ⟨hc, -, hpow⟩, ⟨hc', -, hpow'⟩⟩ := hD
  refine (nonempty_partQuery_bipartite F F₀ B D Fb
    (index := T.rowIndex ∘ e) (index' := T.colIndex ∘ e') (ψ := T.rowPhase ∘ e)
    (ψ' := T.colPhase ∘ e') (μ := μ * T.scale) (mul_ne_zero hμ T.scale_ne_zero)
    (fun y => T.rowPhase_finOrder _) (fun y => T.colPhase_finOrder _)
    (fun y y' => by rw [hDD, T.entry]; simp only [Function.comp_apply]; ring)
    (ε := Fb.rowProfileLaw.multiplier) (π := Fb.rowProfileLaw.vector) (c := c)
    (Z := vanishingDegrees Fb.rowPhase Fb.rowMagnitude)
    (fun a d => Fb.rowProfileLaw.profile_eq a d) (fun d hd a => hd a) hc (fun a d => ?_)
    (ε' := Fb.colProfileLaw.multiplier) (π' := Fb.colProfileLaw.vector) (c' := c')
    (Z' := vanishingDegrees Fb.colPhase Fb.colMagnitude)
    (fun a d => Fb.colProfileLaw.profile_eq a d) (fun d hd a => hd a) hc' (fun a d => ?_))
  · rw [indexPowerSum_comp_equiv, ← hpow a d]
    rfl
  · rw [indexPowerSum_comp_equiv, ← hpow' a d]
    rfl

/-- **Corollary 4.6 (membership in FP passes from a Hadamard part).** Let `A`
be a block in normal form, nonbipartite or bipartite, let `D` be a Hadamard
part of it, and let `μ` be a nonzero algebraic number. Then the problem of `A`
reduces to that of `μ D`; in particular, if the problem of `μ D` is in FP, then
so is the problem of `A`. For a bipartite block both problems are those of the
bipartite doubles. -/
theorem partTransfer_reduces :
    (∀ (q m : ℕ) (P : Presentation q) (F : NormalForm P.denotation.table) (C : Type)
      [Fintype C] (D : Matrix C C Qbar), F.IsHadamardPartOf D → ∀ μ : Qbar, μ ≠ 0 →
      ∀ (Q : Presentation m) (e : Fin m ≃ C),
        (∀ y y', Q.denotation.table y y' = μ * D (e y) (e y')) →
        Reduces P Q ∧ (HasPolynomialTimeAlgorithm Q → HasPolynomialTimeAlgorithm P)) ∧
    ∀ (l r l₀ r₀ : ℕ) (F F₀ : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
      (Fb : BipartiteNormalForm fun x y => F.intoQbar (B x y)) (L' R' : Type) [Fintype L']
      [Fintype R'] (D' : Matrix L' R' Qbar), Fb.IsHadamardPartOf D' → ∀ μ : Qbar, μ ≠ 0 →
      ∀ (D : Fin l₀ → Fin r₀ → F₀.K) (e : Fin l₀ ≃ L') (e' : Fin r₀ ≃ R'),
        (∀ y y', F₀.intoQbar (D y y') = μ * D' (e y) (e' y')) →
        Reduces (SymPlGH.Paper.bipartiteDouble F B) (SymPlGH.Paper.bipartiteDouble F₀ D) ∧
          (HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F₀ D) →
            HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F B)) := by
  refine ⟨fun _ _ P F _ _ _ hD _ hμ Q e hQ => ?_,
    fun _ _ _ _ F F₀ B Fb _ _ _ _ _ hD _ hμ D e e' hDD => ?_⟩
  · obtain ⟨R⟩ := nonempty_query_of_isHadamardPartOf P F hD hμ Q e hQ
    exact ⟨reduces_of_publicFiniteQuery R, hasPolynomialTimeAlgorithm_of_publicFiniteQuery P Q R⟩
  · obtain ⟨R⟩ := nonempty_query_of_isHadamardPartOf_bipartite F F₀ B Fb hD hμ D e e' hDD
    exact ⟨reduces_of_publicFiniteQuery R, hasPolynomialTimeAlgorithm_of_publicFiniteQuery _ _ R⟩

end SymPlGH.Paper
