module

public import SymPlGH.Problem.TruthTableAdaptiveEmbedding
public import SymPlGH.Problem.Public.PublicFiniteQueryAlgorithmTransfer
public import SymPlGH.Reduction.StructuredAdaptiveCappedReplay
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Reduction.AdaptiveEvaluator

/-!
# Hardness and polynomial time meet only at a collapse

`CountingCollapse` says that every counting problem of the public model is
computable in polynomial time. A hard planar GH problem with a polynomial
time algorithm forces it, and under it every planar GH problem is hard by
a reduction with no oracle round. See the proof of Theorem A.
-/

@[expose] public section

namespace SymPlGH.GHStatement
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact PlanarHom.Complexity PlanarCounting.Statement

/-- The collapse: every counting problem has a polynomial-time algorithm. -/
def CountingCollapse : Prop :=
  ∀ p : CountingProblem, PlanarCounting.Statement.HasPolynomialTimeAlgorithm
    encodeBits encodeNat p.count

/-- A Turing-hard presentation with a polynomial-time algorithm yields the counting collapse. -/
theorem collapse_of_hard_fp {q : ℕ} (P : Presentation q)
    (hard : IsTuringHard P) (fast : HasPolynomialTimeAlgorithm P) : CountingCollapse := by
  intro p
  obtain ⟨R⟩ := (isTuringHard_iff_structuredGHAdaptive P).mp hard p
  let F := numberFieldEncoding P.field.planarHomBasis
  let g := (fp_publicValue_of_algorithm P fast).toLocalProgram F.toFinEncoding (by intro _; rfl)
  obtain ⟨out, h⟩ := program_of_evaluator R g (fun _ => rfl) []
  have step := TM2OutputSize.comp_polytime_witnesses ⟨decodeBitsPolytimeWitness⟩ out.polytime
  have done := TM2OutputSize.comp_polytime_witnesses step ⟨naturalToStatementPolytimeWitness⟩
  rw [show out.run = p.count from funext h] at done
  exact done

/-- Under the counting collapse every presentation is Turing hard. -/
theorem hard_of_collapse {q : ℕ} (P : Presentation q)
    (h : CountingCollapse) : IsTuringHard P := by
  apply (isTuringHard_iff_structuredGHAdaptive P).mpr
  intro p
  have start : Nonempty (Turing.TM2ComputableInPolyTime
      bitstringEncoding.encode encodeBits (id : List Bool → List Bool)) := by
    let w := encodeBitsPolytimeWitness
    refine ⟨{w with outputsFun := ?_}⟩
    intro x
    simpa [bitstringEncoding_encode, SymPlGH.Statement.encodeBits, PlanarCounting.Statement.encodeBits] using w.outputsFun x
  have step := TM2OutputSize.comp_polytime_witnesses start (h p)
  have done := TM2OutputSize.comp_polytime_witnesses step ⟨statementToNaturalPolytimeWitness⟩
  let c := Program.ofPolytime bitstringEncoding natBitEncoding p.count (by exact done)
  let H := listBitEncoding (listBitEncoding (numberFieldEncoding P.field.planarHomBasis).toFinEncoding)
  exact ⟨{
    next := fun _ => none
    recover := fun pair => p.count pair.1
    rounds := fun _ => 0
    correct := fun _ => rfl
    roundPolynomial := 0
    rounds_eq := by simp
    nextProgram := constant _ _ none
    nextProgram_run := fun _ => rfl
    recoveryProgram := c.comp (projectFirst bitstringEncoding H)
    recoveryProgram_run := fun _ => rfl
    queryBitBound := ⟨0, by simp⟩
    responseBitBound := by
      refine ⟨Polynomial.C (H.size []), ?_⟩
      intro x n hn
      have he : n = 0 := by simpa using hn
      subst n
      rw [Polynomial.eval_C]
      exact le_rfl
  }⟩

end SymPlGH.GHStatement
