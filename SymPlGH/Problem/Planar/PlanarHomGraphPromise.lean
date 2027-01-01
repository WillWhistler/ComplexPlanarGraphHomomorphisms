module

public import SymPlGH.Problem.Planar.PlanarHomUnderlyingMachine
public import SymPlGH.Problem.Planar.PlanarHomMixedEncodingSize
public import PlanarHom.GraphNonadaptiveReduction
public import PlanarHom.FisherExpansionMachines
public import PlanarHom.ListDecompositionMachines
public import PlanarHom.RawPartitionOutputBounds

/-!
# Binary planar graph oracle for public GH

The copied planar-graph codec supplies a raw binary promise with the same
fixed-field value as the public GH input. This problem is an intermediate
oracle for transporting PlanarHom's promised hardness theorem.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open Classical

/-- The answer of the graph oracle on a word: the encoded value of the decoded plane graph, and
    empty when the word is not a planar valid graph code. -/
def graphOracleValue {q : ℕ} (P : Presentation q) (bits : Bits) : Bits :=
  match GraphCode.encoding.decode bits with
  | none => []
  | some g =>
      if h : g.PlanarValid then
        (numberFieldEncoding P.field.planarHomBasis).encode
          (value P (PlaneGraphInput.ofPlanarHomPlanarValid g h))
      else []

/-- The planar graph promise problem with the graph oracle values. -/
def graphOracleProblem {q : ℕ} (P : Presentation q) : PromiseProblem :=
  GraphCode.planarPromise (graphOracleValue P)

/-- The graph oracle on an encoded planar valid code returns the encoded value of the corresponding
    plane graph input. -/
@[simp] theorem graphOracleValue_encode {q : ℕ} (P : Presentation q)
    (g : PlanarHom.Complexity.GraphCode) (h : g.PlanarValid) :
    graphOracleValue P (GraphCode.encoding.encode g) =
      (numberFieldEncoding P.field.planarHomBasis).encode
        (value P (PlaneGraphInput.ofPlanarHomPlanarValid g h)) := by
  simp [graphOracleValue, GraphCode.encoding.decode_encode, h]

/-- Answers on every raw successfully decoded planar graph word have
polynomial binary length. The bound includes noncanonical source codes. -/
theorem graphOracleProblem_answer_bound {q : ℕ} (P : Presentation q) :
    ∃ p : Polynomial ℕ, ∀ bits : Bits,
      (graphOracleProblem P).valid bits →
      ((graphOracleProblem P).value bits).length ≤ p.eval bits.length := by
  obtain ⟨p, hp⟩ :=
    PlanarHom.PartitionOutputBounds.exists_polynomial_mixed_evaluation_length_bound
      P.field.planarHomBasis
      (fun _ : Fin 1 => P.interaction.table)
      (fun u : Fin 0 => Fin.elim0 u)
      (fun _ => 1)
  refine ⟨p.comp (Polynomial.C 224 * (Polynomial.X + 1)), ?_⟩
  intro bits hbits
  obtain ⟨g, hd, hg⟩ := hbits
  let pubInput := PlaneGraphInput.ofPlanarHomPlanarValid g hg
  have hfield :
      ((numberFieldEncoding P.field.planarHomBasis).encode
        (value P pubInput)).length ≤
        p.eval (MixedCode.encoding.encode
          pubInput.val.toPlanarHomMixedCode).length := by
    rw [value_eq_planarHomMixed P pubInput]
    exact hp pubInput.val.toPlanarHomMixedCode
      (pubInput.val.toPlanarHomMixedCode_valid
        (Classical.choose pubInput.property))
  have hmixed :
      (MixedCode.encoding.encode
        pubInput.val.toPlanarHomMixedCode).length ≤
        16 * (GraphCode.encoding.encode g).length := by
    simpa only [pubInput, PlaneGraphInput.ofPlanarHomPlanarValid_code] using
      planarHomMixedCode_length_le_planarHom pubInput.val
  have hcanonical := GraphCode.decode_length_bound bits g hd
  have hsize :
      (MixedCode.encoding.encode
        pubInput.val.toPlanarHomMixedCode).length ≤
        224 * (bits.length + 1) := by omega
  have hpoly := PlanarHom.MachineComposition.natPolynomial_monotone p hsize
  have hvalue :
      (graphOracleProblem P).value bits =
        (numberFieldEncoding P.field.planarHomBasis).encode
          (value P pubInput) := by
    simp [graphOracleProblem, GraphCode.planarPromise,
      graphOracleValue, hd, hg, pubInput]
  rw [hvalue]
  apply hfield.trans
  simpa only [Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one] using hpoly

end SymPlGH.GHStatement
