module

public import SymPlGH.Problem.EdgeScale
public import SymPlGH.Problem.EvenSelectorAlgorithm
public import PlanarHom.ListUnaryLengthMachine
public import PlanarHom.FixedPowerMachines
public import PlanarHom.FixedFieldArithmeticMachines

/-!
# Costed uniform edge scaling for planar GH

The public plane-graph code exposes its edge list through a polynomial-time
machine. Fixed-field powering, multiplication and division then transport
an exact GH evaluator across a nonzero uniform edge scale.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

/-- Read the number of edge occurrences, including loops and parallel
edges, as a unary natural from the official public GH graph word. -/
theorem fp_publicEdgeCount :
    FP publicInputBits BitEncoding.unaryNat
      (fun input : PlaneGraphInput => input.val.edges.length) := by
  have hdecode : Nonempty (Turing.TM2ComputableInPolyTime
      publicInputBits.encode encodePlaneGraphInput
      (id : PlaneGraphInput → PlaneGraphInput)) :=
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  have hfirst := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hdecode PlaneGraphInput.toPlanarHomMixedInput_polytime
  let edge : PlanarHom.Complexity.BitEncoding (ℕ × (ℕ × ℕ)) :=
    BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat)
  have htyped : FP
      (MixedCode.encoding.restrict (MixedCode.PlanarValid 1 0))
      BitEncoding.unaryNat
      (fun g => g.val.edges.length) :=
    FP.transportInput Subtype.val (fun _ => rfl)
      ((MixedCode.fp_edges).comp
        (PlanarHom.ListUnaryLengthMachine.fp_length edge))
  have h : FP publicInputBits BitEncoding.unaryNat
      (fun input : PlaneGraphInput =>
        (PlaneGraphInput.toPlanarHomMixedInput input).val.edges.length) := by
    have hh : FP publicInputBits
        (MixedCode.encoding.restrict (MixedCode.PlanarValid 1 0))
        PlaneGraphInput.toPlanarHomMixedInput := by
      simpa only [FP, BitEncoding.toFinEncoding, Function.comp_def, id_eq]
        using hfirst
    exact hh.comp htyped
  exact h.congr (fun input => by
    simp [PlaneGraphInput.toPlanarHomMixedInput,
      GraphCode.toPlanarHomMixedCode])

/-- Convert any official GH evaluator to the fixed-field bit encoding.
This shares the public input and answer codecs used by the selector. -/
theorem fp_publicValue_of_algorithm {q : ℕ} (P : Presentation q)
    (algorithm : HasPolynomialTimeAlgorithm P) :
    FP publicInputBits (numberFieldEncoding P.field.planarHomBasis)
      (value P) := by
  have hdecode : Nonempty (Turing.TM2ComputableInPolyTime
      publicInputBits.encode encodePlaneGraphInput
      (id : PlaneGraphInput → PlaneGraphInput)) :=
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  have hfirst := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hdecode algorithm
  have hsecond := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hfirst P.field.planar_hom_answer_reader
  obtain ⟨machine⟩ := hsecond
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro input
  have h := machine.outputsFun input
  dsimp only [Function.comp, id] at h
  simpa only [BitEncoding.toFinEncoding] using h

/-- Return from the fixed-field bit encoding to the official GH value
word, after a supplied bit-encoded evaluator has run. -/
theorem hasPolynomialTimeAlgorithm_of_fp_publicValue {q : ℕ}
    (P : Presentation q)
    (algorithm : FP publicInputBits
      (numberFieldEncoding P.field.planarHomBasis) (value P)) :
    HasPolynomialTimeAlgorithm P := by
  have hbitize : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneGraphInput publicInputBits.encode
      (id : PlaneGraphInput → PlaneGraphInput)) :=
    ⟨SymPlGH.Bridge.AlphabetMachine.bitizeOutputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  have hfirst := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hbitize algorithm
  have hfinal := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hfirst P.field.planar_hom_answer_writer
  obtain ⟨machine⟩ := hfinal
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro input
  have h := machine.outputsFun input
  dsimp only [Function.comp, id] at h
  exact h

/-- Uniform edge scaling preserves polynomial-time evaluation in the
forward direction, including a zero scalar. -/
theorem edgeScale_hasPolynomialTimeAlgorithm_of_original {q : ℕ}
    (P : Presentation q) (scalar : P.field.K)
    (algorithm : HasPolynomialTimeAlgorithm P) :
    HasPolynomialTimeAlgorithm (P.edgeScale scalar) := by
  let F := numberFieldEncoding P.field.planarHomBasis
  have hsource : FP publicInputBits F (value P) :=
    fp_publicValue_of_algorithm P algorithm
  have hpower : FP publicInputBits F
      (fun input : PlaneGraphInput =>
        scalar ^ input.val.edges.length) :=
    fp_publicEdgeCount.comp
      (PlanarHom.FixedPowerMachines.fp_power
        P.field.planarHomBasis scalar)
  have hscaled : FP publicInputBits F
      (fun input : PlaneGraphInput =>
        scalar ^ input.val.edges.length * value P input) :=
    (hpower.pair hsource).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication
        P.field.planarHomBasis)
  have htarget : FP publicInputBits F
      (value (P.edgeScale scalar)) :=
    hscaled.congr (fun input =>
      (value_edgeScale P scalar input).symm)
  exact hasPolynomialTimeAlgorithm_of_fp_publicValue
    (P.edgeScale scalar) htarget

/-- A nonzero edge scale can also be removed in polynomial time by
fixed-field division. The nonzero hypothesis is needed for recovery. -/
theorem original_hasPolynomialTimeAlgorithm_of_edgeScale {q : ℕ}
    (P : Presentation q) (scalar : P.field.K)
    (hscalar : scalar ≠ 0)
    (algorithm : HasPolynomialTimeAlgorithm (P.edgeScale scalar)) :
    HasPolynomialTimeAlgorithm P := by
  let F := numberFieldEncoding P.field.planarHomBasis
  let S : PlaneGraphInput → P.field.K := value (P.edgeScale scalar)
  have hsource : FP publicInputBits F S :=
    fp_publicValue_of_algorithm (P.edgeScale scalar) algorithm
  have hpower : FP publicInputBits F
      (fun input : PlaneGraphInput =>
        scalar ^ input.val.edges.length) :=
    fp_publicEdgeCount.comp
      (PlanarHom.FixedPowerMachines.fp_power
        P.field.planarHomBasis scalar)
  have hdivide : FP publicInputBits F
      (fun input : PlaneGraphInput =>
        S input / scalar ^ input.val.edges.length) :=
    (hsource.pair hpower).comp
      (PlanarHom.FixedFieldArithmetic.fp_division
        P.field.planarHomBasis)
  have htarget : FP publicInputBits F (value P) := by
    apply hdivide.congr
    intro input
    dsimp [S]
    rw [value_edgeScale P scalar input]
    exact mul_div_cancel_left₀ (value P input)
      (pow_ne_zero _ hscalar)
  exact hasPolynomialTimeAlgorithm_of_fp_publicValue P htarget

/-- For a fixed nonzero scalar, uniform edge scaling is an FP
equivalence on the exact public GH encoding. -/
theorem edgeScale_hasPolynomialTimeAlgorithm_iff {q : ℕ}
    (P : Presentation q) (scalar : P.field.K)
    (hscalar : scalar ≠ 0) :
    HasPolynomialTimeAlgorithm (P.edgeScale scalar) ↔
      HasPolynomialTimeAlgorithm P :=
  ⟨original_hasPolynomialTimeAlgorithm_of_edgeScale P scalar hscalar,
    edgeScale_hasPolynomialTimeAlgorithm_of_original P scalar⟩

end SymPlGH.GHStatement
