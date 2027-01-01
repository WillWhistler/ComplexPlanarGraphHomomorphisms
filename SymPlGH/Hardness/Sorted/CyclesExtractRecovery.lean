module

public import SymPlGH.Problem.Four.FourPortZeroPinRawRecovery

/-!
# Zero-pin recovery for any fixed Boolean language

Lemma 27.12, in the non-adaptive form. For a fixed Boolean
language whose pinned value at zero is nonzero on every instance
(`ZeroPinLive`), one costed program recovers the partition function of an
instance from the `m`-th powers of its pinned values at enough distinct
points (`exists_zeroPinRawRecoveryProgram`). The four-port recovery of the
defect source is the case of one language; the proof is the same:
interpolation of the powered polynomial, then the root-prefix recurrence
from its known constant term.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Extract

open SymPlGH.SheetSelector
open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Statement SymPlGH.Problem SymPlGH.Problem.CSP
open PlanarHom PlanarHom.Complexity PlanarHom.CoefficientListAlgebra
open Polynomial
open scoped BigOperators Classical

variable (P : Presentation 2) {d : ℕ} (basis : Module.Basis (Fin d) ℚ P.K)
  (lang : WeightedLanguage P.K 2)

/-- The pinned value at zero is nonzero on every instance of the language. -/
def ZeroPinLive : Prop :=
  ∀ (input : RawInstance) (well : input.WellFormed lang.toIndexedArityFamily),
    zeroPinConstant (input.denoteWeighted lang well) ≠ 0

include basis in
/-- One coefficient polynomial works for all checked source words. -/
theorem zeroPin_rootPrefixValue_exact (live : ZeroPinLive P lang) {exponent : ℕ}
    (positive : 0 < exponent) :
    ∃ budget : Polynomial ℕ, ∀ (input : RawInstance) (well : input.WellFormed lang.toIndexedArityFamily),
      let I := input.denoteWeighted lang well
      ∀ power : List P.K, polynomial power = (zeroPinnedPolynomial I)^exponent →
        let constant := zeroPinConstant I
        let divisor := (exponent : P.K) * constant^(exponent-1)
        let ticks := List.replicate input.scopeEntryCount ()
        let cap := rootPrefixEncodedCap basis power divisor (ticks.length+1)
          (budget.eval (zeroPinCoefficientWordLength I))
        (rootPrefixValueProgram basis exponent).run ((cap, rootPrefixInitial power exponent constant), ticks) =
          I.partitionFunction := by
  let : CharZero P.K := algebraRat.charZero P.K
  let alphabet := fun row : (Σ label : Fin lang.signatureCount, Fin (lang.arity label) → Fin 2) =>
    lang.signature row.1 row.2
  obtain ⟨p, bounds⟩ := exists_zeroPinCoefficientBitBound basis alphabet
  refine ⟨p, ?_⟩
  intro input well I power powerEq constant divisor ticks cap
  have coeffBounds := bounds I (fun c pins => ⟨input.labelAt well c, pins⟩) (fun _ _ => rfl)
  have degree := zeroPinnedPolynomial_degree I
  rw [raw_zero_pin_port_count lang input well] at degree
  have degree' : (zeroPinnedPolynomial I).natDegree ≤ ticks.length := by simpa [ticks] using degree
  have constEq : (zeroPinnedPolynomial I).coeff 0 = constant := zeroPinnedPolynomial_coeff_zero I
  have liveConst := live input well
  have read := rootPrefixValueProgram_exact basis (zeroPinnedPolynomial I) power positive
    (constEq ▸ liveConst) powerEq ticks degree' (p.eval (zeroPinCoefficientWordLength I)) (fun n _ => coeffBounds n)
  simpa only [constEq, zeroPinnedPolynomial_eval, zeroPinnedValue_one, divisor, cap] using read

/-- A polynomial of degree below `n` is recovered from its first `n` coefficients. -/
theorem polynomial_ofFn_coeff (p : Polynomial P.K) (n : ℕ) (degree : p.natDegree < n) :
    polynomial (List.ofFn (fun i : Fin n => p.coeff i.val)) = p := by
  ext i
  rw [polynomial_coeff]
  by_cases below : i < n
  · rw [List.getElem?_eq_getElem (by simpa using below), Option.getD_some, List.getElem_ofFn]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt below), Option.getD_none]
    exact (coeff_eq_zero_of_natDegree_lt (degree.trans_le (Nat.le_of_not_gt below))).symm

/-- A sufficiently long distinct sample row recovers the CSP value. -/
theorem zeroPin_sampleRecovery_exact (live : ZeroPinLive P lang) {exponent : ℕ} (positive : 0 < exponent) :
    ∃ budget : Polynomial ℕ, ∀ (input : RawInstance) (well : input.WellFormed lang.toIndexedArityFamily)
      (nodes : List P.K), nodes.Nodup → exponent * input.scopeEntryCount < nodes.length →
      let I := input.denoteWeighted lang well
      let samples := List.ofFn (fun i : Fin nodes.length => (zeroPinnedValue I (nodes.get i))^exponent)
      let bits := budget.eval (zeroPinCoefficientWordLength I)
      let ticks := List.replicate input.scopeEntryCount ()
      (zeroPinSampleRecoveryProgram P basis exponent).run ((zeroPinConstant I,bits,ticks),(nodes,samples)) =
        I.partitionFunction := by
  let : CharZero P.K := algebraRat.charZero P.K
  obtain ⟨budget, recover⟩ := zeroPin_rootPrefixValue_exact P basis lang live positive
  refine ⟨budget, ?_⟩
  intro input well nodes distinct enough I samples bits ticks
  let powered := (zeroPinnedPolynomial I)^exponent
  have bound := zeroPinnedPolynomial_degree I
  rw [raw_zero_pin_port_count lang input well] at bound
  have degree : powered.natDegree < nodes.length := by
    change ((zeroPinnedPolynomial I)^exponent).natDegree < _
    rw [natDegree_pow]
    exact (Nat.mul_le_mul_left exponent bound).trans_lt enough
  have strict : powered.degree < nodes.length := degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr degree)
  have samplesEq : samples = List.ofFn (fun i : Fin nodes.length => powered.eval (nodes.get i)) := by
    simp only [samples, powered, eval_pow, zeroPinnedPolynomial_eval]
  simp only [zeroPinSampleRecoveryProgram_run, rootPrefixFromPowerProgram_run]
  rw [samplesEq, P.lagrangeSamplePolynomialProgram_eq_coefficients nodes powered distinct strict]
  exact recover input well _ (polynomial_ofFn_coeff P powered nodes.length degree)

abbrev RawBits_cyclesExtractRecovery := RawInstance.complexityBitEncoding
abbrev Unary_cyclesExtractRecovery := unaryNatBitEncoding
abbrev CyclesExtractRecovery.SampleBits := prodBitEncoding (listBitEncoding P.bitEncoding) (listBitEncoding P.bitEncoding)
open CyclesExtractRecovery

/-- The control word length, from the variable, constraint and port counts. -/
def zeroPinWordLengthProgram : Program RawInstance ℕ RawBits_cyclesExtractRecovery Unary_cyclesExtractRecovery :=
  let counts := addUnary.comp (RawInstance.variableCountUnaryProgram.fanout
    RawInstance.constraintCountUnaryProgram)
  successorUnary.comp (addUnary.comp (counts.fanout zeroPinScopeCountProgram))

/-- The program computes the coefficient word length of the zero-pin polynomial of a well-formed
    instance. -/
theorem zeroPinWordLengthProgram_run (input : RawInstance)
    (well : input.WellFormed lang.toIndexedArityFamily) :
    zeroPinWordLengthProgram.run input = zeroPinCoefficientWordLength (input.denoteWeighted lang well) := by
  simp only [zeroPinWordLengthProgram, Program.comp_run, Program.fanout_run, successorUnary_run, addUnary_run,
    RawInstance.variableCountUnaryProgram_run, RawInstance.constraintCountUnaryProgram_run,
    zeroPinScopeCountProgram_run, zeroPinCoefficientWordLength, ZeroPinPort, Fintype.card_sigma,
    Fintype.card_fin, raw_zero_pin_port_count lang input well]
  change input.variableCount + input.constraints.length + input.scopeEntryCount + 1 =
    1 + Fintype.card (Fin input.variableCount) + Fintype.card (Fin input.constraints.length) +
      input.scopeEntryCount
  simp only [Fintype.card_fin]
  omega

/-- The pinned value at zero, computed from the source word. -/
def zeroPinConstantProgramL : Program RawInstance P.K RawBits_cyclesExtractRecovery P.bitEncoding :=
  let localSum := fun i : Fin lang.signatureCount =>
    ∑ pins : Fin (lang.arity i) → Fin 2, lang.signature i pins
  let factors := RawInstance.tablewiseScalarProductProgram P lang localSum
  P.multiplicationProgram.comp ((zeroPinCommonScaleProgram P).fanout factors)

/-- The program computes the zero-pin constant of a well-formed instance. -/
theorem zeroPinConstantProgramL_run (input : RawInstance)
    (well : input.WellFormed lang.toIndexedArityFamily) :
    (zeroPinConstantProgramL P lang).run input = zeroPinConstant (input.denoteWeighted lang well) := by
  simp only [zeroPinConstantProgramL, Program.comp_run, Program.fanout_run, P.multiplicationProgram_run,
    zeroPinCommonScaleProgram_run,
    RawInstance.tablewiseScalarProductProgram_run _ _ _ _ well, zeroPinConstant,
    raw_zero_pin_port_count lang input well]
  congr 2
  exact congrArg (fun n => (2 : P.K)^n) (Fintype.card_fin input.variableCount).symm

/-- Root recovery with a fixed coefficient-size polynomial. -/
def zeroPinRawRecoveryProgramL (budget : Polynomial ℕ) (exponent : ℕ) :
    Program (RawInstance × (List P.K × List P.K)) P.K
      (prodBitEncoding RawBits_cyclesExtractRecovery (SampleBits P)) P.bitEncoding := by
  let paid := PlanarHom.SourceUnaryRecode.fp_recode.comp
    ((PlanarHom.UnaryPolynomialMachines.fp_eval budget).comp PlanarHom.LocalUnaryRecode.fp_recode)
  let bounded := Program.ofPolytime Unary_cyclesExtractRecovery Unary_cyclesExtractRecovery (fun n => budget.eval n) paid
  let raw := projectFirst RawBits_cyclesExtractRecovery (SampleBits P)
  let bits := bounded.comp zeroPinWordLengthProgram
  let ticks := unaryMarkers.comp zeroPinScopeCountProgram
  let controls := ((zeroPinConstantProgramL P lang).fanout (bits.fanout ticks)).comp raw
  exact (zeroPinSampleRecoveryProgram P basis exponent).comp (controls.fanout (projectSecond RawBits_cyclesExtractRecovery (SampleBits P)))

include basis in
/-- **Zero-pin recovery for a fixed language.** One polynomial-time program
recovers the partition function from the `exponent`-th powers of the pinned
values at any distinct nodes, more than `exponent · #ports` of them. -/
theorem exists_zeroPinRawRecoveryProgram (live : ZeroPinLive P lang) {exponent : ℕ}
    (positive : 0 < exponent) :
    ∃ recover : Program (RawInstance × (List P.K × List P.K)) P.K
        (prodBitEncoding RawBits_cyclesExtractRecovery (SampleBits P)) P.bitEncoding,
      ∀ (input : RawInstance) (well : input.WellFormed lang.toIndexedArityFamily)
      (nodes : List P.K), nodes.Nodup → exponent * input.scopeEntryCount < nodes.length →
      let I := input.denoteWeighted lang well
      let samples := List.ofFn (fun i : Fin nodes.length => (zeroPinnedValue I (nodes.get i))^exponent)
      recover.run (input,nodes,samples) = I.partitionFunction := by
  obtain ⟨budget, exactSamples⟩ := zeroPin_sampleRecovery_exact P basis lang live positive
  refine ⟨zeroPinRawRecoveryProgramL P basis lang budget exponent, ?_⟩
  intro input well nodes distinct enough I samples
  simp only [zeroPinRawRecoveryProgramL, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, zeroPinConstantProgramL_run P lang input well,
    zeroPinWordLengthProgram_run P lang input well, zeroPinScopeCountProgram_run]
  exact exactSamples input well nodes distinct enough

end SymPlGH.Hardness.Sorted.Cycles.Extract
