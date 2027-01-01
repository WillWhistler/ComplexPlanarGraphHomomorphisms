module

public import SymPlGH.Problem.Graph.GraphCodeGrammar
public import SymPlGH.Encoding.Subtype
public import SymPlGH.Reduction.StructuredFiniteQueryPromiseBridge
public import SymPlGH.Reduction.StructuredFiniteQueryPrecompose
public import SymPlGH.Reduction.StructuredFiniteQueryRecodeValues
public import PlanarHom.GraphCodeNormalization
public import PlanarHom.LocalProgramBridge
public import PlanarHom.MainDichotomiesClosed
public import PlanarHom.PositiveClassMomentSourceRigidity
public import PlanarHom.BipartiteTensorWeightHardnessConditional

/-!
# Positive vertex weights under public GH nonhardness

A costed finite-query reduction on typed mixed graphs gives access on
every accepted raw mixed word. The mixed normalizer and the public
answer recoder preserve the exact values in their respective fields.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.Structures
open scoped Classical
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev RawMixed (bt ut : ℕ) := {bits : Bits // PlanarInput bt ut bits}
abbrev TypedMixed (bt ut : ℕ) := {g : MixedCode // g.PlanarValid bt ut}
abbrev rawMixedBits (bt ut : ℕ) :=
  SymPlGH.BitEncoding.restrict SymPlGH.bitstringEncoding (PlanarInput bt ut)
abbrev typedMixedBits (bt ut : ℕ) :=
  SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid bt ut)

def mixedTypedView {bt ut : ℕ} (raw : RawMixed bt ut) : TypedMixed bt ut :=
  ⟨Classical.choose raw.property, (Classical.choose_spec raw.property).2⟩

theorem mixedTypedView_decode {bt ut : ℕ} (raw : RawMixed bt ut) :
    encoding.decode raw.val = some (mixedTypedView raw).val :=
  (Classical.choose_spec raw.property).1

def mixedTypedViewProgram (bt ut : ℕ) :
    Program (RawMixed bt ut) (TypedMixed bt ut) (rawMixedBits bt ut) (typedMixedBits bt ut) := by
  let view (raw : RawMixed bt ut) : BitEncoding.ValidWord encoding :=
    ⟨raw.val, ⟨(mixedTypedView raw).val, mixedTypedView_decode raw⟩⟩
  have hview : FP (BitEncoding.ofLocal (rawMixedBits bt ut))
      (BitEncoding.ValidWord.encoding encoding) view :=
    fp_code_view _ _ _ (fun _ => rfl)
  have hnorm : FP (BitEncoding.ValidWord.encoding encoding) encoding BitEncoding.ValidWord.value :=
    ⟨MixedCode.normalizer⟩
  have hraw : FP (BitEncoding.ofLocal (rawMixedBits bt ut)) encoding
      (fun raw => (mixedTypedView raw).val) :=
    (hview.comp hnorm).congr (fun raw => BitEncoding.ValidWord.value_eq (mixedTypedView_decode raw))
  have htyped : FP (BitEncoding.ofLocal (rawMixedBits bt ut))
      (BitEncoding.ofLocal (typedMixedBits bt ut)) mixedTypedView :=
    hraw.transportOutput (fun _ => rfl)
  exact Program.ofPolytime _ _ mixedTypedView htyped

/-- A costed mixed-graph reduction reaches the public bit oracle on
every accepted raw mixed word. The normalization pays for decoding,
and the public answer-length bound charges the returned coordinates. -/
def mixedToPublicBitOracleOfStructuredFiniteQuery
    {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
    {dim bt ut q : ℕ} (P : Presentation q)
    (basis : Module.Basis (Fin dim) ℚ K)
    (M : Fin bt → Matrix C C K) (U : Fin ut → C → K) (w : C → K)
    (access : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid bt ut))
      publicInputBits.toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid bt ut} => totalEvaluation M U w g.val)
      (value P)) :
    PromisePolyTimeTuringReduction (evaluationProblem basis M U w) (publicBitProblem P) := by
  let typed := access.precomposeInput (mixedTypedViewProgram bt ut)
  let paid := typed.recodeValues
    (Program.identity (numberFieldEncoding basis).toFinEncoding)
    (ghPublicAnswerReader P.field)
    (Program.identity_run _)
    (ghPublicAnswerReader_run P.field)
  let bound := Classical.choose (publicBitProblem_answer_bound P)
  have hbound := Classical.choose_spec (publicBitProblem_answer_bound P)
  have hanswer (input : PlanarCounting.Statement.PlaneGraphInput) :
      (publicBitProblem P).value (publicInputBits.encode input) =
        (SymPlGH.Bridge.valueBitEncoding P.field.toValueCodecPresentation).encode (value P input) := by
    rw [publicBitProblem_value_encode]
    change SymPlGH.Bridge.encodeAlphabetWord (PlanarCounting.Statement.encodeValue P.field (value P input)) =
      SymPlGH.Bridge.encodeAlphabetWord
        (SymPlGH.Statement.encodeValue P.field.toValueCodecPresentation (value P input))
    rw [P.field.toValueCodecPresentation_encodeValue]
  let compiled := paid.toPromiseReduction (publicBitProblem P)
    (publicBitProblem_valid_encode P) hanswer bound hbound
  refine compiled.transport (evaluationProblem basis M U w) (publicBitProblem P)
    (fun bits h => ⟨⟨bits, h⟩, rfl⟩) (fun _ h => h) ?_ (fun _ _ => rfl)
  intro bits h
  let raw : RawMixed bt ut := ⟨bits, h⟩
  let f (input : RawMixed bt ut) := totalEvaluation M U w (mixedTypedView input).val
  change evaluationValue basis M U w bits =
    (structuredEncodedProblem (rawMixedBits bt ut) (numberFieldEncoding basis).toFinEncoding f).value
      ((rawMixedBits bt ut).encode raw)
  rw [structuredEncodedProblem_value_encode]
  change evaluationValue basis M U w bits =
    (numberFieldEncoding basis).encode (totalEvaluation M U w (mixedTypedView raw).val)
  rw [evaluationValue_decode basis M U w bits (mixedTypedView raw).val
    (mixedTypedView_decode raw) (mixedTypedView raw).property.1,
    totalEvaluation_valid M U w (mixedTypedView raw).val (mixedTypedView raw).property.1]

/-- A weighted source of a nonhard public problem is nonhard at its
raw promise interface. -/
theorem notPromisedSharpPHard_of_publicBitOracle
    {q : ℕ} (P : Presentation q) {source : PromiseProblem}
    (access : PromisePolyTimeTuringReduction source (publicBitProblem P))
    (hnot : ¬ IsTuringHard P) : ¬ PromisedSharpPHard source :=
  fun hard => hnot (isTuringHard_of_promisedSharpPHard P (hard.trans access))

/-- The weighted Liu–Meng condition holds for a nonnegative symmetric
source with one fixed positive weight vector that reaches a nonhard
public GH problem by charged Turing reduction. -/
theorem positiveVertexWeightClass_of_publicBitOracle
    {q h : ℕ} (P : Presentation h) (L : RealLanguage q 1 0)
    (hs : ∀ i j, L.matrices 0 i j = L.matrices 0 j i)
    (hnn : ∀ i j, 0 ≤ L.matrices 0 i j) (hw : ∀ i, 0 < L.weights i)
    (access : PromisePolyTimeTuringReduction L.problem (publicBitProblem P))
    (hnot : ¬ IsTuringHard P) :
    PositiveVertexWeightClass (L.matrices 0) L.weights hs := by
  by_contra failure
  exact notPromisedSharpPHard_of_publicBitOracle P access hnot
    ((PlanarHom.MainDichotomyScope.theorem13 L hs hnn hw).2 failure)

/-- The same structural condition for a costed source on typed plane
multigraphs. The oracle uses the source language's one binary label,
its fixed vertex weights, and its generated exact field basis. -/
theorem positiveVertexWeightClass_of_publicFiniteQuery
    {q h : ℕ} (P : Presentation h) (L : RealLanguage q 1 0)
    (hs : ∀ i j, L.matrices 0 i j = L.matrices 0 j i)
    (hnn : ∀ i j, 0 ≤ L.matrices 0 i j) (hw : ∀ i, 0 < L.weights i)
    (access : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      publicInputBits.toFinEncoding (numberFieldEncoding L.basis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation L.matricesK L.unariesK L.weightsK g.val)
      (value P))
    (hnot : ¬ IsTuringHard P) :
    PositiveVertexWeightClass (L.matrices 0) L.weights hs :=
  positiveVertexWeightClass_of_publicBitOracle P L hs hnn hw
    (mixedToPublicBitOracleOfStructuredFiniteQuery P L.basis L.matricesK L.unariesK L.weightsK access)
    hnot

open PlanarHom.Boolean
open PlanarHom.PositiveRealCore

end SymPlGH.GHStatement
