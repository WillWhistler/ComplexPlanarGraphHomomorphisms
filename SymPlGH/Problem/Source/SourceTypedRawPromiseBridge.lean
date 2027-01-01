module

public import SymPlGH.Reduction.StructuredFiniteQueryPromiseBridge
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Problem.Source.SourceCostedTypedContextualAvailability
public import PlanarHom.GraphCodeNormalization
public import PlanarHom.PrescribedDomainQueryPromises
public import PlanarHom.MixedEvaluationPromises
public import PlanarHom.PromiseReductionTransport
public import PlanarHom.MachineCodeTransport
public import PlanarHom.MachineOutputTransport

/-! Raw prescribed-domain promises admit noncanonical decodable words. This
bridge normalizes them with a source-paid TM2 program, then transports
certified typed query batches back to the original raw promise. -/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity
open PlanarHom.PrescribedDomains
open SymPlGH.Reduction.Exact
open SymPlGH.Complexity.Structured
variable {bt ut dt : ℕ}

/-- Proof-erased encoding of every accepted raw prescribed-domain word. -/
abbrev rawDomainInputEncoding
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop) :=
  SymPlGH.BitEncoding.restrict SymPlGH.bitstringEncoding (EncodedInput B T)

/-- Canonical mixed-code encoding with its domain certificate. -/
abbrev typedDomainInputEncoding
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop) :=
  SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T)

/-- Decode a valid raw domain word to its unique typed mixed graph. -/
def rawTypedView
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop)
    (raw : {bits : Bits // EncodedInput B T bits}) :
    {g : MixedCode // EncodedGraph B T g} := by
  let h := (encodedInput_iff_graph B T raw.val).mp raw.property
  exact ⟨Classical.choose h, (Classical.choose_spec h).2⟩

private theorem rawTypedView_decode
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop)
    (raw : {bits : Bits // EncodedInput B T bits}) :
    encoding.decode raw.val = some (rawTypedView B T raw).val := by
  exact (Classical.choose_spec
    ((encodedInput_iff_graph B T raw.val).mp raw.property)).1

theorem fp_rawTypedView
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop) :
    FP (BitEncoding.ofLocal (rawDomainInputEncoding B T))
      (BitEncoding.ofLocal (typedDomainInputEncoding B T))
      (rawTypedView B T) := by
  let validWord (raw : {bits : Bits // EncodedInput B T bits}) :
      BitEncoding.ValidWord encoding :=
    ⟨raw.val, ⟨(rawTypedView B T raw).val,
      rawTypedView_decode B T raw⟩⟩
  have hview : FP (BitEncoding.ofLocal (rawDomainInputEncoding B T))
      (BitEncoding.ValidWord.encoding encoding) validWord :=
    fp_code_view _ _ _ (by intro raw; rfl)
  have hnorm : FP (BitEncoding.ValidWord.encoding encoding)
      encoding BitEncoding.ValidWord.value := ⟨normalizer⟩
  have hraw : FP (BitEncoding.ofLocal (rawDomainInputEncoding B T))
      encoding (fun raw => (rawTypedView B T raw).val) := by
    have h := hview.comp hnorm
    exact h.congr (by
      intro raw
      exact (BitEncoding.ValidWord.value_eq
        (rawTypedView_decode B T raw)))
  exact hraw.transportOutput (by intro raw; rfl)


/-- A raw valid domain word normalizes to its canonical typed graph by
one costed query. Exact evaluation is unchanged by normalization. -/
def rawCanonicalStructuredFiniteQuery
    {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
    {dimension : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix C C K)
    (U : Fin ut → C → K)
    (w : C → K)
    (D : Fin dt → Set C)
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop) :
    StructuredFiniteQuery
      (rawDomainInputEncoding B T) (typedDomainInputEncoding B T)
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun raw : {bits : Bits // EncodedInput B T bits} =>
        totalEvaluation M (extendedUnaries U D) w
          (rawTypedView B T raw).val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) w g.val) := by
  let transform := (fp_rawTypedView B T).toLocalProgram
    (typedDomainInputEncoding B T) (by intro _; rfl)
  let reduction : ProgramRecovery
      (rawDomainInputEncoding B T) (typedDomainInputEncoding B T)
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun raw : {bits : Bits // EncodedInput B T bits} =>
        totalEvaluation M (extendedUnaries U D) w
          (rawTypedView B T raw).val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) w g.val) := {
    transformProgram := transform
    recoverProgram := projectSecond
      (rawDomainInputEncoding B T) (numberFieldEncoding basis).toFinEncoding
    correct := by intro raw; rfl
  }
  exact reduction.toStructuredFiniteQuery 0


theorem rawTypedValue_eq_domainValue
    {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
    {dimension : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix C C K)
    (U : Fin ut → C → K)
    (w : C → K)
    (D : Fin dt → Set C)
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop)
    (raw : {bits : Bits // EncodedInput B T bits}) :
    (numberFieldEncoding basis).encode
      (totalEvaluation M (extendedUnaries U D) w
        (rawTypedView B T raw).val) =
      (domainEvaluationProblem basis M U w D B T).value raw.val := by
  let g := rawTypedView B T raw
  have hv := (g.property.planarValid B T).1
  change _ = evaluationValue basis M (extendedUnaries U D) w raw.val
  rw [evaluationValue_decode basis M (extendedUnaries U D) w
    raw.val g.val (rawTypedView_decode B T raw) hv]
  rw [totalEvaluation_valid M (extendedUnaries U D) w g.val hv]

/-- Normalization turns every valid raw domain word into one canonical
typed query, with an explicit polynomial answer bound. -/
def rawCanonicalToTypedPromisedReduction
    {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
    {dimension : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix C C K)
    (U : Fin ut → C → K)
    (w : C → K)
    (D : Fin dt → Set C)
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop) :
    PromisePolyTimeTuringReduction
      (structuredEncodedProblem (rawDomainInputEncoding B T)
        (numberFieldEncoding basis).toFinEncoding
        (fun raw : {bits : Bits // EncodedInput B T bits} =>
          totalEvaluation M (extendedUnaries U D) w
            (rawTypedView B T raw).val))
      (structuredEncodedProblem (typedDomainInputEncoding B T)
        (numberFieldEncoding basis).toFinEncoding
        (fun g : {g : MixedCode // EncodedGraph B T g} =>
          totalEvaluation M (extendedUnaries U D) w g.val)) := by
  let oracle := structuredEncodedProblem (typedDomainInputEncoding B T)
    (numberFieldEncoding basis).toFinEncoding
    (fun g : {g : MixedCode // EncodedGraph B T g} =>
      totalEvaluation M (extendedUnaries U D) w g.val)
  let bound := Classical.choose
    (domainEvaluationProblem_output_bound basis M U w D B T)
  have hbound := Classical.choose_spec
    (domainEvaluationProblem_output_bound basis M U w D B T)
  apply (rawCanonicalStructuredFiniteQuery basis M U w D B T).toPromiseReduction
    oracle ?_ ?_ bound ?_
  · intro g
    exact structuredEncodedProblem_valid_encode _ _ _ g
  · intro g
    exact structuredEncodedProblem_value_encode _ _ _ g
  · intro bits h
    obtain ⟨g, hg⟩ := h
    subst bits
    have hd : (domainEvaluationProblem basis M U w D B T).valid
        ((typedDomainInputEncoding B T).encode g) := g.property
    have hb := hbound _ hd
    rw [structuredEncodedProblem_value_encode] at ⊢
    change ((numberFieldEncoding basis).encode
      (totalEvaluation M (extendedUnaries U D) w g.val)).length ≤
      bound.eval (encoding.encode g.val).length
    change (evaluationValue basis M (extendedUnaries U D) w
      (encoding.encode g.val)).length ≤
      bound.eval (encoding.encode g.val).length at hb
    rw [evaluationValue_encode basis M (extendedUnaries U D) w g.val
      (g.property.planarValid B T).1] at hb
    simpa only [totalEvaluation_valid M (extendedUnaries U D) w g.val
      (g.property.planarValid B T).1] using hb


/-- Every alternate raw domain encoding reduces to the canonical typed
presentation by a charged one-query program. -/
def domainToCanonicalTypedPromisedReduction
    {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
    {dimension : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix C C K)
    (U : Fin ut → C → K)
    (w : C → K)
    (D : Fin dt → Set C)
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop) :
    PromisePolyTimeTuringReduction
      (domainEvaluationProblem basis M U w D B T)
      (structuredEncodedProblem (typedDomainInputEncoding B T)
        (numberFieldEncoding basis).toFinEncoding
        (fun g : {g : MixedCode // EncodedGraph B T g} =>
          totalEvaluation M (extendedUnaries U D) w g.val)) := by
  let r := rawCanonicalToTypedPromisedReduction basis M U w D B T
  apply r.transport (domainEvaluationProblem basis M U w D B T)
    (structuredEncodedProblem (typedDomainInputEncoding B T)
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) w g.val))
  · intro raw h
    exact ⟨⟨raw, h⟩, rfl⟩
  · intro raw h
    exact h
  · intro raw h
    let a : {bits : Bits // EncodedInput B T bits} := ⟨raw, h⟩
    calc
      (domainEvaluationProblem basis M U w D B T).value raw =
          (numberFieldEncoding basis).encode
            (totalEvaluation M (extendedUnaries U D) w
              (rawTypedView B T a).val) :=
        (rawTypedValue_eq_domainValue basis M U w D B T a).symm
      _ = (structuredEncodedProblem (rawDomainInputEncoding B T)
          (numberFieldEncoding basis).toFinEncoding
          (fun raw : {bits : Bits // EncodedInput B T bits} =>
            totalEvaluation M (extendedUnaries U D) w
              (rawTypedView B T raw).val)).value raw := by
        exact (structuredEncodedProblem_value_encode
          (rawDomainInputEncoding B T)
          (numberFieldEncoding basis).toFinEncoding
          (fun raw : {bits : Bits // EncodedInput B T bits} =>
            totalEvaluation M (extendedUnaries U D) w
              (rawTypedView B T raw).val) a).symm
  · intro raw h
    rfl


/-- A certified typed finite-query reduction extends to every accepted raw
domain word. Source normalization and exact oracle answers are both charged. -/
def typedStructuredFiniteQueryToDomainReduction
    {C KT KS : Type}
    [Fintype C] [Field KT] [Algebra ℚ KT]
    [Field KS] [Algebra ℚ KS]
    {dimT dimS btT btS utT utS : ℕ}
    (basisT : Module.Basis (Fin dimT) ℚ KT)
    (basisS : Module.Basis (Fin dimS) ℚ KS)
    (MT : Fin btT → Matrix C C KT)
    (UT : Fin utT → C → KT)
    (wT : C → KT)
    (MS : Fin btS → Matrix C C KS)
    (US : Fin utS → C → KS)
    (wS : C → KS)
    (D : Fin dt → Set C)
    (BT : Fin btT → Fin dt → Fin dt → Prop)
    (BS : Fin btS → Fin dt → Fin dt → Prop)
    (TT : Fin utT → Fin dt → Prop)
    (TS : Fin utS → Fin dt → Prop)
    (reduction : StructuredFiniteQuery
      (typedDomainInputEncoding BT TT)
      (typedDomainInputEncoding BS TS)
      (numberFieldEncoding basisT).toFinEncoding
      (numberFieldEncoding basisS).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph BT TT g} =>
        totalEvaluation MT (extendedUnaries UT D) wT g.val)
      (fun g : {g : MixedCode // EncodedGraph BS TS g} =>
        totalEvaluation MS (extendedUnaries US D) wS g.val)) :
    PromisePolyTimeTuringReduction
      (domainEvaluationProblem basisT MT UT wT D BT TT)
      (domainEvaluationProblem basisS MS US wS D BS TS) := by
  let normalize := domainToCanonicalTypedPromisedReduction
    basisT MT UT wT D BT TT
  let oracle := domainEvaluationProblem basisS MS US wS D BS TS
  let bound := Classical.choose
    (domainEvaluationProblem_output_bound basisS MS US wS D BS TS)
  have hbound := Classical.choose_spec
    (domainEvaluationProblem_output_bound basisS MS US wS D BS TS)
  let compiled := reduction.toPromiseReduction oracle
    (by intro g; exact g.property)
    (by
      intro g
      have hv := (g.property.planarValid BS TS).1
      change evaluationValue basisS MS (extendedUnaries US D) wS
        (encoding.encode g.val) =
        (numberFieldEncoding basisS).encode
          (totalEvaluation MS (extendedUnaries US D) wS g.val)
      rw [evaluationValue_encode basisS MS (extendedUnaries US D) wS g.val hv,
        totalEvaluation_valid MS (extendedUnaries US D) wS g.val hv])
    bound hbound
  exact normalize.trans compiled

end PlanarHom.Complexity.MixedCode

namespace PlanarHom.AlgebraicProductInterpolation.RealLanguage
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
variable {q dt s : ℕ}

/-- Costed contextual availability supplies the source's full raw-word
promised reduction, including alternate decodable input encodings. -/
theorem CostedTypedContextuallyAvailable.toSource
    (D : Fin dt → Set (Fin q))
    (F : Fin s → Matrix (Fin q) (Fin q) ℝ)
    (FB : Fin s → Fin dt → Fin dt → Prop)
    (N : Matrix (Fin q) (Fin q) ℝ)
    (NB : Fin dt → Fin dt → Prop)
    (h : CostedTypedContextuallyAvailable D F FB N NB) :
    TypedContextuallyAvailable D F FB N NB := by
  refine ⟨h.algebraic, ?_⟩
  intro bt ut L B T hunit hcontains
  obtain ⟨reduction⟩ := h.reduction L B T hunit hcontains
  let V := L.appendBinary N h.algebraic
  have r := typedStructuredFiniteQueryToDomainReduction
    V.basis L.basis V.matricesK V.unariesK V.weightsK
    L.matricesK L.unariesK L.weightsK D
    (appendOne B NB) B T T reduction
  exact ⟨r⟩

end PlanarHom.AlgebraicProductInterpolation.RealLanguage
