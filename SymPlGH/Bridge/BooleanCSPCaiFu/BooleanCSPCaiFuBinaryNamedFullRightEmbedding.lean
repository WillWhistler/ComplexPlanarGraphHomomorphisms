module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryLeafFixedDegreeProgram
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedBinarySubstitution
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPlanarLabelEmbeddingProgram
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNamedFourWeightMenu
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricBinaryLeafQuery
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine

/-!
# Literal right labels for the bounded binary source

The paid binary dressing printer uses two temporary CSP labels: the
selected binary and one projective unary. Here the binary maps to the
last adjoined right row, while the unary maps to its actual named row
in the original palette. Numeric constraints are relabelled by the
standard-TM2 fixed lookup, and the ordered incidence geometry keeps
its degree certificate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

theorem namedBinarySignature_cast
    {K : Type} {first second : Statement.Signature K 2}
    {arity : ℕ} (heq : first = second)
    (hfirst : first.arity = arity)
    (hsecond : second.arity = arity)
    (bits : Fin arity → Fin 2) :
    first.table (bits ∘ Fin.cast hfirst) =
      second.table (bits ∘ Fin.cast hsecond) := by
  cases heq
  rfl

/-- Embed the printer's two literal tables into the entire original
right list followed by the one selected binary. -/
noncomputable def caiFuBinaryNamedFullRightEmbedding
    (P : Presentation 2) (x y z b : P.K)
    (right : CaiFuNamedRightProjectiveUnary P b) :
    CSPFixedLabelEmbedding
      (caiFuBinaryNamedUnaryLanguage x y z right.scalar b)
      (languageOfList
        (P.extend []
          [caiFuBinaryCoreSignature
            (fun bits : Fin 2 → Fin 2 =>
              caiFuSymmetricBinaryMatrix x y z (bits 0) (bits 1))]).palette.right) := by
  let binary : Statement.Signature P.K 2 :=
    caiFuBinaryCoreSignature
      (fun bits : Fin 2 → Fin 2 =>
        caiFuSymmetricBinaryMatrix x y z (bits 0) (bits 1))
  let target := P.palette.right ++ [binary]
  let source := caiFuBinaryNamedUnaryLanguage x y z right.scalar b
  let selected : Fin target.length :=
    ⟨P.palette.right.length, by simp [target]⟩
  let unary : Fin target.length :=
    ⟨right.label.val, by simp [target]⟩
  let label (index : Fin source.signatureCount) : Fin target.length :=
    if index.val = 0 then selected else unary
  have hselected : target.get selected = binary := by
    simp [target, selected, List.get_eq_getElem,
      List.getElem_append_right]
  have hunary : target.get unary = P.palette.right.get right.label := by
    simp [target, unary, List.get_eq_getElem,
      List.getElem_append_left right.label.isLt]
  refine {
    label := label
    arity_eq := ?_
    table_eq := ?_ }
  · intro index
    fin_cases index
    · simp [label, selected, target, binary, source,
        caiFuBinaryNamedUnaryLanguage, caiFuBinaryCoreSignature,
        Presentation.extend, Palette.extend,
        List.get_eq_getElem, List.getElem_append_right]
    · simpa [label, unary, target, source,
        caiFuBinaryNamedUnaryLanguage,
        Presentation.extend, Palette.extend,
        List.get_eq_getElem, List.getElem_append_left
          right.label.isLt] using right.arityEq
  · intro index bits
    fin_cases index
    · change Fin 2 → Fin 2 at bits
      change (target.get selected).table
          (bits ∘ Fin.cast _) =
        caiFuSymmetricBinaryMatrix x y z (bits 0) (bits 1)
      have hfirst : (target.get selected).arity = 2 := by
        simpa only [hselected] using
          (show binary.arity = 2 by rfl)
      have htable := namedBinarySignature_cast hselected
        hfirst (show binary.arity = 2 by rfl) bits
      simpa [binary, caiFuBinaryCoreSignature,
        Function.comp_def, Fin.cast] using htable
    · change Fin 1 → Fin 2 at bits
      have hbits : bits = ![bits 0] := by
        funext i
        fin_cases i
        rfl
      change (target.get unary).table
          (bits ∘ Fin.cast _) =
        right.scalar * (if bits 0 = 0 then 1 else b)
      have hfirst : (target.get unary).arity = 1 := by
        simpa only [hunary] using right.arityEq
      have htable := namedBinarySignature_cast hunary
        hfirst right.arityEq bits
      calc
        _ = (P.palette.right.get right.label).table
            (bits ∘ Fin.cast right.arityEq) := htable
        _ = right.scalar * (if bits 0 = 0 then 1 else b) := by
          rw [hbits]
          simpa [Function.comp_def, Fin.cast] using
            right.table (bits 0)

/-- A fixed label lookup preserves each literal left incidence row,
so its uniform degree certificate transports unchanged. -/
noncomputable def CSPFixedLabelEmbedding.mapLeftDegreeProgram
    (P : Presentation 2)
    {source target : WeightedLanguage P.K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (bound : ℕ) :
    Program
      (CaiFuLeftDegreeSource P source bound)
      (CaiFuLeftDegreeSource P target bound)
      (caiFuLeftDegreeSourceBitEncoding P source bound)
      (caiFuLeftDegreeSourceBitEncoding P target bound) := by
  let erase := Program.eraseSubtype
    (fixedLanguageRawPlanarIncidenceSourceBitEncoding P source)
    (fun input => ∀ row ∈ input.val.2.left,
      row.ports.length ≤ bound)
  let mapped := (embedding.mapPlanarSourceProgram P).comp erase
  exact mapped.certifyOutput (by
    intro input
    have hrun : (mapped.run input).val =
        (embedding.mapCode input.val.val.1, input.val.val.2) := by
      simp [mapped, erase]
    rw [hrun]
    exact input.property)

/-- The left-degree mapping program maps the code along the label embedding and keeps the degree
    data. -/
@[simp] theorem CSPFixedLabelEmbedding.mapLeftDegreeProgram_run_val
    (P : Presentation 2)
    {source target : WeightedLanguage P.K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (bound : ℕ)
    (input : CaiFuLeftDegreeSource P source bound) :
    ((embedding.mapLeftDegreeProgram P bound).run input).val.val =
      (embedding.mapCode input.val.val.1, input.val.val.2) := by
  simp [CSPFixedLabelEmbedding.mapLeftDegreeProgram]

/-- The degree-preserving label lookup is a one-query standard-TM2
reduction with exact, unscaled partition value. -/
noncomputable def CSPFixedLabelEmbedding.leftDegreeStructuredFiniteQuery
    (P : Presentation 2)
    {source target : WeightedLanguage P.K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (bound : ℕ) (answerEncoding : BitEncoding P.K) :
    StructuredFiniteQuery
      (caiFuLeftDegreeSourceBitEncoding P source bound)
      (caiFuLeftDegreeSourceBitEncoding P target bound)
      answerEncoding answerEncoding
      (fun input : CaiFuLeftDegreeSource P source bound =>
        fixedLanguageRawPlanarIncidenceCSPValue P source input.val)
      (fun input : CaiFuLeftDegreeSource P target bound =>
        fixedLanguageRawPlanarIncidenceCSPValue P target input.val) :=
  ({ transformProgram := embedding.mapLeftDegreeProgram P bound
     recoverProgram := projectSecond
       (caiFuLeftDegreeSourceBitEncoding P source bound)
       answerEncoding
     correct := fun input => by
       have hrun :
           ((embedding.mapLeftDegreeProgram P bound).run input).val =
             embedding.mapPlanarSource P input.val := by
         apply Subtype.ext
         exact embedding.mapLeftDegreeProgram_run_val P bound input
       simpa only [projectSecond_run, hrun] using
         embedding.mapPlanarSource_value P input.val } :
    ProgramRecovery
      (caiFuLeftDegreeSourceBitEncoding P source bound)
      (caiFuLeftDegreeSourceBitEncoding P target bound)
      answerEncoding answerEncoding
      (fun input : CaiFuLeftDegreeSource P source bound =>
        fixedLanguageRawPlanarIncidenceCSPValue P source input.val)
      (fun input : CaiFuLeftDegreeSource P target bound =>
        fixedLanguageRawPlanarIncidenceCSPValue P target input.val)).toStructuredFiniteQuery 0

/-- Forget the strong `≤ bound` certificate after a label lookup,
retaining the same bytes and the same CSP value for the fixed-copy
compiler's weaker `< bound + 2` source type. -/
@[simp] theorem caiFuLeftDegreeToFixedDegreeProgram_run_val
    (P : Presentation 2) (bound : ℕ)
    (input : CaiFuLeftDegreeSource P
      (languageOfList P.palette.right) bound) :
    ((caiFuLeftDegreeToFixedDegreeProgram P bound).run input).val =
      input.val := rfl

/-- The finite-query reduction from the left-degree-bounded source to the fixed-degree source. -/
noncomputable def caiFuLeftDegreeToFixedDegreeFiniteQuery
    (P : Presentation 2) (bound : ℕ)
    (answerEncoding : BitEncoding P.K) :
    StructuredFiniteQuery
      (caiFuLeftDegreeSourceBitEncoding P
        (languageOfList P.palette.right) bound)
      (caiFuFixedDegreeIncidenceSourceBitEncoding P bound)
      answerEncoding answerEncoding
      (fun input : CaiFuLeftDegreeSource P
          (languageOfList P.palette.right) bound =>
        fixedLanguageRawPlanarIncidenceCSPValue P
          (languageOfList P.palette.right) input.val)
      (fun input : CaiFuFixedDegreeIncidenceSource P bound =>
        fixedLanguageRawPlanarIncidenceCSPValue P
          (languageOfList P.palette.right) input.val) :=
  ({ transformProgram := caiFuLeftDegreeToFixedDegreeProgram P bound
     recoverProgram := projectSecond
       (caiFuLeftDegreeSourceBitEncoding P
         (languageOfList P.palette.right) bound)
       answerEncoding
     correct := fun input => by
       simp only [projectSecond_run,
         caiFuLeftDegreeToFixedDegreeProgram_run_val] } :
    ProgramRecovery
      (caiFuLeftDegreeSourceBitEncoding P
        (languageOfList P.palette.right) bound)
      (caiFuFixedDegreeIncidenceSourceBitEncoding P bound)
      answerEncoding answerEncoding
      (fun input : CaiFuLeftDegreeSource P
          (languageOfList P.palette.right) bound =>
        fixedLanguageRawPlanarIncidenceCSPValue P
          (languageOfList P.palette.right) input.val)
      (fun input : CaiFuFixedDegreeIncidenceSource P bound =>
        fixedLanguageRawPlanarIncidenceCSPValue P
          (languageOfList P.palette.right) input.val)).toStructuredFiniteQuery 0

/-- The temporary binary and unary labels enter the full original
right list plus the adjoined binary, with degree sixteen unchanged. -/
noncomputable def caiFuBinaryNamedFullRightDegree16FiniteQuery
    (P : Presentation 2) (x y z b : P.K)
    (right : CaiFuNamedRightProjectiveUnary P b) :
    StructuredFiniteQuery
      (caiFuLeftDegreeSourceBitEncoding
        (P.extend []
          [caiFuBinaryCoreSignature
            (fun bits : Fin 2 → Fin 2 =>
              caiFuSymmetricBinaryMatrix x y z (bits 0) (bits 1))])
        (caiFuBinaryNamedUnaryLanguage x y z right.scalar b) 16)
      (caiFuLeftDegreeSourceBitEncoding
        (P.extend []
          [caiFuBinaryCoreSignature
            (fun bits : Fin 2 → Fin 2 =>
              caiFuSymmetricBinaryMatrix x y z (bits 0) (bits 1))])
        (languageOfList
          (P.extend []
            [caiFuBinaryCoreSignature
              (fun bits : Fin 2 → Fin 2 =>
                caiFuSymmetricBinaryMatrix x y z (bits 0) (bits 1))]).palette.right)
        16)
      (valueBitEncoding P) (valueBitEncoding P)
      (fun input => fixedLanguageRawPlanarIncidenceCSPValue
        (P.extend []
          [caiFuBinaryCoreSignature
            (fun bits : Fin 2 → Fin 2 =>
              caiFuSymmetricBinaryMatrix x y z (bits 0) (bits 1))])
        (caiFuBinaryNamedUnaryLanguage x y z right.scalar b) input.val)
      (fun input => fixedLanguageRawPlanarIncidenceCSPValue
        (P.extend []
          [caiFuBinaryCoreSignature
            (fun bits : Fin 2 → Fin 2 =>
              caiFuSymmetricBinaryMatrix x y z (bits 0) (bits 1))])
        (languageOfList
          (P.extend []
            [caiFuBinaryCoreSignature
              (fun bits : Fin 2 → Fin 2 =>
                caiFuSymmetricBinaryMatrix x y z (bits 0) (bits 1))]).palette.right)
        input.val) :=
  (caiFuBinaryNamedFullRightEmbedding P x y z b right
    ).leftDegreeStructuredFiniteQuery
      (P.extend []
        [caiFuBinaryCoreSignature
          (fun bits : Fin 2 → Fin 2 =>
            caiFuSymmetricBinaryMatrix x y z (bits 0) (bits 1))])
      16 (valueBitEncoding P)

/-- The exact extended host used by the bounded degree binary leaf. -/
abbrev caiFuBinaryNamedFullRightPresentation
    (P : Presentation 2) (x y z : P.K) : Presentation 2 :=
  P.extend []
    [caiFuBinaryCoreSignature
      (fun bits : Fin 2 → Fin 2 =>
        caiFuSymmetricBinaryMatrix x y z (bits 0) (bits 1))]

/-- One literal projective unary and one scaled actual binary boundary
give a paid degree-sixteen query into the bounded-copy public Holant
problem. Every original right row retains its original label. -/
noncomputable def caiFuBinaryNamedFullRightActualFiniteQuery
    (P : Presentation 2) (x y z b : P.K)
    (right : CaiFuNamedRightProjectiveUnary P b)
    (coreScalar : P.K) (hcore : coreScalar ≠ 0)
    (hactual :
      (fun ports : Fin 2 → Fin 2 =>
        coreScalar * caiFuSymmetricBinaryMatrix x y z
          (ports 0) (ports 1)) ∈
      actualBoundaryValues
        (caiFuBoundedCopyPresentation P 16).palette
        2 (fun _ => false)) :
    StructuredFiniteQuery
      (caiFuLeftDegreeSourceBitEncoding
        (caiFuBinaryNamedFullRightPresentation P x y z)
        (caiFuBinaryNamedUnaryLanguage x y z right.scalar b) 16)
      (planeInputBitEncoding (caiFuBoundedCopyPresentation P 16))
      (valueBitEncoding P) (valueBitEncoding P)
      (fun input => fixedLanguageRawPlanarIncidenceCSPValue
        (caiFuBinaryNamedFullRightPresentation P x y z)
        (caiFuBinaryNamedUnaryLanguage x y z right.scalar b)
        input.val)
      (planarHolantTarget (caiFuBoundedCopyPresentation P 16)) := by
  let Q := caiFuBinaryNamedFullRightPresentation P x y z
  let first :=
    caiFuBinaryNamedFullRightDegree16FiniteQuery P x y z b right
  let second := caiFuLeftDegreeToFixedDegreeFiniteQuery Q 16
    (valueBitEncoding P)
  let third := caiFuBoundedActualBinaryFiniteQuery P 16
    (caiFuSymmetricBinaryMatrix x y z) coreScalar hcore hactual
  exact third.comp (second.comp first)

/-- Recover the dressed binary value from the degree-sixteen leaf
printer, including the projective factor per original binary row. -/
noncomputable def caiFuBinaryNamedPowerDegree16RecoveryProgram
    (P : Presentation 2) (x y z scalar b : P.K) (k : Fin 3) :
    Program
      (CaiFuLeftDegreeSource P
        (matrixLanguage (caiFuBinaryDressedMatrix x y z b k)) 4 × P.K)
      P.K
      (prodBitEncoding
        (caiFuLeftDegreeSourceBitEncoding P
          (matrixLanguage (caiFuBinaryDressedMatrix x y z b k)) 4)
        (valueBitEncoding P))
      (valueBitEncoding P) := by
  let sourceEncoding := caiFuLeftDegreeSourceBitEncoding P
    (matrixLanguage (caiFuBinaryDressedMatrix x y z b k)) 4
  let source := projectFirst sourceEncoding (valueBitEncoding P)
  let answer := projectSecond sourceEncoding (valueBitEncoding P)
  let erase := Program.eraseSubtype
    (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
      (matrixLanguage (caiFuBinaryDressedMatrix x y z b k)))
    (fun input => ∀ row ∈ input.val.2.left,
      row.ports.length ≤ 4)
  let adapters := presentation_value_encoding_adapters P
  let pair := (erase.comp source).fanout
    (adapters.toCoordinatesProgram.comp answer)
  exact adapters.toStatementProgram.comp
    ((caiFuBinaryNamedPowerRecoveryProgram P
      x y z scalar b k).comp pair)

/-- The recovery program multiplies the answer by `(scalar ^ (2 * k))⁻¹` to the number of
    constraints. -/
@[simp] theorem caiFuBinaryNamedPowerDegree16RecoveryProgram_run
    (P : Presentation 2) (x y z scalar b : P.K) (k : Fin 3)
    (input : CaiFuLeftDegreeSource P
      (matrixLanguage (caiFuBinaryDressedMatrix x y z b k)) 4)
    (answer : P.K) :
    (caiFuBinaryNamedPowerDegree16RecoveryProgram
      P x y z scalar b k).run (input, answer) =
      ((scalar ^ (2 * k.val))⁻¹) ^ input.val.val.1.constraints.length *
        answer := by
  simp only [caiFuBinaryNamedPowerDegree16RecoveryProgram,
    Program.comp_run, Program.fanout_run,
    projectSecond_run,
    caiFuBinaryNamedPowerRecoveryProgram_run,
    ValueEncodingAdapters.toCoordinatesProgram,
    ValueEncodingAdapters.toStatementProgram,
    id_eq]
  rfl

/-- The paid degree-four to degree-sixteen source printer, with its
exact scalar correction and statement-value encoding. -/
noncomputable def caiFuBinaryNamedPowerDegree16FiniteQuery
    (P : Presentation 2) (x y z scalar b : P.K)
    (hscalar : scalar ≠ 0) (k : Fin 3) :
    StructuredFiniteQuery
      (caiFuLeftDegreeSourceBitEncoding P
        (matrixLanguage (caiFuBinaryDressedMatrix x y z b k)) 4)
      (caiFuLeftDegreeSourceBitEncoding P
        (caiFuBinaryNamedUnaryLanguage x y z scalar b) 16)
      (valueBitEncoding P) (valueBitEncoding P)
      (fun input => fixedLanguageRawPlanarIncidenceCSPValue P
        (matrixLanguage (caiFuBinaryDressedMatrix x y z b k))
        input.val)
      (fun input => fixedLanguageRawPlanarIncidenceCSPValue P
        (caiFuBinaryNamedUnaryLanguage x y z scalar b)
        input.val) :=
  ({ transformProgram :=
       caiFuBinaryNamedPowerDegree16Program P x y z scalar b k
     recoverProgram :=
       caiFuBinaryNamedPowerDegree16RecoveryProgram
         P x y z scalar b k
     correct := fun input => by
       rw [caiFuBinaryNamedPowerDegree16RecoveryProgram_run]
       have hrun := caiFuBinaryNamedPowerDegree16Program_run_val
         P x y z scalar b k input
       have hvalue := caiFuBinaryNamedPowerPlanarSourceProgram_value
         P x y z scalar b k input.val
       rw [← hrun] at hvalue
       rw [hvalue]
       have hnonzero : scalar ^ (2 * k.val) ≠ 0 :=
         pow_ne_zero _ hscalar
       rw [show scalar ^ (2 * k.val * input.val.val.1.constraints.length) =
           (scalar ^ (2 * k.val)) ^ input.val.val.1.constraints.length from by
         rw [pow_mul]]
       rw [← mul_assoc, ← mul_pow]
       simp [hnonzero] } :
    ProgramRecovery
      (caiFuLeftDegreeSourceBitEncoding P
        (matrixLanguage (caiFuBinaryDressedMatrix x y z b k)) 4)
      (caiFuLeftDegreeSourceBitEncoding P
        (caiFuBinaryNamedUnaryLanguage x y z scalar b) 16)
      (valueBitEncoding P) (valueBitEncoding P)
      (fun input => fixedLanguageRawPlanarIncidenceCSPValue P
        (matrixLanguage (caiFuBinaryDressedMatrix x y z b k))
        input.val)
      (fun input => fixedLanguageRawPlanarIncidenceCSPValue P
        (caiFuBinaryNamedUnaryLanguage x y z scalar b)
        input.val)).toStructuredFiniteQuery 0

/-- Complete paid path from a degree-four dressed binary source to
the bounded-copy public Holant: literal unary leaves, named-right
label lookup, fixed-copy printing, and actual binary substitution. -/
noncomputable def caiFuBinaryDressedBoundedActualFiniteQuery
    (P : Presentation 2) (x y z b : P.K)
    (right : CaiFuNamedRightProjectiveUnary P b)
    (power : Fin 3)
    (coreScalar : P.K) (hcore : coreScalar ≠ 0)
    (hactual :
      (fun ports : Fin 2 → Fin 2 =>
        coreScalar * caiFuSymmetricBinaryMatrix x y z
          (ports 0) (ports 1)) ∈
      actualBoundaryValues
        (caiFuBoundedCopyPresentation P 16).palette
        2 (fun _ => false)) :
    StructuredFiniteQuery
      (caiFuLeftDegreeSourceBitEncoding
        (caiFuBinaryNamedFullRightPresentation P x y z)
        (matrixLanguage
          (caiFuBinaryDressedMatrix x y z b power)) 4)
      (planeInputBitEncoding (caiFuBoundedCopyPresentation P 16))
      (valueBitEncoding P) (valueBitEncoding P)
      (fun input => fixedLanguageRawPlanarIncidenceCSPValue
        (caiFuBinaryNamedFullRightPresentation P x y z)
        (matrixLanguage
          (caiFuBinaryDressedMatrix x y z b power))
        input.val)
      (planarHolantTarget (caiFuBoundedCopyPresentation P 16)) := by
  let Q := caiFuBinaryNamedFullRightPresentation P x y z
  let first := caiFuBinaryNamedPowerDegree16FiniteQuery
    Q x y z right.scalar b right.scalar_ne_zero power
  let second := caiFuBinaryNamedFullRightActualFiniteQuery
    P x y z b right coreScalar hcore hactual
  exact second.comp first

end SymPlGH.Bridge
