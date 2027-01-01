module

public import PlanarHom.LocalProgramBridge
public import PlanarHom.ArithmeticCircuitPrimitives
public import SymPlGH.Complexity.Structured.IntegerArithmetic
public import SymPlGH.Complexity.Structured.Product
public import SymPlGH.Complexity.Structured.RawRational
public import SymPlGH.Complexity.Structured.FiniteRationalVector
public import SymPlGH.Statement.FieldArithmeticProgram
public import PlanarHom.FixedFieldEncodingTransport
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
/-!
# Challenge answers in the source field codec

The fixed local rational-coordinate encoding is converted into the source
number-field basis by standard polynomial-time TM2 machines.
-/

@[expose] public section

namespace SymPlGH.Bridge.PlanarHomFieldAnswerReverse

open PlanarHom.Complexity
open SymPlGH
open SymPlGH.Complexity.Structured

/-- Recode a constructor-tagged local integer as the source framed pair. -/
theorem local_integer_to_source_fp :
    FP (BitEncoding.ofLocal intBitEncoding) BitEncoding.int id := by
  let tag := integerTagPayload
  let sign := (projectFirst boolBitEncoding natBitEncoding).comp tag
  let payload := (projectSecond boolBitEncoding natBitEncoding).comp tag
  have hsign : FP (BitEncoding.ofLocal intBitEncoding) BitEncoding.bool
      (fun z => (SymPlGH.Complexity.TM2IntegerTag.tagPayload z).1) := by
    have h := FP.ofLocalProgram sign
    exact h.transportOutput (by intro _; rfl)
  have hpayload : FP (BitEncoding.ofLocal intBitEncoding) BitEncoding.nat
      (fun z => (SymPlGH.Complexity.TM2IntegerTag.tagPayload z).2) := by
    have h := FP.ofLocalProgram payload
    exact h.transportOutput (by intro _; rfl)
  have hpair : FP (BitEncoding.ofLocal intBitEncoding)
      (BitEncoding.bool.prod BitEncoding.nat)
      SymPlGH.Complexity.TM2IntegerTag.tagPayload := by
    exact (hsign.pair hpayload).congr (by intro z; rfl)
  have h := hpair.transportOutput (ec := BitEncoding.int) (g := id)
    (by intro z; cases z <;> rfl)
  simpa only [id_eq] using h

/-- Recode a reduced local rational as the source numerator-denominator pair. -/
theorem local_rational_to_source_fp :
    FP (BitEncoding.ofLocal ratBitEncoding) BitEncoding.rat id := by
  let numerator :=
    (projectFirst intBitEncoding natBitEncoding).comp rationalPartsProgram
  let denominator :=
    (projectSecond intBitEncoding natBitEncoding).comp rationalPartsProgram
  have hnumerator : FP (BitEncoding.ofLocal ratBitEncoding) BitEncoding.int Rat.num := by
    have h := (FP.ofLocalProgram numerator).comp local_integer_to_source_fp
    exact h.congr (by intro q; rfl)
  have hdenominator : FP (BitEncoding.ofLocal ratBitEncoding) BitEncoding.nat Rat.den := by
    have h := FP.ofLocalProgram denominator
    have h' := h.transportOutput (ec := BitEncoding.nat) (by intro _; rfl)
    exact h'.congr (by intro q; rfl)
  have hpair : FP (BitEncoding.ofLocal ratBitEncoding)
      (BitEncoding.int.prod BitEncoding.nat)
      (fun q : ℚ => (q.num, q.den)) :=
    hnumerator.pair hdenominator
  have h := hpair.transportOutput (ec := BitEncoding.rat) (g := id)
    (by intro q; rfl)
  simpa only [id_eq] using h

/-- A fixed rational-linear map is compiled from challenge coordinate bits to
a source number-field basis. -/
theorem presentation_to_source_basis_fp
    {K : Type} [Field K] [Algebra ℚ K]
    {n d : ℕ} (P : SymPlGH.Statement.Presentation d)
    (basis : Module.Basis (Fin n) ℚ K)
    (f : P.K →ₗ[ℚ] K) :
    FP (BitEncoding.ofLocal P.bitEncoding)
      (numberFieldEncoding basis) f := by
  let presentationBasis : Module.Basis (Fin P.dimension) ℚ P.K :=
    Module.Basis.ofEquivFun P.coordinates
  have hb : presentationBasis.equivFun = P.coordinates := by
    simp [presentationBasis, Module.Basis.equivFun_ofEquivFun]
  have hview : FP (BitEncoding.ofLocal P.bitEncoding)
      (BitEncoding.ofLocal (rationalVectorEncoding P.dimension))
      P.coordinates :=
    fp_code_view _ _ P.coordinates (by intro _; rfl)
  have hcoordinate (i : Fin P.dimension) :
      FP (BitEncoding.ofLocal P.bitEncoding) BitEncoding.rat
        (fun x : P.K => presentationBasis.equivFun x i) := by
    have hget := FP.ofLocalProgram (rationalVectorGet P.dimension i)
    have h := (hview.comp hget).comp local_rational_to_source_fp
    apply h.congr
    intro x
    simp only [Function.comp_apply, hb]
    rfl
  have hassemble : FP (BitEncoding.ofLocal P.bitEncoding)
      (numberFieldEncoding presentationBasis) id :=
    PlanarHom.FixedFieldArithmetic.fp_of_coordinates
      presentationBasis (BitEncoding.ofLocal P.bitEncoding) id hcoordinate
  have hlinear : FP (numberFieldEncoding presentationBasis)
      (numberFieldEncoding basis) f :=
    PlanarHom.FixedFieldEncodingTransport.fp_linearMap presentationBasis basis f
  simpa only [Function.comp_id] using hassemble.comp hlinear

/-- The literal Boolean challenge value word is converted to the source field
answer word by a polynomial-time standard TM2. -/
theorem challenge_answer_to_source_polytime
    {K : Type} [Field K] [Algebra ℚ K]
    {n d : ℕ} (P : SymPlGH.Statement.Presentation d)
    (basis : Module.Basis (Fin n) ℚ K)
    (f : P.K →ₗ[ℚ] K) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (SymPlGH.Bridge.valueBitEncoding P).encode
      (numberFieldEncoding basis).encode f) := by
  have hfirst : FP
      (BitEncoding.ofLocal (SymPlGH.Bridge.valueBitEncoding P))
      (BitEncoding.ofLocal P.bitEncoding) id := by
    change Nonempty (Turing.TM2ComputableInPolyTime
      (SymPlGH.Bridge.valueBitEncoding P).encode P.bitEncoding.encode id)
    exact SymPlGH.Bridge.bitized_value_to_coordinates_polytime P
  have h := hfirst.comp (presentation_to_source_basis_fp P basis f)
  simpa [FP, BitEncoding.ofLocal, BitEncoding.toFinEncoding,
    Function.comp_id] using h

end SymPlGH.Bridge.PlanarHomFieldAnswerReverse
