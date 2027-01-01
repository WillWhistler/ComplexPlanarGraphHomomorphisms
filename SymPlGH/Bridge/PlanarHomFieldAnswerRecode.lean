module

public import PlanarHom.FixedFieldEncodingTransport
public import PlanarHom.LocalRationalRecode
public import PlanarHom.LocalProgramBridge
public import SymPlGH.Complexity.Structured.FixedRationalCircuit
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine

/-!
# Exact output conversion from a source field basis

A fixed rational-linear map between the source field and a challenge
presentation is compiled to the challenge's rational-coordinate output.
-/

@[expose] public section

namespace SymPlGH.Bridge.PlanarHomFieldAnswerRecode

open PlanarHom.Complexity
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

variable {K : Type} [Field K] [Algebra ℚ K]
variable {n d : ℕ}

/-- Convert a source number-field value to any fixed local presentation through
a supplied rational-linear map. -/
theorem source_to_presentation_bits
    (basis : Module.Basis (Fin n) ℚ K)
    (P : Presentation d) (f : K →ₗ[ℚ] P.K) :
    FP (numberFieldEncoding basis)
      (BitEncoding.ofLocal P.bitEncoding) f := by
  let targetBasis : Module.Basis (Fin P.dimension) ℚ P.K :=
    Module.Basis.ofEquivFun P.coordinates
  have hcoords : targetBasis.equivFun = P.coordinates := by
    simp [targetBasis, Module.Basis.equivFun_ofEquivFun]
  have hmap : FP (numberFieldEncoding basis)
      (numberFieldEncoding targetBasis) f :=
    PlanarHom.FixedFieldEncodingTransport.fp_linearMap basis targetBasis f
  have hcoordinate (i : Fin P.dimension) :
      FP (numberFieldEncoding targetBasis)
        (BitEncoding.ofLocal ratBitEncoding)
        (fun x : P.K => P.coordinates x i) := by
    have h := (PlanarHom.FixedFieldArithmetic.fp_coordinate targetBasis i).comp
      PlanarHom.LocalRationalRecode.fp_recode
    simpa only [hcoords, Function.id_comp] using h
  let programs : Fin P.dimension →
      Program P.K ℚ (numberFieldEncoding targetBasis).toFinEncoding
        ratBitEncoding :=
    fun i => (hcoordinate i).toLocalProgram ratBitEncoding (by intro _; rfl)
  let vector := vectorFixedRationalPrograms
    (numberFieldEncoding targetBasis).toFinEncoding P.dimension programs
  have hvector : FP (numberFieldEncoding targetBasis)
      (BitEncoding.ofLocal (rationalVectorEncoding P.dimension))
      P.coordinates := by
    have h := FP.ofLocalProgram vector
    have h' : FP (numberFieldEncoding targetBasis)
        (BitEncoding.ofLocal (rationalVectorEncoding P.dimension))
        vector.run := by
      simpa only [BitEncoding.ofLocal, BitEncoding.toFinEncoding,
        Function.comp_id] using
        (FP.transportInput id (by intro _; rfl) h)
    apply h'.congr
    intro x
    funext i
    simp only [vector, vectorFixedRationalPrograms_run, programs]
    rfl
  have hlocal : FP (numberFieldEncoding targetBasis)
      (BitEncoding.ofLocal P.bitEncoding) id := by
    apply hvector.transportOutput
    intro x
    rfl
  exact hmap.comp hlocal

/-- The source's field word is converted to the literal value encoding used in
the challenge statement by a polynomial-time standard TM2. -/
theorem source_to_statement_value_polytime
    (basis : Module.Basis (Fin n) ℚ K)
    (P : Presentation d) (f : K →ₗ[ℚ] P.K) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (numberFieldEncoding basis).encode (encodeValue P) f) := by
  have hbits : Nonempty (Turing.TM2ComputableInPolyTime
      (numberFieldEncoding basis).encode P.bitEncoding.encode f) := by
    simpa [FP, BitEncoding.ofLocal, BitEncoding.toFinEncoding] using
      source_to_presentation_bits basis P f
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hbits (coordinates_to_statement_value_polytime P)
  simpa only [Function.comp_def, id_eq] using h

end SymPlGH.Bridge.PlanarHomFieldAnswerRecode
