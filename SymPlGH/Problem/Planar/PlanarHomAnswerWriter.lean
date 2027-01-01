module

public import SymPlGH.Problem.Planar.PlanarHomMixedFPTransfer
public import SymPlGH.Bridge.PlanarHomFieldAnswerRecode

/-!
# Polynomial-time exact answer recoding for GH

The GH and all-even statements use identical rational-coordinate value
words. An empty all-even palette carries the GH fixed field and coordinates
to the physical PlanarHom-to-statement value converter.
-/

@[expose] public section

namespace PlanarCounting.Statement

/-- An exact field presentation as a value codec presentation with no colours. -/
def ExactFieldPresentation.toValueCodecPresentation
    (F : ExactFieldPresentation) :
    SymPlGH.Statement.Presentation 0 where
  K := F.K
  field := F.field
  algebra := F.algebra
  dimension := F.dimension
  coordinates := F.coordinates
  intoQbar := F.intoQbar
  palette := ⟨[], []⟩

/-- The value encoding of the codec presentation is the statement encoding of the value. -/
theorem ExactFieldPresentation.toValueCodecPresentation_encodeValue
    (F : ExactFieldPresentation) (x : F.K) :
    SymPlGH.Statement.encodeValue
      F.toValueCodecPresentation x = encodeValue F x := by
  rfl

/-- A standard TM2 converts PlanarHom's fixed-basis binary field answer
to the exact GH challenge answer word in polynomial time. -/
theorem ExactFieldPresentation.planar_hom_answer_writer
    (F : ExactFieldPresentation) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (PlanarHom.Complexity.numberFieldEncoding
        F.planarHomBasis).encode
      (encodeValue F)
      (id : F.K → F.K)) := by
  obtain ⟨machine⟩ :=
    SymPlGH.Bridge.PlanarHomFieldAnswerRecode.source_to_statement_value_polytime
      F.planarHomBasis F.toValueCodecPresentation LinearMap.id
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro x
  have hword : SymPlGH.Statement.encodeValue
      F.toValueCodecPresentation
        ((LinearMap.id : F.K →ₗ[ℚ] F.K) x) = encodeValue F x := by
    simpa only [LinearMap.id_apply] using
      F.toValueCodecPresentation_encodeValue x
  simp only [id_eq]
  rw [← hword]
  exact machine.outputsFun x

end PlanarCounting.Statement

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

end SymPlGH.GHStatement
