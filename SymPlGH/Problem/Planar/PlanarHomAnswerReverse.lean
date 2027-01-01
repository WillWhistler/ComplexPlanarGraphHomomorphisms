module

public import SymPlGH.Problem.Planar.PlanarHomAnswerWriter
public import SymPlGH.Bridge.PlanarHomFieldAnswerReverse

/-!
# Public GH answers in the PlanarHom field word

The public value word is a bracketed list of rational coordinates. The
checked challenge-coordinate scanner and fixed-basis assembler convert it
to PlanarHom's binary exact-field word in polynomial time.
-/

@[expose] public section

namespace PlanarCounting.Statement

open PlanarHom.Complexity

/-- A standard TM2 converts the public GH answer word to the fixed-basis
binary answer word used by PlanarHom's promised oracle. -/
theorem ExactFieldPresentation.planar_hom_answer_reader
    (F : ExactFieldPresentation) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodeValue F)
      (numberFieldEncoding F.planarHomBasis).encode
      (id : F.K → F.K)) := by
  cases F with
  | mk K dim coords emb =>
      rename_i fld alg
      let F : ExactFieldPresentation :=
        { K := K
          field := fld
          algebra := alg
          dimension := dim
          coordinates := coords
          intoQbar := emb }
      have hfirst := SymPlGH.Bridge.statement_value_to_coordinates_polytime
        F.toValueCodecPresentation
      have hsecond :=
        SymPlGH.Bridge.PlanarHomFieldAnswerReverse.presentation_to_source_basis_fp
          F.toValueCodecPresentation
          F.planarHomBasis (LinearMap.id : F.K →ₗ[ℚ] F.K)
      have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
        hfirst hsecond
      obtain ⟨machine⟩ := h
      refine ⟨{
        tm := machine.tm
        inputAlphabet := machine.inputAlphabet
        outputAlphabet := machine.outputAlphabet
        time := machine.time
        outputsFun := ?_
      }⟩
      intro x
      have hx := machine.outputsFun x
      rw [F.toValueCodecPresentation_encodeValue] at hx
      dsimp [F] at hx
      change Turing.TM2OutputsInTime machine.tm
        (List.map machine.inputAlphabet.symm
          (encodeValue F x))
        (some (List.map machine.outputAlphabet.symm
          ((numberFieldEncoding F.planarHomBasis).encode
            ((LinearMap.id : K →ₗ[ℚ] K) x))))
        (machine.time.eval (encodeValue F x).length) at hx
      rw [show (LinearMap.id : K →ₗ[ℚ] K) x = x by rfl] at hx
      simpa [F] using hx

end PlanarCounting.Statement
