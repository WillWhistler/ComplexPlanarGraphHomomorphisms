module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricBinaryLeafUnaryValue

/-! # Exact result of the paid three-power binary leaf printer -/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Complexity.Structured
open scoped Classical BigOperators

/-- The selected power printer has the exact numeric two-pass rewrite. -/
theorem caiFuBinaryNamedPowerPlanarSourceProgram_run_numeric
    (P : Presentation 2) (x y z scalar b : P.K)
    (k : Fin 3)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (matrixLanguage (caiFuBinaryDressedMatrix x y z b k))) :
    ((caiFuBinaryNamedPowerPlanarSourceProgram
      P x y z scalar b k).run input).val.1 =
      if k.val = 0 then
        caiFuBinarySelectedUnaryRawStep 1 1 input.val.1
      else if k.val = 1 then
        caiFuBinarySelectedUnaryRawStep 0 1 input.val.1
      else
        caiFuBinarySelectedUnaryRawStep 1 1
          (caiFuBinarySelectedUnaryRawStep 0 1 input.val.1) := by
  cases k using Fin.cases with
  | zero =>
      simp [caiFuBinaryNamedPowerPlanarSourceProgram,
        Fin.cases_zero,
        caiFuBinarySelectedLeafPlanarSourceProgram_run_val]
  | succ j =>
      cases j using Fin.cases with
      | zero =>
          change ((caiFuBinarySelectedLeafPlanarSourceProgram P
            (matrixLanguage (caiFuBinaryDressedMatrix x y z b 1))
            (caiFuBinaryNamedUnaryLanguage x y z scalar b)
            0 1 (fun source =>
              caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
                (caiFuBinaryDressedMatrix x y z b 1)
                x y z scalar b source.val.1 0 source.property.wellFormed)).run
                  input).val.1 = _
          simp [caiFuBinarySelectedLeafPlanarSourceProgram_run_val]
      | succ jj =>
          cases jj using Fin.cases with
          | zero =>
              change (((caiFuBinarySelectedLeafPlanarSourceProgram P
                (caiFuBinaryNamedUnaryLanguage x y z (scalar ^ 2) (b ^ 2))
                (caiFuBinaryNamedUnaryLanguage x y z scalar b)
                1 1 (caiFuBinaryNamedUnary_step_wellFormed
                  P x y z (scalar ^ 2) (b ^ 2) scalar b 1)).comp
                (caiFuBinarySelectedLeafPlanarSourceProgram P
                  (matrixLanguage (caiFuBinaryDressedMatrix x y z b 2))
                  (caiFuBinaryNamedUnaryLanguage x y z (scalar ^ 2) (b ^ 2))
                  0 1 (fun source =>
                    caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
                      (caiFuBinaryDressedMatrix x y z b 2)
                      x y z (scalar ^ 2) (b ^ 2)
                      source.val.1 0 source.property.wellFormed))).run
                  input).val.1 = _
              simp [caiFuBinarySelectedLeafPlanarSourceProgram_run_val,
                Program.comp_run]
          | succ jjj =>
              exact Fin.elim0 jjj

/-- The actual source-paid output, with its certified physical word,
has the exact scalar correction of `2k` named unary leaves per binary
row. -/
theorem caiFuBinaryNamedPowerPlanarSourceProgram_value
    (P : Presentation 2) (x y z scalar b : P.K)
    (k : Fin 3)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (matrixLanguage (caiFuBinaryDressedMatrix x y z b k))) :
    fixedLanguageRawPlanarIncidenceCSPValue P
      (caiFuBinaryNamedUnaryLanguage x y z scalar b)
      ((caiFuBinaryNamedPowerPlanarSourceProgram
        P x y z scalar b k).run input) =
    scalar ^ (2 * k.val * input.val.1.constraints.length) *
      fixedLanguageRawPlanarIncidenceCSPValue P
        (matrixLanguage (caiFuBinaryDressedMatrix x y z b k)) input := by
  cases k using Fin.cases with
  | zero =>
      let output :=
        (caiFuBinaryNamedPowerPlanarSourceProgram
          P x y z scalar b 0).run input
      have hcode : output.val.1 =
          caiFuBinarySelectedUnaryRawStep 1 1 input.val.1 := by
        simpa [output] using
          caiFuBinaryNamedPowerPlanarSourceProgram_run_numeric
            P x y z scalar b 0 input
      change (output.val.1.denoteWeighted
        (caiFuBinaryNamedUnaryLanguage x y z scalar b)
        output.property.wellFormed).partitionFunction = _
      rw [caiFuBinaryRawPartition_congr P
        (caiFuBinaryNamedUnaryLanguage x y z scalar b)
        output.val.1 (caiFuBinarySelectedUnaryRawStep 1 1 input.val.1)
        output.property.wellFormed
        (caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
          (caiFuBinaryDressedMatrix x y z b 0)
          x y z scalar b input.val.1 1 input.property.wellFormed) hcode]
      simp only [Fin.val_zero, mul_zero, zero_mul, pow_zero, one_mul,
        fixedLanguageRawPlanarIncidenceCSPValue]
      change ((caiFuBinarySelectedUnaryRawStep 1 1 input.val.1).denoteWeighted
        (caiFuBinaryNamedUnaryLanguage x y z scalar b)
        (caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
          (caiFuBinaryDressedMatrix x y z b 0)
          x y z scalar b input.val.1 1 input.property.wellFormed)).partitionFunction =
        (input.val.1.denoteWeighted
          (matrixLanguage (caiFuBinaryDressedMatrix x y z b 0))
          input.property.wellFormed).partitionFunction
      exact caiFuBinaryNamedPower_zero_value
        P x y z scalar b input
  | succ j =>
      cases j using Fin.cases with
      | zero =>
          let output :=
            (caiFuBinaryNamedPowerPlanarSourceProgram
              P x y z scalar b 1).run input
          have hcode : output.val.1 =
              caiFuBinarySelectedUnaryRawStep 0 1 input.val.1 := by
            simpa [output] using
              caiFuBinaryNamedPowerPlanarSourceProgram_run_numeric
                P x y z scalar b 1 input
          change (output.val.1.denoteWeighted
            (caiFuBinaryNamedUnaryLanguage x y z scalar b)
            output.property.wellFormed).partitionFunction = _
          rw [caiFuBinaryRawPartition_congr P
            (caiFuBinaryNamedUnaryLanguage x y z scalar b)
            output.val.1 (caiFuBinarySelectedUnaryRawStep 0 1 input.val.1)
            output.property.wellFormed
            (caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
              (caiFuBinaryDressedMatrix x y z b 1)
              x y z scalar b input.val.1 0 input.property.wellFormed) hcode]
          change ((caiFuBinarySelectedUnaryRawStep 0 1 input.val.1).denoteWeighted
            (caiFuBinaryNamedUnaryLanguage x y z scalar b)
            (caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
              (caiFuBinaryDressedMatrix x y z b 1)
              x y z scalar b input.val.1 0 input.property.wellFormed)).partitionFunction =
            scalar ^ (2 * input.val.1.constraints.length) *
            (input.val.1.denoteWeighted
              (matrixLanguage (caiFuBinaryDressedMatrix x y z b 1))
              input.property.wellFormed).partitionFunction
          exact caiFuBinaryNamedPower_one_value
            P x y z scalar b input
      | succ jj =>
          cases jj using Fin.cases with
          | zero =>
              let virtual := caiFuBinaryNamedUnaryLanguage
                x y z (scalar ^ 2) (b ^ 2)
              let first :=
                (caiFuBinarySelectedLeafPlanarSourceProgram P
                  (matrixLanguage (caiFuBinaryDressedMatrix x y z b 2)) virtual
                  0 1 (fun source =>
                    caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
                      (caiFuBinaryDressedMatrix x y z b 2)
                      x y z (scalar ^ 2) (b ^ 2)
                      source.val.1 0 source.property.wellFormed)).run input
              let output :=
                (caiFuBinaryNamedPowerPlanarSourceProgram
                  P x y z scalar b 2).run input
              have hfirstCode : first.val.1 =
                  caiFuBinarySelectedUnaryRawStep 0 1 input.val.1 := by
                exact congrArg Prod.fst
                  (caiFuBinarySelectedLeafPlanarSourceProgram_run_val
                    P (matrixLanguage (caiFuBinaryDressedMatrix x y z b 2))
                    virtual 0 1 (fun source =>
                      caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
                        (caiFuBinaryDressedMatrix x y z b 2)
                        x y z (scalar ^ 2) (b ^ 2)
                        source.val.1 0 source.property.wellFormed) input)
              have hcode : output.val.1 =
                  caiFuBinarySelectedUnaryRawStep 1 1 first.val.1 := by
                calc
                  _ = caiFuBinarySelectedUnaryRawStep 1 1
                      (caiFuBinarySelectedUnaryRawStep 0 1 input.val.1) := by
                    simpa [output] using
                      caiFuBinaryNamedPowerPlanarSourceProgram_run_numeric
                        P x y z scalar b 2 input
                  _ = _ := congrArg
                    (caiFuBinarySelectedUnaryRawStep 1 1)
                    hfirstCode.symm
              change (output.val.1.denoteWeighted
                (caiFuBinaryNamedUnaryLanguage x y z scalar b)
                output.property.wellFormed).partitionFunction = _
              rw [caiFuBinaryRawPartition_congr P
                (caiFuBinaryNamedUnaryLanguage x y z scalar b)
                output.val.1
                (caiFuBinarySelectedUnaryRawStep 1 1 first.val.1)
                output.property.wellFormed
                (caiFuBinaryNamedUnary_step_wellFormed
                  P x y z (scalar ^ 2) (b ^ 2) scalar b 1 first)
                hcode]
              change ((caiFuBinarySelectedUnaryRawStep 1 1 first.val.1).denoteWeighted
                (caiFuBinaryNamedUnaryLanguage x y z scalar b)
                (caiFuBinaryNamedUnary_step_wellFormed
                  P x y z (scalar ^ 2) (b ^ 2) scalar b 1 first)).partitionFunction =
                scalar ^ (4 * input.val.1.constraints.length) *
                (input.val.1.denoteWeighted
                  (matrixLanguage (caiFuBinaryDressedMatrix x y z b 2))
                  input.property.wellFormed).partitionFunction
              exact caiFuBinaryNamedPower_two_value
                P x y z scalar b input
          | succ jjj =>
              exact Fin.elim0 jjj

end SymPlGH.Bridge
