module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSelectedLeafDegreeBound
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricBinaryLeafPoweredProgram

/-!
# Fixed degree bound for all three paid binary dressings

A degree-four all-binary source can acquire one original unary leaf
per selected port in the first pass and one more per selected unary
in the second. Each pass at most doubles every variable-row degree,
so the paid three-choice printer lands uniformly inside a
fixed degree-sixteen source. The bound is deliberately conservative;
it avoids any dependence on the size of the input graph.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Complexity.Structured

/-- A single standard-TM2 source printer for the selector's three
finite unary powers, retaining a uniform degree-sixteen bound. -/
noncomputable def caiFuBinaryNamedPowerDegree16Program
    (P : Presentation 2) (x y z scalar b : P.K)
    (power : Fin 3) :
    Program
      (CaiFuLeftDegreeSource P
        (matrixLanguage
          (caiFuBinaryDressedMatrix x y z b power)) 4)
      (CaiFuLeftDegreeSource P
        (caiFuBinaryNamedUnaryLanguage x y z scalar b) 16)
      (caiFuLeftDegreeSourceBitEncoding P
        (matrixLanguage
          (caiFuBinaryDressedMatrix x y z b power)) 4)
      (caiFuLeftDegreeSourceBitEncoding P
        (caiFuBinaryNamedUnaryLanguage x y z scalar b) 16) := by
  let Task : Fin 3 → Type := fun choice =>
    Program
      (CaiFuLeftDegreeSource P
        (matrixLanguage
          (caiFuBinaryDressedMatrix x y z b choice)) 4)
      (CaiFuLeftDegreeSource P
        (caiFuBinaryNamedUnaryLanguage x y z scalar b) 16)
      (caiFuLeftDegreeSourceBitEncoding P
        (matrixLanguage
          (caiFuBinaryDressedMatrix x y z b choice)) 4)
      (caiFuLeftDegreeSourceBitEncoding P
        (caiFuBinaryNamedUnaryLanguage x y z scalar b) 16)
  let wide := caiFuLeftDegreeWidenProgram
    P (caiFuBinaryNamedUnaryLanguage x y z scalar b)
      (small := 8) (large := 16) (by omega)
  let zeroStep := caiFuBinarySelectedLeafDegreeProgram P
    (matrixLanguage (caiFuBinaryDressedMatrix x y z b 0))
    (caiFuBinaryNamedUnaryLanguage x y z scalar b)
    1 1 4 (fun input =>
      caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
        (caiFuBinaryDressedMatrix x y z b 0)
        x y z scalar b input.val.1 1 input.property.wellFormed)
  let zero : Task 0 := wide.comp zeroStep
  let oneStep := caiFuBinarySelectedLeafDegreeProgram P
    (matrixLanguage (caiFuBinaryDressedMatrix x y z b 1))
    (caiFuBinaryNamedUnaryLanguage x y z scalar b)
    0 1 4 (fun input =>
      caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
        (caiFuBinaryDressedMatrix x y z b 1)
        x y z scalar b input.val.1 0 input.property.wellFormed)
  let one : Task 1 := wide.comp oneStep
  let first := caiFuBinarySelectedLeafDegreeProgram P
    (matrixLanguage (caiFuBinaryDressedMatrix x y z b 2))
    (caiFuBinaryNamedUnaryLanguage x y z (scalar ^ 2) (b ^ 2))
    0 1 4 (fun input =>
      caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
        (caiFuBinaryDressedMatrix x y z b 2)
        x y z (scalar ^ 2) (b ^ 2)
        input.val.1 0 input.property.wellFormed)
  let second := caiFuBinarySelectedLeafDegreeProgram P
    (caiFuBinaryNamedUnaryLanguage x y z (scalar ^ 2) (b ^ 2))
    (caiFuBinaryNamedUnaryLanguage x y z scalar b)
    1 1 8 (caiFuBinaryNamedUnary_step_wellFormed
      P x y z (scalar ^ 2) (b ^ 2) scalar b 1)
  let two : Task 2 := second.comp first
  exact Fin.cases (motive := Task) zero
    (fun j => Fin.cases
      (motive := fun jj : Fin 2 => Task jj.succ) one
      (fun jj => Fin.cases
        (motive := fun jjj : Fin 1 => Task jjj.succ.succ) two
        (fun jjj => Fin.elim0 jjj) jj) j) power

/-- Erasing the fixed-degree certificates recovers exactly the
original paid planar source printer, including its numeric rows and
rotation word. -/
theorem caiFuBinaryNamedPowerDegree16Program_run_val
    (P : Presentation 2) (x y z scalar b : P.K)
    (power : Fin 3)
    (input : CaiFuLeftDegreeSource P
      (matrixLanguage
        (caiFuBinaryDressedMatrix x y z b power)) 4) :
    ((caiFuBinaryNamedPowerDegree16Program
      P x y z scalar b power).run input).val =
      (caiFuBinaryNamedPowerPlanarSourceProgram
        P x y z scalar b power).run input.val := by
  fin_cases power <;> rfl

end SymPlGH.Bridge
