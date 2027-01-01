module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricBinaryLeafPaidSource

/-!
# Fixed three-choice paid planar unary dressing printer

The algebraic selector needs only `k = 0,1,2`. The `k = 0` printer
selects the absent unary label and inserts no leaves; `k = 1` adds one
leaf per binary port; `k = 2` applies a second pass to the first
pass's unary rows. Every output uses just the undressed binary and one
original projective unary, with a complete accepted planar incidence
word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Complexity.Structured

/-- The hard binary table chosen by the three-power selector. -/
def caiFuBinaryDressedMatrix {K : Type} [Field K]
    (x y z b : K) (k : Fin 3) : Fin 2 → Fin 2 → K :=
  caiFuSymmetricBinaryMatrix x (y * b ^ k.val)
    (z * b ^ (2 * k.val))

/-- One step of the named unary dressing program produces a well-formed source. -/
theorem caiFuBinaryNamedUnary_step_wellFormed
    (P : Presentation 2) (x y z scalar b targetScalar targetB : P.K)
    (selectedLabel : ℕ)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuBinaryNamedUnaryLanguage x y z scalar b)) :
    (caiFuBinarySelectedUnaryRawStep selectedLabel 1
      input.val.1).WellFormed
        (caiFuBinaryNamedUnaryLanguage x y z targetScalar targetB).toIndexedArityFamily := by
  apply caiFuBinarySelectedUnaryRawStep_wellFormed
    (caiFuBinaryNamedUnaryLanguage x y z targetScalar targetB)
    selectedLabel 1 input.val.1
  · intro item hitem
    have hsource := input.property.wellFormed.constraintWellFormed item hitem
    have hlt : item.label < 2 := by
      simpa [caiFuBinaryNamedUnaryLanguage] using hsource.label_lt
    refine ⟨?_, ?_, hsource.variables_lt⟩
    · simpa [caiFuBinaryNamedUnaryLanguage] using hlt
    · have hcases : item.label = 0 ∨ item.label = 1 := by omega
      rcases hcases with hzero | hone
      · simpa [caiFuBinaryNamedUnaryLanguage, hzero] using hsource.scopeLength
      · simpa [caiFuBinaryNamedUnaryLanguage, hone] using hsource.scopeLength
  · simp [caiFuBinaryNamedUnaryLanguage]
  · simp [caiFuBinaryNamedUnaryLanguage]

/-- A single source-paid TM2 printer handles all three finite powers.
The source has one hard dressed binary label; the target has exactly
the undressed binary and the original named unary. -/
noncomputable def caiFuBinaryNamedPowerPlanarSourceProgram
    (P : Presentation 2) (x y z scalar b : P.K)
    (k : Fin 3) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (matrixLanguage (caiFuBinaryDressedMatrix x y z b k)))
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuBinaryNamedUnaryLanguage x y z scalar b))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (matrixLanguage (caiFuBinaryDressedMatrix x y z b k)))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuBinaryNamedUnaryLanguage x y z scalar b)) := by
  let Task : Fin 3 → Type := fun choice =>
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (matrixLanguage (caiFuBinaryDressedMatrix x y z b choice)))
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuBinaryNamedUnaryLanguage x y z scalar b))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (matrixLanguage (caiFuBinaryDressedMatrix x y z b choice)))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuBinaryNamedUnaryLanguage x y z scalar b))
  let zero : Task 0 := caiFuBinarySelectedLeafPlanarSourceProgram P
    (matrixLanguage (caiFuBinaryDressedMatrix x y z b 0))
    (caiFuBinaryNamedUnaryLanguage x y z scalar b)
    1 1 (fun input =>
      caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
        (caiFuBinaryDressedMatrix x y z b 0)
        x y z scalar b input.val.1 1 input.property.wellFormed)
  let one : Task 1 := caiFuBinarySelectedLeafPlanarSourceProgram P
    (matrixLanguage (caiFuBinaryDressedMatrix x y z b 1))
    (caiFuBinaryNamedUnaryLanguage x y z scalar b)
    0 1 (fun input =>
      caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
        (caiFuBinaryDressedMatrix x y z b 1)
        x y z scalar b input.val.1 0 input.property.wellFormed)
  let first := caiFuBinarySelectedLeafPlanarSourceProgram P
    (matrixLanguage (caiFuBinaryDressedMatrix x y z b 2))
    (caiFuBinaryNamedUnaryLanguage x y z (scalar ^ 2) (b ^ 2))
    0 1 (fun input =>
      caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
        (caiFuBinaryDressedMatrix x y z b 2)
        x y z (scalar ^ 2) (b ^ 2)
        input.val.1 0 input.property.wellFormed)
  let second := caiFuBinarySelectedLeafPlanarSourceProgram P
    (caiFuBinaryNamedUnaryLanguage x y z (scalar ^ 2) (b ^ 2))
    (caiFuBinaryNamedUnaryLanguage x y z scalar b)
    1 1 (caiFuBinaryNamedUnary_step_wellFormed
      P x y z (scalar ^ 2) (b ^ 2) scalar b 1)
  let two : Task 2 := second.comp first
  exact Fin.cases (motive := Task) zero
    (fun j => Fin.cases
      (motive := fun jj : Fin 2 => Task jj.succ) one
      (fun jj => Fin.cases
        (motive := fun jjj : Fin 1 => Task jjj.succ.succ) two
        (fun jjj => Fin.elim0 jjj) jj) j) k

end SymPlGH.Bridge
