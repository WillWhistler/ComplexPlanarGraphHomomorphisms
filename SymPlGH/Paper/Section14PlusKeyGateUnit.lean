module

public import SymPlGH.Paper.Section14PlusKeyGateAssoc

/-! # Empty identity arms of the lifted tensor at a crossing gate -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (laws : R.Laws)

set_option quotPrecheck false
set_option hygiene false
local notation "𝕄" u:arg v:arg => Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K
variable {u v : List (Fin n)}

variable {T laws} {ρ : H}

/-- The unit of the empty word acts as a left identity for every lift. -/
theorem gateRel_nil_left (T : LiftedLetters R n H) (laws : R.Laws) (u : List (Fin n))
    (l : H) (x : R.Reg × WordIdx T.dim u → L.K) :
    T.relL laws [] u l (T.unitVec [] ()) x = x := by
  have hu : leftMulR (R.regAlgebra laws) (fun a => T.unitVec [] () (a, ())) = 1 := by
    ext i b
    simp only [leftMulR, RecordDatum.regAlgebra, Matrix.of_apply, LiftedLetters.unitVec,
      ite_true, mul_one, Matrix.one_apply]
    rw [← laws.unit_mul i b]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [T.relL_nil_left laws, hu, Matrix.one_kronecker_one, Matrix.one_mulVec]

/-- Suppress an empty identity to the left of an arm. -/
theorem GateSq.nil_left {F : 𝕄 u v} {P : 𝕄 ([] ++ u) ([] ++ v)}
    (h : GateSq T laws ρ (1 : 𝕄 [] []) F P) : HEq P F := by
  apply heq_of_eq
  apply Matrix.ext_of_mulVec_single
  intro q
  have hs := h (T.unitVec [] ()) (Pi.single q 1)
  rw [Matrix.one_mulVec, gateRel_nil_left, gateRel_nil_left] at hs
  exact hs

/-- Suppress an empty identity to the right of an arm. -/
theorem GateSq.nil_right {F : 𝕄 u v} {P : 𝕄 (u ++ []) (v ++ [])}
    (h : GateSq T laws ρ F (1 : 𝕄 [] []) P) : HEq P F := by
  refine T.heq_of_relL laws (List.append_nil u) (List.append_nil v)
    (leftLift T.σ (u ++ []) ρ) P F (fun p i j => ?_)
  cases j
  rw [h _ _, Matrix.one_mulVec, T.relL_unitVec_nil laws, T.relL_unitVec_nil laws,
    T.castVec_castVec, T.castVec_castVec, T.castVec_self, T.castVec_self]


end SymPlGH.Paper.StepsDiscs
