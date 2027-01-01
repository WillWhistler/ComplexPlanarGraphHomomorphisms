module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjoint
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCasts

/-!
# The adjoint of a tensor product of opened maps

* `adj_passFirst`, `adj_passFirstInv`, `adj_onSecond`, `adj_kronFirst`, `conj_comm_rightMul`,
  `leftMulR_injective`, `star_involutive`, `adj_tensorConj`.
* `oadj_otensor`: `(f ⊗ f')^* = f^* ⊗ f'^*` for a right-linear `f` and a second factor whose value at the
  unit commutes with left multiplication (the word passages being unitary).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

section Generic

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ] {Y W : Type} [Fintype Y]
  [DecidableEq Y] [Fintype W] [DecidableEq W]

/-- A right-linear map conjugated by the passages commutes with right multiplication. -/
theorem conj_comm_rightMul (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜) (PW : RefPassage Λ W 𝕜)
    (G : Matrix (Λ × W) (Λ × Y) 𝕜) (h : RightLin A PY PW G) (z : Λ → 𝕜) :
    PW.c * G * PY.cinv * ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A z) =
      ((1 : Matrix W W 𝕜) ⊗ₖ rightMulR A z) * (PW.c * G * PY.cinv) := by
  have h' := h z
  unfold passRightAct at h'
  calc PW.c * G * PY.cinv * ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A z)
        = PW.c * (G * (PY.cinv * ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A z) * PY.c)) * PY.cinv := by
          simp only [Matrix.mul_assoc, PY.c_cinv, Matrix.mul_one]
    _ = PW.c * (PW.cinv * ((1 : Matrix W W 𝕜) ⊗ₖ rightMulR A z) * PW.c * G) * PY.cinv := by rw [h']
    _ = ((1 : Matrix W W 𝕜) ⊗ₖ rightMulR A z) * (PW.c * G * PY.cinv) := by
          simp only [← Matrix.mul_assoc, PW.c_cinv, Matrix.one_mul]

end Generic

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

section Factors

set_option linter.unusedSectionVars false

variable {Y V V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

/-- The record adjoint of the first-factor passage through a unitary passage is the inverse passage.
-/
theorem adj_passFirst (P : RefPassage R.Reg Y L.K) (hP : R.Unitary P) :
    R.adj (passFirst P V') = passFirstInv P V' := by
  unfold Unitary at hP
  ext p q
  simp only [adj, passFirst, passFirstInv, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply,
    map_mul, hP]
  split_ifs <;> simp_all [adj, eq_comm]

/-- The record adjoint of the inverse first-factor passage through a unitary passage is the passage.
-/
theorem adj_passFirstInv (laws : R.Laws) (P : RefPassage R.Reg Y L.K) (hP : R.Unitary P) :
    R.adj (passFirstInv P V') = passFirst P V' := by
  rw [← R.adj_passFirst P hP, R.adj_adj laws]

/-- The record adjoint of a map acting on the second factor acts on the second factor by the
adjoint. -/
theorem adj_onSecond {B C : Type} (S : Matrix (R.Reg × B) (R.Reg × C) L.K) :
    R.adj (onSecond Y S) = onSecond Y (R.adj S) := by
  ext p q
  simp only [adj, onSecond, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply]
  split_ifs <;> simp_all [eq_comm]

/-- The record adjoint of a first-factor Kronecker extension is the extension of the adjoint. -/
theorem adj_kronFirst (T : Matrix (V × R.Reg) (Y × R.Reg) L.K) :
    R.adj (kronFirst T V') = kronFirst (R.adj T) V' := by
  ext p q
  simp only [adj, kronFirst, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, map_mul]
  split_ifs <;> simp_all [eq_comm]

end Factors

/-- Left multiplication on the regular algebra is injective. -/
theorem leftMulR_injective {x y : R.Reg → L.K}
    (h : leftMulR (R.regAlgebra laws) x = leftMulR (R.regAlgebra laws) y) : x = y := by
  funext i
  have key : ∀ x : R.Reg → L.K, ∑ b, R.unit b * leftMulR (R.regAlgebra laws) x i b = x i := by
    intro x
    simp only [leftMulR, regAlgebra, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ a, ∑ b, R.unit b * (R.mul i (a, b) * x a) = ∑ a, (∑ b, R.unit b * R.mul i (a, b)) * x a := by
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = x i := by simp [laws.mul_unit]
  rw [← key x, ← key y, h]

/-- The star of the record is an involution. -/
theorem star_involutive (laws : R.Laws) (x : R.Reg → L.K) : R.star (R.star x) = x := by
  apply R.leftMulR_injective laws
  rw [← R.adj_leftMul laws, ← R.adj_leftMul laws, R.adj_adj laws]

/-- **The adjoint of the tensor rule** for a right-linear first factor and a second factor whose value at
the unit commutes with left multiplication. -/
theorem adj_tensorConj {u v u' v' : List (Fin R.letters)} (F : R.OMap u v) (F' : R.OMap u' v')
    (hF : R.OLin laws F)
    (hF' : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim v')
        (WordIdx R.letterDim v') L.K)) * atUnit (R.regAlgebra laws) F' =
      atUnit (R.regAlgebra laws) F' * (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u') (WordIdx R.letterDim u') L.K))) :
    R.adj (tensorConj (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) F F') =
      tensorConj (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) (oadj laws F) (oadj laws F') := by
  set PY := wordPassage (R.refPassage laws) u
  set PV := wordPassage (R.refPassage laws) v
  have hPY : R.Unitary PY := R.unitary_word laws u
  have hPV : R.Unitary PV := R.unitary_word laws v
  set T := PV.c * atUnit (R.regAlgebra laws) F * PY.cinv with hTdef
  have hT : ∀ z', T * ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K) ⊗ₖ
      rightMulR (R.regAlgebra laws) z') =
      ((1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z') * T :=
    conj_comm_rightMul _ PY PV _ hF
  have hFhat : atUnit (R.regAlgebra laws) F * PY.cinv = PV.cinv * T := by
    simp only [T, ← Matrix.mul_assoc, PV.cinv_c, Matrix.one_mul]
  have hTa : R.adj T = PY.c * R.adj (atUnit (R.regAlgebra laws) F) * PV.cinv := by
    unfold Unitary at hPY hPV
    rw [hTdef, R.adj_mul, R.adj_mul, hPY, R.adj_adj laws, ← hPV, Matrix.mul_assoc]
  have hTa' : ∀ w, R.adj T * ((1 : Matrix (WordIdx R.letterDim v) _ L.K) ⊗ₖ rightMulR (R.regAlgebra laws) w) =
      ((1 : Matrix (WordIdx R.letterDim u) _ L.K) ⊗ₖ rightMulR (R.regAlgebra laws) w) * R.adj T := by
    rw [hTa]
    have hG : RightLin (R.regAlgebra laws) PV PY (R.adj (atUnit (R.regAlgebra laws) F)) := by
      have := R.olin_oadj hF
      unfold OLin at this
      rwa [atUnit_oadj] at this
    exact conj_comm_rightMul _ PV PY _ hG
  have hTe := eq_leftType_of_comm_rightMul (R.regAlgebra laws) hTa'
  have hS : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u')
        (WordIdx R.letterDim u') L.K)) * R.adj (atUnit (R.regAlgebra laws) F') =
      R.adj (atUnit (R.regAlgebra laws) F') * (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim v') (WordIdx R.letterDim v') L.K)) := by
    intro x
    have h := congrArg R.adj (hF' (R.star x))
    rw [R.adj_mul, R.adj_mul, R.adj_kronecker, R.adj_kronecker, R.adj_one, R.adj_one,
      R.adj_leftMul laws, R.star_involutive laws] at h
    exact h.symm
  have hcomm := onSecond_kronFirst_comm' (T := R.adj T) (R.regAlgebra laws)
    (fun v y t => ∑ uu, R.unit uu * R.adj T (v, t) (y, uu)) hTe hS
  rw [tensorConj_eq, tensorConj_eq, atUnit_oadj, atUnit_oadj, hFhat, passFirst_onFirst,
    R.adj_mul, R.adj_mul, R.adj_mul, R.adj_passFirst PY hPY, R.adj_onSecond, R.adj_kronFirst,
    R.adj_passFirstInv laws PV hPV]
  rw [← Matrix.mul_assoc (onSecond _ _) (kronFirst _ _), hcomm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← passFirst_onFirst]
  congr 3
  rw [hTa, ← Matrix.mul_assoc, ← Matrix.mul_assoc, PY.cinv_c, Matrix.one_mul]

/-- **The adjoint of a tensor product of opened maps** (right-linear first factor, second factor
commuting with left multiplication at the unit). -/
theorem oadj_otensor {u v u' v' : List (Fin R.letters)} (F : R.OMap u v) (F' : R.OMap u' v')
    (hF : R.OLin laws F)
    (hF' : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim v')
        (WordIdx R.letterDim v') L.K)) * atUnit (R.regAlgebra laws) F' =
      atUnit (R.regAlgebra laws) F' * (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u') (WordIdx R.letterDim u') L.K))) :
    oadj laws (otensor laws F F') = otensor laws (oadj laws F) (oadj laws F') := by
  rw [oadj, atUnit_otensor, R.adj_submatrix, R.adj_tensorConj laws F F' hF hF', otensor, tensorNode,
    R.leftExtend_submatrix laws]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
