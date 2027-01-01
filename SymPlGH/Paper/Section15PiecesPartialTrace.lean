module

public import SymPlGH.Evaluation.Odd.Codes.OpenedReaders4Traces
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramSupport
public import SymPlGH.Evaluation.Frames.Projections

/-!
# Lemma 15.17(b): the partial trace of a piece is the residual dimension times a projection of `𝒩`

For a dagger action `ρ` of a code on its whole space (`P = 1`) on a strand `Y`, with the numbering adjoined, the
projection of the label `x` is `Θ_x = Σ_h z_(h,x)^* ⊗ ρ_h`. If the Gram of the slices is `d Π` with `Π` an orthogonal
projection, the partial trace of `Θ_x` over the strand is `d E_x`, `E_x = Z_x (Π ⊗ 1) Z_x^*` with `Z_x` the row of the
slot readers `z_(h,x)` (`openedProj_ptrR`), and `E_x` is an orthogonal projection (`ptrProj_idem`, `ptrProj_herm`): the
partial traces of `Θ_x^* Θ_y` are `d Z_x (Π ⊗ 1) Z_y^*`, zero for `x ≠ y`, and the rows `Z_x` together are a unitary
(Lemma 13.19: the slot readers of two places are orthogonal and complete over the places), so the blocks of the
projection `Z (Π ⊗ 1) Z^*` off the diagonal vanish and its diagonal blocks are projections.

Paper: Lemma 15.17(b); Section 15.12, Step 6 (the partial traces).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution

open Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The row of the slot readers of a place**: `Z_x = (z_(h,x))_h`, a map from `H ⊗ 𝒩` to `𝒩`. -/
def slotRow (s : σ) (x : C.X s) : Matrix (Fin k) ((F.code s).H × Fin k) ℂ :=
  Matrix.of fun i p => R.z s p.1 x i p.2

/-- **The projection of the partial trace** of a label: `E_x = Z_x (Π ⊗ 1) Z_x^*`. -/
def ptrProj (s : σ) (Pj : Matrix (F.code s).H (F.code s).H ℂ) (x y : C.X s) : Matrix (Fin k) (Fin k) ℂ :=
  R.slotRow s x * (Pj ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * (R.slotRow s y)ᴴ

theorem ptrProj_eq (s : σ) (Pj : Matrix (F.code s).H (F.code s).H ℂ) (x y : C.X s) :
    R.ptrProj s Pj x y = ∑ h, ∑ h', Pj h h' • (R.z s h x * (R.z s h' y)ᴴ) := by
  ext i l
  simp only [ptrProj, slotRow, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  calc ∑ h', ∑ j, ∑ h, R.z s h x i j * Pj h h' * star (R.z s h' y l j)
      = ∑ h', ∑ h, ∑ j, R.z s h x i j * Pj h h' * star (R.z s h' y l j) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ h, ∑ h', ∑ j, R.z s h x i j * Pj h h' * star (R.z s h' y l j) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The partial trace of `Θ_x^* Θ_y`** is the closure of the Gram by the slot readers:
`Σ_(h, h') Gr(h, h') z_(h,x) z_(h',y)^*`. -/
theorem ptrR_openedProj_adj_mul (s : σ) (ρ : Matrix Y ((F.code s).H × Y) ℂ) (x y : C.X s) :
    ptrR ((R.openedProj s ρ x)ᴴ * R.openedProj s ρ y) =
      ∑ h, ∑ h', famGram (placeSlice ρ) h h' • (R.z s h x * (R.z s h' y)ᴴ) := by
  unfold openedProj
  rw [Matrix.conjTranspose_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_kronecker_mul]
  ext i l
  simp only [ptrR, Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, famGram, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

variable {s : σ} {ρ : Matrix Y ((F.code s).H × Y) ℂ}

/-- **The partial trace of `Θ_x^* Θ_y`** for a Gram `d Π`. -/
theorem ptrR_openedProj_adj_mul_of_gram {d : ℂ} {Pj : Matrix (F.code s).H (F.code s).H ℂ}
    (hg : famGram (placeSlice ρ) = d • Pj) (x y : C.X s) :
    ptrR ((R.openedProj s ρ x)ᴴ * R.openedProj s ρ y) = d • R.ptrProj s Pj x y := by
  rw [ptrR_openedProj_adj_mul, hg, ptrProj_eq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, smul_smul]

/-- **The partial trace of a piece** for a Gram `d Π`: `tr_Y Θ_x = d E_x`. -/
theorem openedProj_ptrR (hρ : (F.code s).PlaceAction ρ) {d : ℂ} {Pj : Matrix (F.code s).H (F.code s).H ℂ}
    (hg : famGram (placeSlice ρ) = d • Pj) (x : C.X s) :
    ptrR (R.openedProj s ρ x) = d • R.ptrProj s Pj x x := by
  have e : R.openedProj s ρ x = (R.openedProj s ρ x)ᴴ * R.openedProj s ρ x := by
    rw [R.openedProj_conjTranspose hρ, R.openedProj_mul hρ, if_pos rfl]
  conv_lhs => rw [e]
  exact R.ptrR_openedProj_adj_mul_of_gram hg x x

/-- The rows of the slot readers are complete over the places, for a code on its whole space. -/
theorem sum_slotRow_adj_mul (hP : (F.code s).P = 1) :
    ∑ y, (R.slotRow s y)ᴴ * R.slotRow s y = 1 := by
  ext ⟨h, j⟩ ⟨h', j'⟩
  have e := congrFun (congrFun (R.sum_conjTranspose_z_mul s h h') j) j'
  rw [hP] at e
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, slotRow, Matrix.of_apply] at e ⊢
  rw [e]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
  by_cases hh : h = h' <;> by_cases hj : j = j' <;> simp [hh, hj]

/-- **The projection of the partial trace is an orthogonal projection.** -/
theorem ptrProj_idem (hρ : (F.code s).PlaceAction ρ) (hP : (F.code s).P = 1) {d : ℂ} (hd : d ≠ 0)
    {Pj : Matrix (F.code s).H (F.code s).H ℂ} (hPj : IsOrthProjection Pj) (hg : famGram (placeSlice ρ) = d • Pj)
    (x : C.X s) : R.ptrProj s Pj x x * R.ptrProj s Pj x x = R.ptrProj s Pj x x := by
  have hoff : ∀ y, y ≠ x → R.ptrProj s Pj x y = 0 := fun y hy => by
    have e := R.ptrR_openedProj_adj_mul_of_gram hg x y
    rw [R.openedProj_conjTranspose hρ, R.openedProj_mul hρ, if_neg (Ne.symm hy)] at e
    have h0 : ptrR (0 : Matrix (Fin k × Y) (Fin k × Y) ℂ) = 0 := by ext; simp [ptrR]
    rw [h0] at e
    exact (smul_eq_zero.1 e.symm).resolve_left hd
  set Q := Pj ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)
  have hQ : Q * Q = Q := by rw [← Matrix.mul_kronecker_mul, hPj.idempotent, Matrix.one_mul]
  have hsum := R.sum_slotRow_adj_mul (s := s) hP
  calc R.ptrProj s Pj x x * R.ptrProj s Pj x x = ∑ y, R.ptrProj s Pj x y * R.ptrProj s Pj y x := by
        rw [Finset.sum_eq_single x (fun y _ hy => by rw [hoff y hy, Matrix.zero_mul]) (by simp)]
    _ = R.slotRow s x * Q * (∑ y, (R.slotRow s y)ᴴ * R.slotRow s y) * Q * (R.slotRow s x)ᴴ := by
        simp only [ptrProj, Matrix.mul_sum, Matrix.sum_mul]
        exact Finset.sum_congr rfl fun y _ => by simp only [Matrix.mul_assoc]; rfl
    _ = R.ptrProj s Pj x x := by
        rw [hsum, Matrix.mul_one, Matrix.mul_assoc (R.slotRow s x) Q Q, hQ]
        rfl

/-- **The projection of the partial trace is self-adjoint.** -/
theorem ptrProj_herm {Pj : Matrix (F.code s).H (F.code s).H ℂ} (hPj : IsOrthProjection Pj) (x : C.X s) :
    (R.ptrProj s Pj x x)ᴴ = R.ptrProj s Pj x x := by
  unfold ptrProj
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPj.hermitian, Matrix.mul_assoc]

end SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution
