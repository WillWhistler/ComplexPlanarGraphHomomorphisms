module

public import SymPlGH.Evaluation.Odd.Fine.LtensorPinSlices
public import SymPlGH.Evaluation.Odd.Fine.PointBlock
public import SymPlGH.Decision.Spaces.Pair.CupSymmetric

/-!
# A cup symmetry read at one pin, cut to that pin on the second leg (Lemma 15.17)

See Lemma 15.17.

On matrices over `K ⊗ Y` (`K` the pins) read by the tensor rule through a magic passage `c` of the pins past `Y`:

* `pointBlock_ltensorMat_cut`: the block at `t` of the left tensor rule of a pin-diagonal map whose blocks are cut by
  orthogonal projections `K_x`, cut by `K_t` on the second factor, is `u_(t t) ⊗ K_t h_t`;
* `cupSym_pointBlock_cut`: **a cup symmetry `c (P ⊗ 1) = c (1 ⊗ P)` read by the tensor rule at every pin gives, at
  the pin `t`, the symmetry of the block `P_t` for the cup read at `t` and cut by `K_t u_(t t) ⊗ K_t`**, when the
  blocks of the identity `K_x` are orthogonal, `P_x` lives on `K_x` and `u_(t t)` commutes with `P_t` and `K_t`;
* `cupMat_comm_pointBlock`: in coordinates, the cut cup bends `P_t` to itself: `Ĉ P̄_t = P_t Ĉ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {Z : Type} [Fintype Z] [DecidableEq Z]

/-- A pin-diagonal matrix takes the coordinates over a pin only to coordinates over that pin. -/
theorem rowCut_of_pinDiag {A B : Type} {g : Matrix (X × A) (X × B) ℂ}
    (hg : ∀ x x' u w, x ≠ x' → g (x, u) (x', w) = 0) (t : X) : RowCut t g :=
  fun a x b hx => hg t x a b (Ne.symm hx)

/-- The right tensor rule of a pin-diagonal matrix is pin-diagonal. -/
theorem rtensorMat_pinDiag {A B : Type} [DecidableEq A] {g : Matrix (X × A) (X × B) ℂ}
    (hg : ∀ x x' u w, x ≠ x' → g (x, u) (x', w) = 0) :
    ∀ x x' u w, x ≠ x' → rtensorMat g Z (x, u) (x', w) = 0 := by
  intro x x' u w h
  simp only [rtensorMat, Matrix.of_apply, hg x x' _ _ h, zero_mul]

/-- **The left tensor rule cut to a pin on the second factor**: for a pin-diagonal `h` whose blocks are cut by
orthogonal projections, `(1 ⊗ K_t) · (Σ_x u_(x t) ⊗ h_x) = u_(t t) ⊗ K_t h_t`. -/
theorem pointBlock_ltensorMat_cut {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    {c : Matrix (Z × X) (X × Z) ℂ} (hc : CheckerboardBlockProjections c) {h : Matrix (X × Y') (X × Y) ℂ}
    (hh : ∀ x x' u w, x ≠ x' → h (x, u) (x', w) = 0) (K : Matrix Y' Y' ℂ) (t : X)
    (hK : ∀ x, x ≠ t → K * pointBlock x h = 0) :
    ((1 : Matrix Z Z ℂ) ⊗ₖ K) * pointBlock t (ltensorMat c h) =
      passageBlock c t t ⊗ₖ (K * pointBlock t h) := by
  rw [pointBlock_ltensorMat_of_magic hc hh, Matrix.mul_sum, Finset.sum_eq_single t]
  · rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  · intro x _ hx
    rw [← Matrix.mul_kronecker_mul, hK x hx, Matrix.kronecker_zero]
  · intro h'; exact absurd (Finset.mem_univ t) h'

/-- **A cup symmetry read at every pin is a symmetry of the block at a pin for the cut cup** (Lemma 15.17): from
`(Kd ⊗ P) n = (P ⊗ Kd) n` in the tensor rule (`Kd` the reading of the identity), with the blocks of `Kd` orthogonal, the
blocks of `P` on those of `Kd`, and the passage block `u = u_(t t)` commuting with `P_t` and `K_t`, the cut cup
`ñ = (K_t u ⊗ K_t) n_t` satisfies `(P_t ⊗ 1) ñ = (1 ⊗ P_t) ñ`. -/
theorem cupSym_pointBlock_cut {c : Matrix (Z × X) (X × Z) ℂ} (hc : CheckerboardBlockProjections c)
    {Kd P : Matrix (X × Z) (X × Z) ℂ} (hKd : ∀ x x' u w, x ≠ x' → Kd (x, u) (x', w) = 0)
    (hP : ∀ x x' u w, x ≠ x' → P (x, u) (x', w) = 0) (n : Matrix (X × (Z × Z)) (X × Unit) ℂ)
    (h : (ltensorMat c Kd * rtensorMat P Z) * n = (ltensorMat c P * rtensorMat Kd Z) * n) (t : X)
    (hKK : pointBlock t Kd * pointBlock t Kd = pointBlock t Kd)
    (horth : ∀ x, x ≠ t → pointBlock t Kd * pointBlock x Kd = 0)
    (hPK : ∀ x, pointBlock x Kd * pointBlock x P = pointBlock x P)
    (hPt : pointBlock t P * pointBlock t Kd = pointBlock t P)
    (huP : passageBlock c t t * pointBlock t P = pointBlock t P * passageBlock c t t)
    (huK : passageBlock c t t * pointBlock t Kd = pointBlock t Kd * passageBlock c t t) :
    (pointBlock t P ⊗ₖ (1 : Matrix Z Z ℂ)) *
        (((pointBlock t Kd * passageBlock c t t) ⊗ₖ pointBlock t Kd) * pointBlock t n) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ pointBlock t P) *
        (((pointBlock t Kd * passageBlock c t t) ⊗ₖ pointBlock t Kd) * pointBlock t n) := by
  set u := passageBlock c t t
  set Kt := pointBlock t Kd
  set Pt := pointBlock t P
  have hblk := congrArg (pointBlock t) h
  have rL := rowCut_of_pinDiag (ltensorMat_pinDiag_of_magic hc hKd) t
  have rL' := rowCut_of_pinDiag (ltensorMat_pinDiag_of_magic hc hP) t
  have rR := rowCut_of_pinDiag (rtensorMat_pinDiag (Z := Z) hP) t
  have rR' := rowCut_of_pinDiag (rtensorMat_pinDiag (Z := Z) hKd) t
  rw [pointBlock_mul_of_rowCut (rL.mul rR), pointBlock_mul_of_rowCut rL, pointBlock_mul_of_rowCut (rL'.mul rR'),
    pointBlock_mul_of_rowCut rL', pointBlock_rtensorMat, pointBlock_rtensorMat] at hblk
  have hk1 : ∀ x, x ≠ t → Kt * pointBlock x Kd = 0 := horth
  have hk2 : ∀ x, x ≠ t → Kt * pointBlock x P = 0 := fun x hx => by
    rw [← hPK x, ← Matrix.mul_assoc, horth x hx, Matrix.zero_mul]
  have cutL := pointBlock_ltensorMat_cut hc hKd Kt t hk1
  have cutR := pointBlock_ltensorMat_cut hc hP Kt t hk2
  have eL : ((1 : Matrix Z Z ℂ) ⊗ₖ Kt) * ((pointBlock t (ltensorMat c Kd) * (Pt ⊗ₖ (1 : Matrix Z Z ℂ))) *
      pointBlock t n) = ((u * Pt) ⊗ₖ Kt) * pointBlock t n := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, cutL, hKK, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have eR : ((1 : Matrix Z Z ℂ) ⊗ₖ Kt) * ((pointBlock t (ltensorMat c P) * (Kt ⊗ₖ (1 : Matrix Z Z ℂ))) *
      pointBlock t n) = ((u * Kt) ⊗ₖ Pt) * pointBlock t n := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, cutR, hPK t, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  calc (Pt ⊗ₖ (1 : Matrix Z Z ℂ)) * (((Kt * u) ⊗ₖ Kt) * pointBlock t n)
      = ((u * Pt) ⊗ₖ Kt) * pointBlock t n := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc, hPt, ← huP]
    _ = ((u * Kt) ⊗ₖ Pt) * pointBlock t n := by rw [← eL, ← eR, hblk]
    _ = ((1 : Matrix Z Z ℂ) ⊗ₖ Pt) * (((Kt * u) ⊗ₖ Kt) * pointBlock t n) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPt, huK]

/-- **In coordinates the cut cup bends the block to itself** (Lemma 15.17): with `P_t` self-adjoint,
`Ĉ P̄_t = P_t Ĉ` for the matrix `Ĉ` of the cut cup `(K_t u_(t t) ⊗ K_t) n_t`. -/
theorem cupMat_comm_pointBlock {c : Matrix (Z × X) (X × Z) ℂ} (hc : CheckerboardBlockProjections c)
    {Kd P : Matrix (X × Z) (X × Z) ℂ} (hKd : ∀ x x' u w, x ≠ x' → Kd (x, u) (x', w) = 0)
    (hP : ∀ x x' u w, x ≠ x' → P (x, u) (x', w) = 0) (n : Matrix (X × (Z × Z)) (X × Unit) ℂ)
    (h : (ltensorMat c Kd * rtensorMat P Z) * n = (ltensorMat c P * rtensorMat Kd Z) * n) (t : X)
    (hKK : pointBlock t Kd * pointBlock t Kd = pointBlock t Kd)
    (horth : ∀ x, x ≠ t → pointBlock t Kd * pointBlock x Kd = 0)
    (hPK : ∀ x, pointBlock x Kd * pointBlock x P = pointBlock x P)
    (hPt : pointBlock t P * pointBlock t Kd = pointBlock t P)
    (huP : passageBlock c t t * pointBlock t P = pointBlock t P * passageBlock c t t)
    (huK : passageBlock c t t * pointBlock t Kd = pointBlock t Kd * passageBlock c t t)
    (hadj : (pointBlock t P)ᴴ = pointBlock t P) :
    cupMat (((pointBlock t Kd * passageBlock c t t) ⊗ₖ pointBlock t Kd) * pointBlock t n) *
        (pointBlock t P).map star =
      pointBlock t P * cupMat (((pointBlock t Kd * passageBlock c t t) ⊗ₖ pointBlock t Kd) * pointBlock t n) :=
  mul_cupMat_eq _ _ (cupSym_pointBlock_cut hc hKd hP n h t hKK horth hPK hPt huP huK) hadj


/-- The matrix with one block `C₀` at the pin `t` and zero elsewhere. -/
def pinOnly (t : X) (C₀ : Matrix Z Z ℂ) : Matrix (X × Z) (X × Z) ℂ :=
  Matrix.of fun a b => if a.1 = t ∧ b.1 = t then C₀ a.2 b.2 else 0

/-- **A block at one pin commuting with the bend of the block of a pin-diagonal matrix commutes with the whole
matrix**: `C P̄ = P C` for `C = pinOnly t C₀` when `C₀ P̄_t = P_t C₀`. -/
theorem pinOnly_comm {P : Matrix (X × Z) (X × Z) ℂ} (hP : ∀ x x' u w, x ≠ x' → P (x, u) (x', w) = 0) (t : X)
    (C₀ : Matrix Z Z ℂ) (h : C₀ * (pointBlock t P).map star = pointBlock t P * C₀) :
    pinOnly t C₀ * P.map star = P * pinOnly t C₀ := by
  ext ⟨x, a⟩ ⟨x', b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, pinOnly, Matrix.of_apply, Matrix.map_apply]
  rw [Finset.sum_eq_single t (fun y _ hy => Finset.sum_eq_zero fun z _ => by simp [hy]) (by simp),
    Finset.sum_eq_single t (fun y _ hy => Finset.sum_eq_zero fun z _ => by simp [hy]) (by simp)]
  by_cases hx : x = t <;> by_cases hx' : x' = t
  · subst hx; subst hx'
    have e := congrFun (congrFun h a) b
    simpa [Matrix.mul_apply, pointBlock_apply] using e
  · simp [hx, hx', hP t x' _ b (Ne.symm hx')]
  · simp [hx, hP x t a _ hx]
  · simp [hx, hx']

end SymPlGH.Evaluation.Odd.Fine
