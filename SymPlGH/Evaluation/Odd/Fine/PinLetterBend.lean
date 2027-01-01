module

public import SymPlGH.Evaluation.Odd.Fine.PinCupSym

@[expose] public section

attribute [local simp] Function.swap

/-!
# The letterwise bend at one pin of a sum of products of letter maps (Lemma 15.17)

See Lemma 15.17.

At a pin `t`, for the block `E_t = ∑_g ∑_x (F_g u_x) ⊗ G_(g,x)` of the reading of a sum of products `∑_g f_g ⊗ g_g`
of maps of one letter (`u_x` the blocks of the passage of the pins past the letter, `F_g = (f_g)_t`, `G_(g,x)` the
block of `g_g` at `x`), and a bend `c` living on the cut `K_t` and absorbing `u_t` on both sides:

* `letterBend_comm`: **the letterwise bend `c ⊗ c` commutes with `Ē_t`**, `(c ⊗ c) Ē_t = E_t (c ⊗ c)`, when each
  factor bends to a factor of the same family, `c F̄_g = F′_g c`, `c Ḡ_g = G′_g c`, and `∑_g F′_g ⊗ G′_g` is again
  `∑_g F_g ⊗ G_g`;
* `pairTranspose_pointBlock_cut`: a transpose pair `c (P ⊗ 1) = c (1 ⊗ Q)` read at every pin gives at `t`
  `(P_t ⊗ 1) ñ = (1 ⊗ Q_t) ñ` for the cut cup `ñ = (K_t u_tt ⊗ K_t) n_t`, and `cupMat_pair_comm`: `P_t Ĉ = Ĉ Q_tᵀ`;
* `cupMat_absorb_left`, `cupMat_absorb_right`: the cut bend absorbs `u_t` on the left, and on the right once the cut
  cup is also cut by `u_t` on its second leg.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {Z : Type} [Fintype Z] [DecidableEq Z]

/-- **The letterwise bend of a sum of products of letter maps at a pin** (Lemma 15.17). -/
theorem letterBend_comm {ι : Type} [Fintype ι] (t : X) (u K : X → Matrix Z Z ℂ)
    (F F' : ι → Matrix Z Z ℂ) (G : ι → X → Matrix Z Z ℂ) (G' : ι → Matrix Z Z ℂ) (c : Matrix Z Z ℂ)
    (hKc : K t * c = c) (hcK : c * (K t).map star = c) (huc : u t * c = c) (hcu : c * (u t).map star = c)
    (hG : ∀ g x, G g x = K x * G g x * K x) (horth : ∀ x, x ≠ t → K t * K x = 0) (hKh : (K t)ᴴ = K t)
    (hKh' : ∀ x, (K x)ᴴ = K x) (hFu : ∀ g, F g * u t = u t * F g)
    (hcF : ∀ g, c * (F g).map star = F' g * c) (hcG : ∀ g, c * (G g t).map star = G' g * c)
    (hclose : ∑ g, F' g ⊗ₖ G' g = ∑ g, F g ⊗ₖ G g t) :
    (c ⊗ₖ c) * (∑ g, ∑ x, (F g * u x) ⊗ₖ G g x).map star =
      (∑ g, ∑ x, (F g * u x) ⊗ₖ G g x) * (c ⊗ₖ c) := by
  have hKx : ∀ x, x ≠ t → K x * K t = 0 := fun x hx => by
    have h := congrArg Matrix.conjTranspose (horth x hx)
    rwa [Matrix.conjTranspose_mul, hKh, hKh' x, Matrix.conjTranspose_zero] at h
  have mm : ∀ A B : Matrix Z Z ℂ, (A * B).map star = A.map star * B.map star := fun A B => by
    ext a b
    simp [Matrix.mul_apply]
  have hGc : ∀ g x, x ≠ t → G g x * c = 0 := fun g x hx => by
    rw [hG g x, ← hKc, Matrix.mul_assoc, ← Matrix.mul_assoc (K x) (K t) c, hKx x hx, Matrix.zero_mul,
      Matrix.mul_zero]
  have hcG' : ∀ g x, x ≠ t → c * (G g x).map star = 0 := fun g x hx => by
    have h1 : (K t).map star * (K x).map star = 0 := by
      rw [← mm, horth x hx]; ext a b; simp
    rw [hG g x, mm, mm, ← hcK, Matrix.mul_assoc, ← Matrix.mul_assoc ((K t).map star),
      ← Matrix.mul_assoc ((K t).map star), h1, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero]
  have rhs : (∑ g, ∑ x, (F g * u x) ⊗ₖ G g x) * (c ⊗ₖ c) = (∑ g, F g ⊗ₖ G g t) * (c ⊗ₖ c) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_mul, Finset.sum_eq_single t (fun x _ hx => by
      rw [← Matrix.mul_kronecker_mul, hGc g x hx, Matrix.kronecker_zero]) (fun h => absurd (Finset.mem_univ t) h)]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc, huc]
  have km : ∀ A B : Matrix Z Z ℂ, (A ⊗ₖ B).map star = A.map star ⊗ₖ B.map star := fun A B => by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [kroneckerMap_apply]
  have ms : ∀ {κ : Type} (s : Finset κ) (M : κ → Matrix (Z × Z) (Z × Z) ℂ),
      (∑ k ∈ s, M k).map star = ∑ k ∈ s, (M k).map star := fun s M => by
    ext a b
    simp [Matrix.sum_apply]
  have lhs : (c ⊗ₖ c) * (∑ g, ∑ x, (F g * u x) ⊗ₖ G g x).map star = ∑ g, (F' g ⊗ₖ G' g) * (c ⊗ₖ c) := by
    rw [ms, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [ms, Finset.mul_sum, Finset.sum_eq_single t (fun x _ hx => by
      rw [km, ← Matrix.mul_kronecker_mul, hcG' g x hx, Matrix.kronecker_zero]) (fun h => absurd (Finset.mem_univ t) h)]
    have hFu' : (F g * u t).map star = (u t).map star * (F g).map star := by rw [hFu, mm]
    rw [km, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hcG g, hFu', ← Matrix.mul_assoc, hcu, hcF g]
  rw [lhs, rhs, ← Finset.sum_mul, hclose]


/-- The matrix of a cup acted on by `A` on its first leg. -/
theorem cupMat_kron_left (A : Matrix Z Z ℂ) (m : Matrix (Z × Z) Unit ℂ) :
    cupMat (((A ⊗ₖ (1 : Matrix Z Z ℂ))) * m) = A * cupMat m := by
  ext x y
  simp [cupMat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

/-- The matrix of a cup acted on by `B` on its second leg. -/
theorem cupMat_kron_right (B : Matrix Z Z ℂ) (m : Matrix (Z × Z) Unit ℂ) :
    cupMat (((1 : Matrix Z Z ℂ) ⊗ₖ B) * m) = cupMat m * Bᵀ := by
  ext x y
  simp [cupMat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_comm]

/-- **A transpose pair for a cup in coordinates**: from `(P ⊗ 1) m = (1 ⊗ Q) m`, `P Ĉ = Ĉ Qᵀ`. -/
theorem cupMat_pair_comm (P Q : Matrix Z Z ℂ) (m : Matrix (Z × Z) Unit ℂ)
    (h : (P ⊗ₖ (1 : Matrix Z Z ℂ)) * m = ((1 : Matrix Z Z ℂ) ⊗ₖ Q) * m) : P * cupMat m = cupMat m * Qᵀ := by
  rw [← cupMat_kron_left, ← cupMat_kron_right, h]

/-- **The cut bend absorbs `u` on the left**: for `u` an idempotent commuting with `K`. -/
theorem cupMat_absorb_left (u K : Matrix Z Z ℂ) (m : Matrix (Z × Z) Unit ℂ) (hu : u * u = u)
    (huK : u * K = K * u) : u * cupMat (((K * u) ⊗ₖ K) * m) = cupMat (((K * u) ⊗ₖ K) * m) := by
  rw [← cupMat_kron_left, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc, huK,
    Matrix.mul_assoc, hu]

/-- **The cut bend absorbs a self-adjoint `u` on the right** once its second leg is fixed by `u`. -/
theorem cupMat_absorb_right (u : Matrix Z Z ℂ) (m : Matrix (Z × Z) Unit ℂ) (hm : ((1 : Matrix Z Z ℂ) ⊗ₖ u) * m = m)
    (hu : uᴴ = u) : cupMat m * u.map star = cupMat m := by
  have hT : u.map star = uᵀ := by
    ext a b; rw [Matrix.map_apply, Matrix.transpose_apply, ← Matrix.conjTranspose_apply, hu]
  rw [hT, ← cupMat_kron_right, hm]

/-- **A transpose pair read at every pin is a transpose pair of the blocks for the cut cup** (Lemma 15.17): from
`(Kd ⊗ P) n = (Q ⊗ Kd) n` in the tensor rule, `(P_t ⊗ 1) ñ = (1 ⊗ Q_t) ñ` with `ñ = (K_t u_(t t) ⊗ K_t) n_t`. -/
theorem pairTranspose_pointBlock_cut {c : Matrix (Z × X) (X × Z) ℂ} (hc : CheckerboardBlockProjections c)
    {Kd P Q : Matrix (X × Z) (X × Z) ℂ} (hKd : ∀ x x' u w, x ≠ x' → Kd (x, u) (x', w) = 0)
    (hP : ∀ x x' u w, x ≠ x' → P (x, u) (x', w) = 0) (hQ : ∀ x x' u w, x ≠ x' → Q (x, u) (x', w) = 0)
    (n : Matrix (X × (Z × Z)) (X × Unit) ℂ)
    (h : (ltensorMat c Kd * rtensorMat P Z) * n = (ltensorMat c Q * rtensorMat Kd Z) * n) (t : X)
    (hKK : pointBlock t Kd * pointBlock t Kd = pointBlock t Kd)
    (horth : ∀ x, x ≠ t → pointBlock t Kd * pointBlock x Kd = 0)
    (hPt : pointBlock t P * pointBlock t Kd = pointBlock t P)
    (hQK : ∀ x, pointBlock x Kd * pointBlock x Q = pointBlock x Q)
    (hQt : pointBlock t Q * pointBlock t Kd = pointBlock t Q)
    (huP : passageBlock c t t * pointBlock t P = pointBlock t P * passageBlock c t t)
    (huK : passageBlock c t t * pointBlock t Kd = pointBlock t Kd * passageBlock c t t) :
    (pointBlock t P ⊗ₖ (1 : Matrix Z Z ℂ)) *
        (((pointBlock t Kd * passageBlock c t t) ⊗ₖ pointBlock t Kd) * pointBlock t n) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ pointBlock t Q) *
        (((pointBlock t Kd * passageBlock c t t) ⊗ₖ pointBlock t Kd) * pointBlock t n) := by
  set u := passageBlock c t t
  set Kt := pointBlock t Kd
  set Pt := pointBlock t P
  set Qt := pointBlock t Q
  have hblk := congrArg (pointBlock t) h
  have rL := rowCut_of_pinDiag (ltensorMat_pinDiag_of_magic hc hKd) t
  have rL' := rowCut_of_pinDiag (ltensorMat_pinDiag_of_magic hc hQ) t
  have rR := rowCut_of_pinDiag (rtensorMat_pinDiag (Z := Z) hP) t
  have rR' := rowCut_of_pinDiag (rtensorMat_pinDiag (Z := Z) hKd) t
  rw [pointBlock_mul_of_rowCut (rL.mul rR), pointBlock_mul_of_rowCut rL, pointBlock_mul_of_rowCut (rL'.mul rR'),
    pointBlock_mul_of_rowCut rL', pointBlock_rtensorMat, pointBlock_rtensorMat] at hblk
  have hk1 : ∀ x, x ≠ t → Kt * pointBlock x Kd = 0 := horth
  have hk2 : ∀ x, x ≠ t → Kt * pointBlock x Q = 0 := fun x hx => by
    rw [← hQK x, ← Matrix.mul_assoc, horth x hx, Matrix.zero_mul]
  have cutL := pointBlock_ltensorMat_cut hc hKd Kt t hk1
  have cutR := pointBlock_ltensorMat_cut hc hQ Kt t hk2
  have eL : ((1 : Matrix Z Z ℂ) ⊗ₖ Kt) * ((pointBlock t (ltensorMat c Kd) * (Pt ⊗ₖ (1 : Matrix Z Z ℂ))) *
      pointBlock t n) = ((u * Pt) ⊗ₖ Kt) * pointBlock t n := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, cutL, hKK, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have eR : ((1 : Matrix Z Z ℂ) ⊗ₖ Kt) * ((pointBlock t (ltensorMat c Q) * (Kt ⊗ₖ (1 : Matrix Z Z ℂ))) *
      pointBlock t n) = ((u * Kt) ⊗ₖ Qt) * pointBlock t n := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, cutR, hQK t, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  calc (Pt ⊗ₖ (1 : Matrix Z Z ℂ)) * (((Kt * u) ⊗ₖ Kt) * pointBlock t n)
      = ((u * Pt) ⊗ₖ Kt) * pointBlock t n := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc, hPt, ← huP]
    _ = ((u * Kt) ⊗ₖ Qt) * pointBlock t n := by rw [← eL, ← eR, hblk]
    _ = ((1 : Matrix Z Z ℂ) ⊗ₖ Qt) * (((Kt * u) ⊗ₖ Kt) * pointBlock t n) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hQt, huK]

end SymPlGH.Evaluation.Odd.Fine
