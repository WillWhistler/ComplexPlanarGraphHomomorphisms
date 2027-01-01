module

public import SymPlGH.Hardness.Ordinary.Chart.FusionAlgebra
public import SymPlGH.Hardness.Ordinary.Chart.Sector

@[expose] public section

attribute [local simp] Function.swap

/-!
# Endpoint fusion (Lemma 35.10)

See Lemma 35.10. In the separated form of
the middle blocks (Lemma 35.9), the moving triangle block with control `(k, (r, 0))`
from outer `j` to outer `i` is, in the dephased bases at the sector
`b = j *_i k`, `K(p, q) f_p(x) g_q(y) (-1)^{xᵀ P_ij y}`, with
`f_p = α_{ib,p} conj α_{ik,p} conj α_{ij,p}`; the stationary blocks with control
outer `b` are `R_l ⊗ σ_{u}` (`payload_moving`, `payload_stationary`).
Commuting triangles (`HiddenLaw.payload_intertwine`) then force `f_p` to be
independent of `p` and a proper `ℤ/4` quadratic phase
(`DiagonalHiddenLaw.fusion_of_comm`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- The sign of the permuted pairing is the Walsh character of the permuted point. -/
theorem sign_eq_walsh {e : ℕ} (π : Equiv.Perm (Fin e)) (z x : Cube e) :
    (-1 : ℂ) ^ (permPairing π z x).val = walsh (permCube π z) x := by
  rw [Chart.neg_one_pow_val]
  unfold walsh permPairing permCube
  congr 1
  rw [← Equiv.sum_comp π (fun d => z (π.symm d) * x d)]
  simp

/-- Signs are real. -/
theorem star_sign_pow {b : ZMod 2} : star ((-1 : ℂ) ^ b.val) = (-1 : ℂ) ^ b.val := by
  rw [star_pow, star_neg, star_one]

namespace DiagonalHiddenLaw

variable (D : DiagonalHiddenLaw P L X)

/-- Every endpoint phase is one at the origin of the cube. -/
theorem endpoint_zero (i j : Fin D.h) (p : Fin D.s) : D.endpoint i j p 0 = 1 :=
  div_self (D.C_ne_zero _ _ _ _)

/-- Every endpoint phase has unit modulus. -/
theorem endpoint_unimod (i j : Fin D.h) (p : Fin D.s) (x : Cube D.e) :
    star (D.endpoint i j p x) * D.endpoint i j p x = 1 := by
  unfold endpoint
  have h1 := D.C_unimodular i j (p, x) (D.p₀, 0)
  have h2 := D.C_unimodular i j (p, 0) (D.p₀, 0)
  have n2 := D.C_ne_zero i j (p, 0) (D.p₀, 0)
  have n2' : star (D.C i j (p, 0) (D.p₀, 0)) ≠ 0 := (star_ne_zero).mpr n2
  rw [star_div₀]
  field_simp
  linear_combination h1 - h2

/-- Every endpoint phase has unit modulus, in the form `z · conj z = 1`. -/
theorem endpoint_unimod' (i j : Fin D.h) (p : Fin D.s) (x : Cube D.e) :
    D.endpoint i j p x * star (D.endpoint i j p x) = 1 := by
  rw [mul_comm]; exact D.endpoint_unimod i j p x

variable {perm : Fin D.h → Fin D.h → Equiv.Perm (Fin D.e)}
  (hres : ∀ i j (Z W : Fin D.s × Cube D.e), D.C i j Z W =
    D.C i j (Z.1, 0) (W.1, 0) * D.endpoint i j Z.1 Z.2 * D.endpoint j i W.1 W.2 *
      (-1 : ℂ) ^ (permPairing (perm i j) Z.2 W.2).val)
include hres

/-- A middle entry with cube coordinate `x` is the entry at `0` times the endpoint phase. -/
theorem c_left_zero (k i : Fin D.h) (r p : Fin D.s) (x : Cube D.e) :
    D.C k i (r, 0) (p, x) = D.C k i (r, 0) (p, 0) * D.endpoint i k p x := by
  rw [hres k i (r, 0) (p, x)]
  simp [D.endpoint_zero, permPairing]

/-- The endpoint factor `f_p = α_{ib,p} conj α_{ik,p} conj α_{ij,p}`. -/
def fv (i j k : Fin D.h) (p : Fin D.s) (x : Cube D.e) : ℂ :=
  D.endpoint i (D.mul i j k) p x * star (D.endpoint i k p x) * star (D.endpoint i j p x)

/-- The endpoint factor `g_q = conj α_{ji,q} α_{jk,q} conj α_{jb,q}`. -/
def gv (i j k : Fin D.h) (q : Fin D.s) (y : Cube D.e) : ℂ :=
  star (D.endpoint j i q y) * D.endpoint j k q y * star (D.endpoint j (D.mul i j k) q y)

omit hres in
/-- Every fusion phase `fv` is one at the origin. -/
theorem fv_zero (i j k p) : D.fv i j k p 0 = 1 := by simp [fv, endpoint_zero]

omit hres in
/-- Every fusion phase `gv` is one at the origin. -/
theorem gv_zero (i j k q) : D.gv i j k q 0 = 1 := by simp [gv, endpoint_zero]

/-- **The moving block** (Lemma 35.10). -/
theorem payload_moving (i j k : Fin D.h) (r p q : Fin D.s) (x y : Cube D.e) :
    D.payload k i j (r, 0) (p, x) (q, y) = star (D.endpoint i (D.mul i j k) p x) *
      ((star (D.C k i (r, 0) (p, 0)) * star (D.C i j (p, 0) (q, 0)) * D.C k j (r, 0) (q, 0)) *
        (D.fv i j k p x * D.gv i j k q y * (-1 : ℂ) ^ (permPairing (perm i j) x y).val)) *
      D.endpoint j (D.mul i j k) q y := by
  unfold HiddenLaw.payload fv gv
  rw [D.c_left_zero hres k i r p x, D.c_left_zero hres k j r q y, hres i j (p, x) (q, y)]
  simp only [star_mul', star_sign_pow]
  have u1 := D.endpoint_unimod' i (D.mul i j k) p x
  have u2 := D.endpoint_unimod j (D.mul i j k) q y
  set Q := star (D.C k i (r, 0) (p, 0)) * star (D.endpoint i k p x) *
    (star (D.C i j (p, 0) (q, 0)) * star (D.endpoint i j p x) * star (D.endpoint j i q y) *
      (-1 : ℂ) ^ (permPairing (perm i j) x y).val) * (D.C k j (r, 0) (q, 0) * D.endpoint j k q y)
  linear_combination (-Q * (star (D.endpoint j (D.mul i j k) q y) * D.endpoint j (D.mul i j k) q y)) *
    u1 - Q * u2

/-- **The stationary block** (Lemma 35.10). -/
theorem payload_stationary (b l : Fin D.h) (r' p q : Fin D.s) (z' x y : Cube D.e) :
    D.payload b l l (r', z') (p, x) (q, y) = star (D.endpoint l b p x) *
      ((star (D.C b l (r', 0) (p, 0)) * star (D.V l p q) * D.C b l (r', 0) (q, 0)) *
        sigmaU (permCube (perm b l) z') x y) * D.endpoint l b q y := by
  unfold HiddenLaw.payload sigmaU
  rw [hres b l (r', z') (p, x), hres b l (r', z') (q, y), D.diag]
  have hI : star (Complex.I ^ hamming (x + y)) = (-Complex.I) ^ hamming (x + y) := by
    rw [star_pow, Complex.star_def, Complex.conj_I]
  simp only [star_mul']
  rw [star_sign_pow, hI]
  rw [sign_eq_walsh, sign_eq_walsh]
  have u := D.endpoint_unimod b l r' z'
  set Q := star (D.C b l (r', 0) (p, 0)) * star (D.endpoint l b p x) *
    walsh (permCube (perm b l) z') x * (star (D.V l p q) * (-Complex.I) ^ hamming (x + y)) *
      (D.C b l (r', 0) (q, 0) * D.endpoint l b q y * walsh (permCube (perm b l) z') y)
  linear_combination Q * u

omit hres in
/-- Permuting coordinates sends `e_c` to `e_{π c}`. -/
theorem permCube_unitVec (π : Equiv.Perm (Fin D.e)) (c : Fin D.e) :
    permCube π (unitVec c) = unitVec (π c) := by
  funext d
  simp only [permCube, unitVec_apply]
  by_cases h : d = π c
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right]; intro h'; apply h; rw [← h']; simp

/-- **Endpoint fusion** (Lemma 35.10): commuting triangles make
`f_p = α_{ib,p} conj α_{ik,p} conj α_{ij,p}` independent of `p` and a proper
`ℤ/4` quadratic phase. -/
theorem fusion_of_comm (sc : ℂ) (hsc : sc ≠ 0)
    (comm : ∀ c d, Commute (SymPlGH.ProjectingSpider.triangleSlice L.core sc c)
      (SymPlGH.ProjectingSpider.triangleSlice L.core sc d))
    (i j k : Fin D.h) :
    (∀ p p' x, D.fv i j k p x = D.fv i j k p' x) ∧ ∀ p, IsQuadPhase (D.fv i j k p) := by
  set b := D.mul i j k
  set r := D.p₀
  set K : Fin D.s → Fin D.s → ℂ := fun p q =>
    star (D.C k i (r, 0) (p, 0)) * star (D.C i j (p, 0) (q, 0)) * D.C k j (r, 0) (q, 0)
  set F : Fin D.s → Fin D.s → Cube D.e → Cube D.e → ℂ := fun p q x y =>
    D.fv i j k p x * D.gv i j k q y * (-1 : ℂ) ^ (permPairing (perm i j) x y).val
  set R : Fin D.h → Fin D.s → Fin D.s → ℂ := fun l p q =>
    star (D.C b l (r, 0) (p, 0)) * star (D.V l p q) * D.C b l (r, 0) (q, 0)
  have hK : ∀ p q, K p q ≠ 0 := fun p q =>
    mul_ne_zero (mul_ne_zero ((star_ne_zero).mpr (D.C_ne_zero _ _ _ _))
      ((star_ne_zero).mpr (D.C_ne_zero _ _ _ _))) (D.C_ne_zero _ _ _ _)
  have hR : ∀ q' q'', ∑ q, R j q' q * star (R j q'' q) = if q' = q'' then (D.s : ℂ) else 0 := by
    intro q' q''
    have hV := congrFun (congrFun (D.V_hadamard j) q') q''
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at hV
    have hterm : ∀ q, R j q' q * star (R j q'' q) = star (D.C b j (r, 0) (q', 0)) *
        D.C b j (r, 0) (q'', 0) * star (D.V j q' q * star (D.V j q'' q)) := by
      intro q
      simp only [R, star_mul', star_star]
      have u := D.C_unimodular b j (r, 0) (q, 0)
      linear_combination (star (D.C b j (r, 0) (q', 0)) * D.C b j (r, 0) (q'', 0) *
        (star (D.V j q' q) * D.V j q'' q)) * u
    rw [Finset.sum_congr rfl fun q _ => hterm q, ← Finset.mul_sum, ← star_sum, hV]
    split_ifs with hq
    · subst hq
      have u := D.C_unimodular b j (r, 0) (q', 0)
      simp only [mul_one, star_natCast]
      linear_combination (D.s : ℂ) * u
    · simp
  -- the intertwining in dephased form
  have hint : ∀ z' p q x w, ∑ q', ∑ y, K p q' * R j q' q * F p q' x y *
      sigmaU (permCube (perm b j) z') y w =
      ∑ p', ∑ y, R i p p' * K p' q * sigmaU (permCube (perm b i) z') x y * F p' q y w := by
    intro z' p q x w
    have hI := D.payload_intertwine sc hsc comm i j k (r, 0) (r, z') (p, x) (q, w)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hI
    simp only [D.payload_moving hres, D.payload_stationary hres] at hI
    set cx := star (D.endpoint i b p x) * D.endpoint j b q w
    have hcx : cx ≠ 0 := mul_ne_zero ((star_ne_zero).mpr (fun h => by
      have := D.endpoint_unimod i b p x; rw [h] at this; simp at this))
      (fun h => by have := D.endpoint_unimod j b q w; rw [h] at this; simp at this)
    have hl : ∑ q', ∑ y, star (D.endpoint i b p x) * (K p q' * F p q' x y) *
        D.endpoint j b q' y * (star (D.endpoint j b q' y) * (R j q' q *
          sigmaU (permCube (perm b j) z') y w) * D.endpoint j b q w) =
        cx * ∑ q', ∑ y, K p q' * R j q' q * F p q' x y * sigmaU (permCube (perm b j) z') y w := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have u := D.endpoint_unimod' j b q' y
      linear_combination (cx * K p q' * R j q' q * F p q' x y * sigmaU (permCube (perm b j) z') y w) * u
    have hr : ∑ p', ∑ y, star (D.endpoint i b p x) * (R i p p' *
        sigmaU (permCube (perm b i) z') x y) * D.endpoint i b p' y *
          (star (D.endpoint i b p' y) * (K p' q * F p' q y w) * D.endpoint j b q w) =
        cx * ∑ p', ∑ y, R i p p' * K p' q * sigmaU (permCube (perm b i) z') x y * F p' q y w := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have u := D.endpoint_unimod' i b p' y
      linear_combination (cx * R i p p' * K p' q * sigmaU (permCube (perm b i) z') x y * F p' q y w) * u
    rw [hl, hr] at hI
    exact mul_left_cancel₀ hcx hI
  have hsupp := walsh_support_of_intertwine K hK F (R i) (R j) (D.s : ℂ)
    (by exact_mod_cast D.s_pos.ne') hR (permCube (perm b i)) (permCube (perm b j))
    (perm b i) (perm b j) (permCube_zero _) (permCube_zero _)
    (D.permCube_unitVec (perm b i)) (D.permCube_unitVec (perm b j)) hint
  set τ : Equiv.Perm (Fin D.e) := ((perm b j).symm.trans (perm b i)).symm
  have hsupp' : ∀ p q v v', v' ≠ permCube τ v →
      walsh2 (fun x y => D.fv i j k p x * D.gv i j k q y *
        (-1 : ℂ) ^ (permPairing (perm i j) x y).val) v v' = 0 := by
    intro p q v v' hv
    by_cases hc : ∃ c, v (perm b i c) ≠ v' (perm b j c)
    · obtain ⟨c, hc⟩ := hc
      exact hsupp p q v v' c hc
    · push Not at hc
      exfalso; apply hv
      funext d
      have := hc ((perm b j).symm d)
      simp only [Equiv.apply_symm_apply] at this
      simp only [permCube, τ, Equiv.symm_symm, Equiv.trans_apply]
      exact this.symm
  obtain ⟨hind, hfun⟩ := fusion_functional (D.fv i j k) (D.gv i j k) (perm i j) τ
    (D.fv_zero i j k) (D.gv_zero i j k) hsupp'
  refine ⟨hind, fun p => isQuadPhase_of_functional _ ((perm i j).trans τ.symm) (D.fv_zero i j k p)
    fun x w => ?_⟩
  rw [hfun p x w]
  congr 3

end DiagonalHiddenLaw

end SymPlGH.Hardness.Ordinary.Chart
