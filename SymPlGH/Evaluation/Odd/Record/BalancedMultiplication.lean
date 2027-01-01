module

public import SymPlGH.Evaluation.Odd.Record.RelativeTensor
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Ring.Torsion

/-!
# The opened tensor product is the balanced product through multiplication

Section 13 (the tensor rule: for `f ⊗ f'` on `YZ` split by `δ`, the second
branch is moved past `F(Y)` by `χ_Y`, and the two completions are applied in parallel), Section 43 (the
balanced product).

For passages `c_Y : R ⊗ Y → Y ⊗ R` the multiplication map
`J̃ : F(Y) ⊗ F(Y') → F(Y Y')`, `(m) ⊗ (r ⊗ y') ↦ (m · r) ⊗ y'`, uses the transported right action
`m · r = c_Y^{-1} (1 ⊗ R_r) c_Y m` (`passRightAct`).

* `tensorConj_mul_jt`: for an opened map `Z` whose value at the unit is right-linear and an opened map
  `X` whose value at the unit commutes with left multiplication, the value at the unit of the tensor
  rule followed by `J̃` is `J̃` followed by the tensor product of the values at the unit. The proof reads
  the tensor rule as `(c^{-1}-half of Z) ⊗ 1` after `1 ⊗ X` after `c ⊗ 1`, moves left multiplication
  through `X`, and uses right-linearity of `Z`.
* `jt_mul_conjTranspose`: `J̃ J̃^* = 1` for a special algebra (`m m^* = 1`) and a unitary passage.
* On product vectors `J̃ (v ⊗ v')` is the relative tensor product `relTensorP` (`jt_mulVec_pairVec`); from
  it `J̃` is balanced (`jt_balanced`), carries left multiplication (`jt_left`) and the right action of the
  second word to that of the cabled word (`jt_right`), and is associative (`jt_assoc`).
* `trace_passRightAct`: `Tr (c^{-1} (1 ⊗ R_z) c) = |Y| Tr R_z`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped BigOperators Kronecker

section Generic

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']

/-- **The multiplication map** `F(Y) ⊗ F(Y') → F(Y Y')`: `m ⊗ (e_t ⊗ y') ↦ (m · e_t) ⊗ y'`. -/
def jt (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (Y' : Type) [DecidableEq Y'] :
    Matrix (Λ × (Y × Y')) ((Λ × Y) × (Λ × Y')) 𝕜 :=
  Matrix.of fun p q => passRightAct A P (Pi.single q.2.1 1) (p.1, p.2.1) q.1 * if p.2.2 = q.2.2 then 1 else 0

/-- The passage carries the transported right action to right multiplication. -/
theorem passage_mul_passRightAct (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (z : Λ → 𝕜) :
    P.c * passRightAct A P z = ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A z) * P.c := by
  rw [passRightAct, ← Matrix.mul_assoc, ← Matrix.mul_assoc, P.c_cinv, Matrix.one_mul]

omit [DecidableEq Λ] in
/-- Entrywise formula for `(1 ⊗ S) Q`. -/
theorem one_kron_mul_apply' {C : Type} (S : Matrix Λ Λ 𝕜) (Q : Matrix (Y × Λ) C 𝕜)
    (y : Y) (s : Λ) (c : C) :
    (((1 : Matrix Y Y 𝕜) ⊗ₖ S) * Q) (y, s) c = ∑ s', S s s' * Q (y, s') c := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [kroneckerMap_apply, Matrix.one_apply, Finset.sum_ite_irrel]
omit [DecidableEq Λ] in
/-- Entrywise formula for `Q (1 ⊗ S)`. -/
theorem mul_one_kron_apply' {B : Type} (Q : Matrix B (Y × Λ) 𝕜) (S : Matrix Λ Λ 𝕜)
    (b : B) (y : Y) (s' : Λ) :
    (Q * ((1 : Matrix Y Y 𝕜) ⊗ₖ S)) b (y, s') = ∑ s, Q b (y, s) * S s s' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [kroneckerMap_apply, Matrix.one_apply, Finset.sum_ite_irrel]


omit [DecidableEq Λ] in
/-- Entrywise formula for a map acting on the second factor, followed by `Q`. -/
theorem onSecond_mul_apply' {B C D : Type} [Fintype C] (S : Matrix (Λ × B) (Λ × C) 𝕜)
    (Q : Matrix (Y × (Λ × C)) D 𝕜) (y : Y) (b : Λ × B) (d : D) :
    (onSecond Y S * Q) (y, b) d = ∑ q, S b q * Q (y, q) d := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [onSecond, Finset.sum_ite_irrel]

omit [DecidableEq Λ] [DecidableEq Y] [Fintype V] [DecidableEq V] in
/-- Entrywise formula for a map acting on the first factor, followed by `Q`. -/
theorem onFirst_mul_apply' {D : Type} (T : Matrix (Λ × V) (Y × Λ) 𝕜) (Q : Matrix (Y × (Λ × V')) D 𝕜)
    (i : Λ) (w : V) (w' : V') (d : D) :
    (onFirst T V' * Q) (i, (w, w')) d = ∑ y, ∑ s, T (i, w) (y, s) * Q (y, (s, w')) d := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single w']
  · simp [onFirst]
  · intro b _ hb; simp [onFirst, Ne.symm hb]
  · simp

/-- **The tensor rule followed by multiplication is multiplication followed by the tensor product.** -/
theorem tensorConj_mul_jt (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜) (PV : RefPassage Λ V 𝕜)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜)
    (hZ : RightLin A PY PV (atUnit A Z))
    (hX : ∀ x, (leftMulR A x ⊗ₖ (1 : Matrix V' V' 𝕜)) * atUnit A X =
      atUnit A X * (leftMulR A x ⊗ₖ (1 : Matrix Y' Y' 𝕜))) :
    tensorConj A PY Z X * jt A PY Y' = jt A PV V' * (atUnit A Z ⊗ₖ atUnit A X) := by
  set H := atUnit A Z * PY.cinv with hH
  set G := atUnit A X with hG
  -- right-linearity of `Z`, entrywise
  have E1 : ∀ r a b, ∑ y, ∑ s₂, ∑ s', H a (y, s₂) * A.mul s₂ (s', r) * PY.c (y, s') b =
      (passRightAct A PV (Pi.single r 1) * atUnit A Z) a b := by
    intro r a b
    rw [← hZ (Pi.single r 1), passRightAct]
    have e : atUnit A Z * (PY.cinv * ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A (Pi.single r 1)) * PY.c) =
        H * (((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A (Pi.single r 1)) * PY.c) := by
      rw [hH]; simp only [Matrix.mul_assoc]
    rw [e, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s₂ _ => ?_
    rw [one_kron_mul_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [rightMulR_single]; ring
  -- left multiplication passes `X`, entrywise
  have E2 : ∀ s₂ w' s' t x', ∑ s, G (s₂, w') (s, x') * A.mul s (s', t) =
      ∑ s₃, A.mul s₂ (s', s₃) * G (s₃, w') (t, x') := by
    intro s₂ w' s' t x'
    have h := congrFun (congrFun (hX (Pi.single s' 1)) (s₂, w')) (t, x')
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
    simp only [kroneckerMap_apply, Matrix.one_apply, leftMulR_single_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h.symm
  -- the passage then the transported right action
  have E3 : ∀ t y s p x, ∑ p₂, ∑ x₂, PY.c (y, s) (p₂, x₂) * passRightAct A PY (Pi.single t 1) (p₂, x₂) (p, x) =
      ∑ s', A.mul s (s', t) * PY.c (y, s') (p, x) := by
    intro t y s p x
    have h := congrFun (congrFun (passage_mul_passRightAct A PY (Pi.single t 1)) (y, s)) (p, x)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, one_kron_mul_apply'] at h
    simp only [rightMulR_single] at h
    exact h
  -- stage 1: the passage of the source, then multiplication
  have S1 : ∀ y s y'' p x t x', (passFirst PY Y' * jt A PY Y') (y, (s, y'')) ((p, x), (t, x')) =
      (if y'' = x' then 1 else 0) * ∑ s', A.mul s (s', t) * PY.c (y, s') (p, x) := by
    intro y s y'' p x t x'
    rw [Matrix.mul_apply, Fintype.sum_prod_type, ← E3]
    simp only [Fintype.sum_prod_type, passFirst, jt, Matrix.of_apply]
    by_cases h : y'' = x'
    · subst h
      simp only [ite_true, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_eq_single y'']
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · simp only [h, ite_false, zero_mul]
      refine Finset.sum_eq_zero fun p₂ _ => Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : y'' = b
      · subst hb; simp [h]
      · simp [hb]
  -- stage 2: `X` after it
  have S2 : ∀ y s₂ w' p x t x', (onSecond Y G * (passFirst PY Y' * jt A PY Y')) (y, (s₂, w')) ((p, x), (t, x')) =
      ∑ s₃, G (s₃, w') (t, x') * ∑ s', A.mul s₂ (s', s₃) * PY.c (y, s') (p, x) := by
    intro y s₂ w' p x t x'
    rw [onSecond_mul_apply', Fintype.sum_prod_type]
    simp only [S1]
    have e : ∀ s, ∑ y'', G (s₂, w') (s, y'') * ((if y'' = x' then 1 else 0) *
        ∑ s', A.mul s (s', t) * PY.c (y, s') (p, x)) =
        ∑ s', G (s₂, w') (s, x') * A.mul s (s', t) * PY.c (y, s') (p, x) := by
      intro s
      rw [Finset.sum_eq_single x']
      · simp [Finset.mul_sum, mul_assoc]
      · intro b _ hb; simp [hb]
      · simp
    simp only [e]
    rw [Finset.sum_comm]
    have e2 : ∀ s', ∑ s, G (s₂, w') (s, x') * A.mul s (s', t) * PY.c (y, s') (p, x) =
        ∑ s₃, A.mul s₂ (s', s₃) * G (s₃, w') (t, x') * PY.c (y, s') (p, x) := by
      intro s'
      rw [← Finset.sum_mul, ← Finset.sum_mul, E2]
    simp only [e2, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s₃ _ => Finset.sum_congr rfl fun s' _ => by ring
  ext ⟨i, w, w'⟩ ⟨⟨p, x⟩, ⟨t, x'⟩⟩
  have L1 : (tensorConj A PY Z X * jt A PY Y') (i, (w, w')) ((p, x), (t, x')) =
      ∑ s₃, G (s₃, w') (t, x') * (passRightAct A PV (Pi.single s₃ 1) * atUnit A Z) (i, w) (p, x) := by
    rw [tensorConj_eq, ← hH, ← hG, Matrix.mul_assoc, Matrix.mul_assoc, onFirst_mul_apply']
    simp only [S2, ← E1, Finset.mul_sum]
    calc ∑ y, ∑ s₂, ∑ s₃, ∑ s', H (i, w) (y, s₂) * (G (s₃, w') (t, x') * (A.mul s₂ (s', s₃) * PY.c (y, s') (p, x)))
        = ∑ y, ∑ s₃, ∑ s₂, ∑ s', H (i, w) (y, s₂) * (G (s₃, w') (t, x') * (A.mul s₂ (s', s₃) * PY.c (y, s') (p, x))) :=
          Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ s₃, ∑ y, ∑ s₂, ∑ s', H (i, w) (y, s₂) * (G (s₃, w') (t, x') * (A.mul s₂ (s', s₃) * PY.c (y, s') (p, x))) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun s₃ _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun s' _ => by ring
  have R1 : (jt A PV V' * (atUnit A Z ⊗ₖ atUnit A X)) (i, (w, w')) ((p, x), (t, x')) =
      ∑ s₃, G (s₃, w') (t, x') * (passRightAct A PV (Pi.single s₃ 1) * atUnit A Z) (i, w) (p, x) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, jt, Matrix.of_apply, kroneckerMap_apply, ← hG]
    have e : ∀ p₁ y₁ t₁, ∑ y₁', passRightAct A PV (Pi.single t₁ 1) (i, w) (p₁, y₁) *
        (if w' = y₁' then 1 else 0) * (atUnit A Z (p₁, y₁) (p, x) * G (t₁, y₁') (t, x')) =
        G (t₁, w') (t, x') * (passRightAct A PV (Pi.single t₁ 1) (i, w) (p₁, y₁) * atUnit A Z (p₁, y₁) (p, x)) := by
      intro p₁ y₁ t₁
      rw [Finset.sum_eq_single w']
      · simp; ring
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    simp only [e, Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
    calc ∑ p₁, ∑ y₁, ∑ t₁, G (t₁, w') (t, x') *
          (passRightAct A PV (Pi.single t₁ 1) (i, w) (p₁, y₁) * atUnit A Z (p₁, y₁) (p, x))
        = ∑ p₁, ∑ t₁, ∑ y₁, G (t₁, w') (t, x') *
          (passRightAct A PV (Pi.single t₁ 1) (i, w) (p₁, y₁) * atUnit A Z (p₁, y₁) (p, x)) :=
          Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [L1, R1]

end Generic

section Unitary

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {Y Y' : Type} [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y']

omit [DecidableEq Y] in
/-- The sum over the basis vectors of right multiplication times its adjoint is `m mᴴ`. -/
theorem sum_rightMulR_single (A : RegAlgebra Λ ℂ) :
    ∑ t, rightMulR A (Pi.single t 1) * (rightMulR A (Pi.single t 1))ᴴ = A.mul * A.mulᴴ := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, rightMulR_single,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The transported right actions of the coordinate vectors: `∑_t ρ(e_t) ρ(e_t)^* = 1`. -/
theorem sum_passRightAct_single (A : RegAlgebra Λ ℂ) (P : RefPassage Λ Y ℂ) (hA : A.mul * A.mulᴴ = 1)
    (hP : P.cinv = P.cᴴ) :
    ∑ t, passRightAct A P (Pi.single t 1) * (passRightAct A P (Pi.single t 1))ᴴ = 1 := by
  have hcc : P.c * P.cᴴ = 1 := by rw [← hP, P.c_cinv]
  have hcc' : P.cᴴ * P.c = 1 := by rw [← hP, P.cinv_c]
  have e : ∀ t, passRightAct A P (Pi.single t 1) * (passRightAct A P (Pi.single t 1))ᴴ =
      P.cinv * ((1 : Matrix Y Y ℂ) ⊗ₖ (rightMulR A (Pi.single t 1) * (rightMulR A (Pi.single t 1))ᴴ)) *
        P.cinvᴴ := by
    intro t
    rw [passRightAct, conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one]
    have : P.c * (P.cᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ (rightMulR A (Pi.single t 1))ᴴ) * P.cinvᴴ)) =
        ((1 : Matrix Y Y ℂ) ⊗ₖ (rightMulR A (Pi.single t 1))ᴴ) * P.cinvᴴ := by
      rw [← Matrix.mul_assoc, hcc, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [this, ← Matrix.mul_assoc ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A (Pi.single t 1)), ← mul_kronecker_mul,
      Matrix.one_mul]
  simp only [e]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← kronecker_sum', sum_rightMulR_single, hA, one_kronecker_one,
    Matrix.mul_one, hP, conjTranspose_conjTranspose, hcc']

/-- **The multiplication map is a coisometry** for a special algebra and a unitary passage. -/
theorem jt_mul_conjTranspose (A : RegAlgebra Λ ℂ) (P : RefPassage Λ Y ℂ) (hA : A.mul * A.mulᴴ = 1)
    (hP : P.cinv = P.cᴴ) : jt A P Y' * (jt A P Y')ᴴ = 1 := by
  have hS := sum_passRightAct_single A P hA hP
  ext ⟨i, w, w'⟩ ⟨j, v, v'⟩
  have h := congrFun (congrFun hS (i, w)) (j, v)
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type] at h
  have hx : ∀ a b : ℂ, ∑ x', a * (if w' = x' then 1 else 0) * star (b * if v' = x' then 1 else 0) =
      if w' = v' then a * star b else 0 := by
    intro a b
    by_cases hw : w' = v'
    · subst hw
      rw [Finset.sum_eq_single w']
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · simp
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hw)]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : w' = c
      · subst hc; simp [Ne.symm hw]
      · simp [hc]
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, jt, Matrix.of_apply, conjTranspose_apply, hx]
  by_cases hw : w' = v'
  · subst hw
    simp only [ite_true]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    simp only [Matrix.one_apply, Prod.mk.injEq, and_true] at h ⊢
    rw [← h]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
  · simp only [hw, ite_false, Finset.sum_const_zero]
    rw [Matrix.one_apply, ite_eq_right_iff.mpr (fun h' => absurd (congrArg (fun q => q.2.2) h') hw)]

end Unitary

section Actions

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

omit [DecidableEq Λ] in
/-- Entrywise formula for `Q (M ⊗ 1)`. -/
theorem mul_kron_one_apply_right {X A A' B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (Q : Matrix X (A × B) 𝕜) (M : Matrix A A' 𝕜) (x : X) (a' : A') (b : B) :
    (Q * (M ⊗ₖ (1 : Matrix B B 𝕜))) x (a', b) = ∑ a, Q x (a, b) * M a a' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hc; simp [hc]
  · simp

omit [DecidableEq Λ] in
/-- Entrywise formula for `Q (1 ⊗ N)`. -/
theorem mul_one_kron_apply_right {X A B B' : Type} [Fintype A] [DecidableEq A] [Fintype B]
    (Q : Matrix X (A × B) 𝕜) (N : Matrix B B' 𝕜) (x : X) (a : A) (b' : B') :
    (Q * ((1 : Matrix A A 𝕜) ⊗ₖ N)) x (a, b') = ∑ b, Q x (a, b) * N b b' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro c _ hc; simp [hc]
  · simp

/-- The right action of `R` on itself reverses products: `R_{e_t} R_a = R_{a e_t}`. -/
theorem rightMulR_single_mul (A : RegAlgebra Λ 𝕜) (hA : A.Assoc) (t : Λ) (a : Λ → 𝕜) :
    rightMulR A (Pi.single t 1) * rightMulR A a = ∑ t₂, leftMulR A a t₂ t • rightMulR A (Pi.single t₂ 1) := by
  ext i k
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, rightMulR_single]
  simp only [rightMulR, leftMulR, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.sum_comm).trans ((Finset.sum_congr rfl fun c _ => ?_).trans Finset.sum_comm)
  have h := hA i k c t
  calc ∑ b, A.mul i (b, t) * (A.mul b (k, c) * a c) = (∑ b, A.mul i (b, t) * A.mul b (k, c)) * a c := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (∑ t₂, A.mul i (k, t₂) * A.mul t₂ (c, t)) * a c := by rw [h]
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- The transported right action reverses products. -/
theorem passRightAct_single_mul (A : RegAlgebra Λ 𝕜) (hA : A.Assoc) (P : RefPassage Λ Y 𝕜) (t : Λ)
    (a : Λ → 𝕜) :
    passRightAct A P (Pi.single t 1) * passRightAct A P a =
      ∑ t₂, leftMulR A a t₂ t • passRightAct A P (Pi.single t₂ 1) := by
  unfold passRightAct
  have e : P.cinv * ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A (Pi.single t 1)) * P.c *
      (P.cinv * ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A a) * P.c) =
      P.cinv * ((1 : Matrix Y Y 𝕜) ⊗ₖ (rightMulR A (Pi.single t 1) * rightMulR A a)) * P.c := by
    rw [← Matrix.one_mul (1 : Matrix Y Y 𝕜), mul_kronecker_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P.c P.cinv, P.c_cinv, Matrix.one_mul]
  rw [e, rightMulR_single_mul A hA, kronecker_sum', Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun t₂ _ => ?_
  rw [kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- The product vector `v ⊗ v'`. -/
def pairVec {A B : Type} (v : A → 𝕜) (v' : B → 𝕜) : A × B → 𝕜 := fun q => v q.1 * v' q.2

omit [Fintype Λ] [DecidableEq Λ] in
/-- A Kronecker product applied to a product vector is the product of the images. -/
theorem kron_mulVec_pairVec {A A' B B' : Type} [Fintype A'] [Fintype B'] (M : Matrix A A' 𝕜)
    (N : Matrix B B' 𝕜) (v : A' → 𝕜) (v' : B' → 𝕜) :
    (M ⊗ₖ N) *ᵥ pairVec v v' = pairVec (M *ᵥ v) (N *ᵥ v') := by
  funext q
  simp only [Matrix.mulVec, dotProduct, pairVec, kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype Λ] [DecidableEq Λ] in
/-- The product of two basis vectors is the basis vector of the pair. -/
theorem pairVec_single {A B : Type} [DecidableEq A] [DecidableEq B] (a : A) (b : B) :
    pairVec (Pi.single a (1 : 𝕜)) (Pi.single b 1) = Pi.single (a, b) 1 := by
  funext q
  by_cases h1 : q.1 = a
  · by_cases h2 : q.2 = b
    · have : q = (a, b) := Prod.ext h1 h2
      subst this; simp [pairVec]
    · have : q ≠ (a, b) := fun h => h2 (by rw [h])
      simp [pairVec, Pi.single_apply, h2, this]
  · have : q ≠ (a, b) := fun h => h1 (by rw [h])
    simp [pairVec, Pi.single_apply, h1, this]

omit [Fintype Λ] [DecidableEq Λ] in
/-- Matrices agreeing on the products of coordinate vectors are equal. -/
theorem matrix_ext_pairVec {X A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {M N : Matrix X (A × B) 𝕜}
    (h : ∀ a b, M *ᵥ pairVec (Pi.single a 1) (Pi.single b 1) = N *ᵥ pairVec (Pi.single a 1) (Pi.single b 1)) :
    M = N := by
  ext x ⟨a, b⟩
  have := congrFun (h a b) x
  rwa [pairVec_single, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at this

/-- **The multiplication map on product vectors is the relative tensor product.** -/
theorem jt_mulVec_pairVec (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (v : Λ × Y → 𝕜)
    (v' : Λ × Y' → 𝕜) : jt A P Y' *ᵥ pairVec v v' = relTensorP A P v v' := by
  funext ⟨i, w, w'⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, jt, pairVec, relTensorP, Matrix.of_apply]
  have inner : ∀ p x t, ∑ x', passRightAct A P (Pi.single t 1) (i, w) (p, x) * (if w' = x' then 1 else 0) *
      (v (p, x) * v' (t, x')) = passRightAct A P (Pi.single t 1) (i, w) (p, x) * v (p, x) * v' (t, w') := by
    intro p x t
    rw [Finset.sum_eq_single w']
    · simp; ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  simp only [inner, Finset.sum_mul]
  exact (Finset.sum_congr rfl fun p _ => Finset.sum_comm).trans Finset.sum_comm

/-- **The multiplication map is balanced.** -/
theorem jt_balanced (A : RegAlgebra Λ 𝕜) (hA : A.Assoc) (P : RefPassage Λ Y 𝕜) (a : Λ → 𝕜) :
    jt A P Y' * (passRightAct A P a ⊗ₖ (1 : Matrix (Λ × Y') (Λ × Y') 𝕜)) =
      jt A P Y' * ((1 : Matrix (Λ × Y) (Λ × Y) 𝕜) ⊗ₖ (leftMulR A a ⊗ₖ (1 : Matrix Y' Y' 𝕜))) := by
  apply matrix_ext_pairVec
  intro c₁ c₂
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_pairVec, kron_mulVec_pairVec,
    Matrix.one_mulVec, Matrix.one_mulVec, jt_mulVec_pairVec, jt_mulVec_pairVec]
  funext ⟨i, w, w'⟩
  simp only [relTensorP, Matrix.mulVec_mulVec, passRightAct_single_mul A hA, Matrix.sum_mulVec,
    Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, kron_one_right_mulVec,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The multiplication map carries left multiplication**, when left multiplication passes the word. -/
theorem jt_left (A : RegAlgebra Λ 𝕜) (hA : A.Assoc) (P : RefPassage Λ Y 𝕜) (hP : P.PassLeft A)
    (x₀ : Λ → 𝕜) :
    jt A P Y' * ((leftMulR A x₀ ⊗ₖ (1 : Matrix Y Y 𝕜)) ⊗ₖ (1 : Matrix (Λ × Y') (Λ × Y') 𝕜)) =
      (leftMulR A x₀ ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') 𝕜)) * jt A P Y' := by
  apply matrix_ext_pairVec
  intro c₁ c₂
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_pairVec, Matrix.one_mulVec,
    jt_mulVec_pairVec, jt_mulVec_pairVec]
  funext ⟨i, w, w'⟩
  have hc : ∀ t, passRightAct A P (Pi.single t 1) *ᵥ ((leftMulR A x₀ ⊗ₖ (1 : Matrix Y Y 𝕜)) *ᵥ Pi.single c₁ 1) =
      (leftMulR A x₀ ⊗ₖ (1 : Matrix Y Y 𝕜)) *ᵥ (passRightAct A P (Pi.single t 1) *ᵥ Pi.single c₁ 1) := by
    intro t
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, leftMul_comm_rightAct A hA P hP x₀]
  rw [kron_one_right_mulVec]
  simp only [relTensorP, hc, kron_one_right_mulVec, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

/-- **The multiplication map carries the right action of the second word** to that of the joined word. -/
theorem jt_right (A : RegAlgebra Λ 𝕜) (hA : A.Assoc) (P : RefPassage Λ Y 𝕜) (P' : RefPassage Λ Y' 𝕜)
    (hP' : P'.PassLeft A) (z : Λ → 𝕜) :
    jt A P Y' * ((1 : Matrix (Λ × Y) (Λ × Y) 𝕜) ⊗ₖ passRightAct A P' z) =
      passRightAct A (P.cable P') z * jt A P Y' := by
  apply matrix_ext_pairVec
  intro c₁ c₂
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_pairVec, Matrix.one_mulVec,
    jt_mulVec_pairVec, jt_mulVec_pairVec, passRightAct_cable_relTensorP A hA P P' hP']

/-- **The multiplication maps are associative** across the cabled passage. -/
theorem jt_assoc {Y'' : Type} [Fintype Y''] [DecidableEq Y''] (A : RegAlgebra Λ 𝕜) (hA : A.Assoc)
    (P : RefPassage Λ Y 𝕜) (P' : RefPassage Λ Y' 𝕜) (hP' : P'.PassLeft A) :
    (jt A (P.cable P') Y'' * (jt A P Y' ⊗ₖ (1 : Matrix (Λ × Y'') (Λ × Y'') 𝕜))).submatrix
        (fun q : Λ × (Y × (Y' × Y'')) => (q.1, ((q.2.1, q.2.2.1), q.2.2.2)))
        (fun c : (Λ × Y) × ((Λ × Y') × (Λ × Y'')) => ((c.1, c.2.1), c.2.2)) =
      jt A P (Y' × Y'') * ((1 : Matrix (Λ × Y) (Λ × Y) 𝕜) ⊗ₖ jt A P' Y'') := by
  ext ⟨p, y, w, w'⟩ ⟨c₁, c₂, c₃⟩
  simp only [Matrix.submatrix_apply]
  have hl := congrFun (Matrix.mulVec_single_one (jt A (P.cable P') Y'' * (jt A P Y' ⊗ₖ
    (1 : Matrix (Λ × Y'') (Λ × Y'') 𝕜))) ((c₁, c₂), c₃)) (p, ((y, w), w'))
  have hr := congrFun (Matrix.mulVec_single_one (jt A P (Y' × Y'') *
    ((1 : Matrix (Λ × Y) (Λ × Y) 𝕜) ⊗ₖ jt A P' Y'')) (c₁, (c₂, c₃))) (p, (y, (w, w')))
  rw [Matrix.col_apply] at hl hr
  rw [← hl, ← hr, ← pairVec_single (c₁, c₂) c₃, ← pairVec_single c₁ c₂, ← pairVec_single c₁ (c₂, c₃),
    ← pairVec_single c₂ c₃,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_pairVec, kron_mulVec_pairVec,
    Matrix.one_mulVec, Matrix.one_mulVec, jt_mulVec_pairVec, jt_mulVec_pairVec, jt_mulVec_pairVec,
    jt_mulVec_pairVec]
  exact relTensorP_assoc A hA P P' hP' _ _ _ p y w w'

end Actions

end SymPlGH.Evaluation.Odd.Record
