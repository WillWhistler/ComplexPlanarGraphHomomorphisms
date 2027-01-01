module

public import SymPlGH.Evaluation.Odd.Record.Words
public import SymPlGH.Evaluation.Odd.Record.LiftedTerm

/-!
# The right action on an opened letter

Lemma 13.19: the passage `c_Y : R ⊗ Y → Y ⊗ R` gives `F(Y) = R ⊗ Y` its right
action, the right multiplication on `R` transported through the passage, and the product law
(1) says that left multiplication on `R ⊗ Y` passes `Y` as an operator of left-multiplication
type on `Y ⊗ R`.

* `rightMulR A z`, `leftMulR A x`: right and left multiplication on `R`.
* `passRightAct A P z = c_Y^{-1} (I ⊗ R_z) c_Y`: right multiplication by `z` on `F(Y)`.
* `LeftType A T`: an operator on `Y ⊗ R` whose entries are `∑_t w(y', y, t) m_v(t, s)`, a sum
  of `E_{y' y} ⊗ L_t`.
* `RefPassage.PassLeft A P`: the product law (1) in operator form, `c_Y (L_x ⊗ I) = K c_Y` with
  `K` of left-multiplication type.
* `leftType_comm_rightMul`: operators of left-multiplication type commute with `I ⊗ R_z`
  (associativity).
* `leftMul_comm_rightAct`: under the product law, left multiplication on `F(Y)` commutes with the
  right action.
* `passLeft_wordPassageAt`, `passUnit_wordPassageAt`: the product law and the unit law for the passage through a word
  at a lift (`wordPassageAt`, every letter at its own lift); the words of one passage are their case.
* `tensorConjAt_eq`, `rightLin_tensorConjAt`: the tensor rule with the left word passed forward and back at two lifts
  (`tensorConjAt`, Lemma 13.25 in global coordinates) as a product of three matrices, and it keeps
  right-linearity; the tensor rule of one passage is the case of equal passages.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped BigOperators Kronecker

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- Right multiplication by `z` on `R`. -/
def rightMulR (A : RegAlgebra Λ 𝕜) (z : Λ → 𝕜) : Matrix Λ Λ 𝕜 :=
  Matrix.of fun i a => ∑ b, A.mul i (a, b) * z b

/-- Left multiplication by `x` on `R`. -/
def leftMulR (A : RegAlgebra Λ 𝕜) (x : Λ → 𝕜) : Matrix Λ Λ 𝕜 :=
  Matrix.of fun i b => ∑ a, A.mul i (a, b) * x a

/-- **The right action** of `z` on `F(Y)`: right multiplication on `R` transported through the
passage, `c_Y^{-1} (I ⊗ R_z) c_Y`. -/
def passRightAct (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (z : Λ → 𝕜) : Matrix (Λ × Y) (Λ × Y) 𝕜 :=
  P.cinv * ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A z) * P.c

/-- **Operators of left-multiplication type** on `Y ⊗ R`: entries `∑_t w(y', y, t) m_v(t, s)`,
that is `∑ w(y', y, t) E_{y' y} ⊗ L_t`. -/
def LeftType (A : RegAlgebra Λ 𝕜) (T : Matrix (Y × Λ) (Y × Λ) 𝕜) : Prop :=
  ∃ w : Y → Y → Λ → 𝕜, ∀ y' v y s, T (y', v) (y, s) = ∑ t, w y' y t * A.mul v (t, s)

/-- **The product law of Lemma 13.19** in operator form: left multiplication on `R ⊗ Y`
passes `Y` as an operator of left-multiplication type. -/
def RefPassage.PassLeft (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) : Prop :=
  ∀ x, ∃ K : Matrix (Y × Λ) (Y × Λ) 𝕜, LeftType A K ∧
    P.c * (leftMulR A x ⊗ₖ (1 : Matrix Y Y 𝕜)) = K * P.c

/-- Associativity of a regular algebra, in coordinates. -/
def RegAlgebra.Assoc (A : RegAlgebra Λ 𝕜) : Prop :=
  ∀ i a b c, ∑ t, A.mul i (t, c) * A.mul t (a, b) = ∑ t, A.mul i (a, t) * A.mul t (b, c)

/-- Entries of `T (I ⊗ N)`. -/
theorem mul_one_kron_apply {P : Type} {Z Q Q' : Type} [Fintype Z] [DecidableEq Z] [Fintype Q]
    (T : Matrix P (Z × Q) 𝕜) (N : Matrix Q Q' 𝕜) (p : P) (z : Z) (q : Q') :
    (T * ((1 : Matrix Z Z 𝕜) ⊗ₖ N)) p (z, q) = ∑ q', T p (z, q') * N q' q := by
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single z]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- Entries of `(I ⊗ N) T`. -/
theorem one_kron_mul_apply {P : Type} {Z Q Q' : Type} [Fintype Z] [DecidableEq Z] [Fintype Q']
    (N : Matrix Q Q' 𝕜) (T : Matrix (Z × Q') P 𝕜) (z : Z) (q : Q) (p : P) :
    (((1 : Matrix Z Z 𝕜) ⊗ₖ N) * T) (z, q) p = ∑ q', N q q' * T (z, q') p := by
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single z]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- **Operators of left-multiplication type commute with `I ⊗ R_z`.** -/
theorem leftType_comm_rightMul (A : RegAlgebra Λ 𝕜) (hA : A.Assoc) {T : Matrix (Y × Λ) (Y × Λ) 𝕜}
    (hT : LeftType A T) (z : Λ → 𝕜) :
    T * ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A z) = ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A z) * T := by
  obtain ⟨w, hw⟩ := hT
  ext ⟨y', v⟩ ⟨y, s⟩
  rw [mul_one_kron_apply, one_kron_mul_apply]
  simp only [hw, rightMulR, Matrix.of_apply]
  -- `∑_{s'} (∑_t w m_v(t, s')) (∑_b m_{s'}(s, b) z_b) = ∑_{v'} (∑_b m_v(v', b) z_b) ∑_t w m_{v'}(t, s)`
  have key : ∀ t b, ∑ s', A.mul v (t, s') * A.mul s' (s, b) =
      ∑ v', A.mul v (v', b) * A.mul v' (t, s) := fun t b => (hA v t s b).symm
  calc ∑ s', (∑ t, w y' y t * A.mul v (t, s')) * ∑ b, A.mul s' (s, b) * z b
        = ∑ t, ∑ b, w y' y t * z b * ∑ s', A.mul v (t, s') * A.mul s' (s, b) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          conv_lhs => rw [Finset.sum_comm]
          conv_lhs => enter [2, t]; rw [Finset.sum_comm]
          conv_lhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t, ∑ b, w y' y t * z b * ∑ v', A.mul v (v', b) * A.mul v' (t, s) := by
          simp only [key]
    _ = ∑ v', (∑ b, A.mul v (v', b) * z b) * ∑ t, w y' y t * A.mul v' (t, s) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          conv_lhs => rw [Finset.sum_comm]
          conv_lhs => enter [2, b]; rw [Finset.sum_comm]
          conv_lhs => rw [Finset.sum_comm]
          conv_lhs => enter [2, v']; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring

/-- **Left multiplication commutes with the right action** under the product law. -/
theorem leftMul_comm_rightAct (A : RegAlgebra Λ 𝕜) (hA : A.Assoc) (P : RefPassage Λ Y 𝕜)
    (hP : P.PassLeft A) (x z : Λ → 𝕜) :
    (leftMulR A x ⊗ₖ (1 : Matrix Y Y 𝕜)) * passRightAct A P z =
      passRightAct A P z * (leftMulR A x ⊗ₖ (1 : Matrix Y Y 𝕜)) := by
  obtain ⟨K, hK, hc⟩ := hP x
  -- `L ⊗ I = c^{-1} K c`
  have hL : (leftMulR A x ⊗ₖ (1 : Matrix Y Y 𝕜)) = P.cinv * K * P.c := by
    rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, P.cinv_c, Matrix.one_mul]
  have hcomm := leftType_comm_rightMul A hA hK z
  rw [hL, passRightAct]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P.c P.cinv, P.c_cinv, Matrix.one_mul, ← Matrix.mul_assoc K, hcomm,
    Matrix.mul_assoc, ← Matrix.mul_assoc P.c P.cinv, P.c_cinv, Matrix.one_mul]

/-- **The product law in coordinates gives the operator form**: if
`c(x y'' ⊗ y) = (I ⊗ m)(c ⊗ I)(x ⊗ c(y'' ⊗ y))`, left multiplication passes as an operator of
left-multiplication type. -/
theorem passLeft_of_passMul (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜)
    (hP : ∀ y' v x y y'', ∑ t, P.c (y', v) (t, y) * A.mul t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, P.c (y₁, s) (y'', y) * P.c (y', t) (x, y₁) * A.mul v (t, s)) :
    P.PassLeft A := by
  intro x
  refine ⟨Matrix.of fun p q => ∑ t, (∑ a, x a * P.c (p.1, t) (a, q.1)) * A.mul p.2 (t, q.2),
    ⟨fun y' y t => ∑ a, x a * P.c (y', t) (a, y), fun y' v y s => rfl⟩, ?_⟩
  ext ⟨y', v⟩ ⟨s, y⟩
  have lhs : (P.c * (leftMulR A x ⊗ₖ (1 : Matrix Y Y 𝕜))) (y', v) (s, y) =
      ∑ t, P.c (y', v) (t, y) * ∑ a, A.mul t (a, s) * x a := by
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      leftMulR, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  rw [lhs]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply]
  calc ∑ t, P.c (y', v) (t, y) * ∑ a, A.mul t (a, s) * x a
        = ∑ a, x a * ∑ t, P.c (y', v) (t, y) * A.mul t (a, s) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, x a * ∑ y₁, ∑ s', ∑ t', P.c (y₁, s') (s, y) * P.c (y', t') (a, y₁) * A.mul v (t', s') := by
          simp only [hP y' v _ y s]
    _ = ∑ y₁, ∑ s', (∑ t', (∑ a, x a * P.c (y', t') (a, y₁)) * A.mul v (t', s')) *
          P.c (y₁, s') (s, y) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          conv_lhs => rw [Finset.sum_comm]
          conv_lhs => enter [2, y₁]; rw [Finset.sum_comm]
          conv_lhs => enter [2, y₁, 2, s']; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Entries of `T (N ⊗ I)`. -/
theorem mul_kron_one_apply' {P Q Q' Z : Type} [Fintype Q] [Fintype Z] [DecidableEq Z]
    (T : Matrix P (Q × Z) 𝕜) (N : Matrix Q Q' 𝕜) (p : P) (q : Q') (z : Z) :
    (T * (N ⊗ₖ (1 : Matrix Z Z 𝕜))) p (q, z) = ∑ q', T p (q', z) * N q' q := by
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Left multiplication by a basis vector has entries of the regular product. -/
theorem leftMulR_single (A : RegAlgebra Λ 𝕜) (t₂ t s : Λ) :
    leftMulR A (Pi.single t₂ 1) t s = A.mul t (t₂, s) := by
  simp [leftMulR, Pi.single_apply]

/-- **The product law for two letters in succession** (Lemma 13.19: in passing two factors
through two letters the middle two passages are disjoint). -/
theorem passLeft_cable (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (P' : RefPassage Λ Y' 𝕜)
    (hP : P.PassLeft A) (hP' : P'.PassLeft A) : (P.cable P').PassLeft A := by
  intro x
  obtain ⟨K, ⟨w, hw⟩, hc⟩ := hP x
  choose K' hK' hc' using hP'
  choose w' hw' using hK'
  refine ⟨Matrix.of fun p q => ∑ t₃, (∑ t₂, w p.1.1 q.1.1 t₂ * w' (Pi.single t₂ 1) p.1.2 q.1.2 t₃) *
      A.mul p.2 (t₃, q.2), ⟨fun p q t₃ => ∑ t₂, w p.1 q.1 t₂ * w' (Pi.single t₂ 1) p.2 q.2 t₃,
      fun _ _ _ _ => rfl⟩, ?_⟩
  ext ⟨⟨y, y'⟩, v⟩ ⟨s, ⟨z, z'⟩⟩
  rw [mul_kron_one_apply']
  simp only [RefPassage.cable_c_apply]
  -- the entry of `c (L_x ⊗ I)` and of `c' (L_{t₂} ⊗ I)`
  have e1 : ∀ t, ∑ u, P.c (y, t) (u, z) * leftMulR A x u s =
      ∑ y₁, ∑ s₁, (∑ t₂, w y y₁ t₂ * A.mul t (t₂, s₁)) * P.c (y₁, s₁) (s, z) := by
    intro t
    have h := congrFun (congrFun hc (y, t)) (s, z)
    rw [mul_kron_one_apply'] at h
    rw [h]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, hw]
  have e2 : ∀ t₂ s₁, ∑ t, A.mul t (t₂, s₁) * P'.c (y', v) (t, z') =
      ∑ y₁', ∑ s₂, (∑ t₃, w' (Pi.single t₂ 1) y' y₁' t₃ * A.mul v (t₃, s₂)) * P'.c (y₁', s₂) (s₁, z') := by
    intro t₂ s₁
    have h := congrFun (congrFun (hc' (Pi.single t₂ 1)) (y', v)) (s₁, z')
    rw [mul_kron_one_apply'] at h
    simp only [leftMulR_single] at h
    rw [show ∑ t, A.mul t (t₂, s₁) * P'.c (y', v) (t, z') =
      ∑ t, P'.c (y', v) (t, z') * A.mul t (t₂, s₁) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, h]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, hw']
  calc ∑ u, (∑ t, P.c (y, t) (u, z) * P'.c (y', v) (t, z')) * leftMulR A x u s
        = ∑ t, (∑ u, P.c (y, t) (u, z) * leftMulR A x u s) * P'.c (y', v) (t, z') := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t, (∑ y₁, ∑ s₁, (∑ t₂, w y y₁ t₂ * A.mul t (t₂, s₁)) * P.c (y₁, s₁) (s, z)) *
          P'.c (y', v) (t, z') := by simp only [e1]
    _ = ∑ y₁, ∑ s₁, ∑ t₂, w y y₁ t₂ * P.c (y₁, s₁) (s, z) *
          ∑ t, A.mul t (t₂, s₁) * P'.c (y', v) (t, z') := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          conv_lhs => rw [Finset.sum_comm]
          conv_lhs => enter [2, y₁]; rw [Finset.sum_comm]
          conv_lhs => enter [2, y₁, 2, s₁]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ y₁, ∑ s₁, ∑ t₂, w y y₁ t₂ * P.c (y₁, s₁) (s, z) *
          ∑ y₁', ∑ s₂, (∑ t₃, w' (Pi.single t₂ 1) y' y₁' t₃ * A.mul v (t₃, s₂)) *
            P'.c (y₁', s₂) (s₁, z') := by simp only [e2]
    _ = _ := by
          simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
            RefPassage.cable_c_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          conv_lhs => rw [Finset.sum_comm]
          conv_lhs => enter [2, a]; rw [Finset.sum_comm]
          conv_lhs => enter [2, a, 2, b]; rw [Finset.sum_comm]
          conv_lhs => enter [2, a, 2, b, 2, c]; rw [Finset.sum_comm]
          conv_lhs => rw [Finset.sum_comm]
          conv_lhs => enter [2, a]; rw [Finset.sum_comm]
          conv_lhs => enter [2, a, 2, b]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring

/-- The trivial passage of the empty word satisfies the product law. -/
theorem passLeft_trivial (A : RegAlgebra Λ 𝕜) : (RefPassage.trivial Λ 𝕜).PassLeft A := by
  intro x
  refine ⟨Matrix.of fun p q => leftMulR A x p.2 q.2,
    ⟨fun _ _ t => x t, fun _ v _ s => by
      simp only [Matrix.of_apply, leftMulR]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩, ?_⟩
  ext ⟨u, v⟩ ⟨s, w⟩
  rw [mul_kron_one_apply']
  simp only [RefPassage.trivial, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
    Fintype.sum_unique]
  simp

/-- **The product law for a word at a lift** (Lemma 13.19), from that of its letters at their lifts. -/
theorem passLeft_wordPassageAt {n : ℕ} {dim : Fin n → ℕ} {H : Type} [Group H] (σ : Fin n → H)
    (A : RegAlgebra Λ 𝕜) (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜) (hP : ∀ l a, (P l a).PassLeft A) :
    ∀ w l, (wordPassageAt σ P w l).PassLeft A
  | [], _ => passLeft_trivial A
  | a :: w, l => passLeft_cable A (P l a) (wordPassageAt σ P w (σ a * l)) (hP l a)
      (passLeft_wordPassageAt σ A P hP w (σ a * l))

/-- **The product law for a word** (Lemma 13.19), from that of its letters. -/
theorem passLeft_word {n : ℕ} {dim : Fin n → ℕ} (A : RegAlgebra Λ 𝕜)
    (P : ∀ a, RefPassage Λ (Fin (dim a)) 𝕜) (hP : ∀ a, (P a).PassLeft A) (w : List (Fin n)) :
    (wordPassage P w).PassLeft A := by
  rw [← wordPassageAt_const (fun _ => (1 : Unit)) P w ()]
  exact passLeft_wordPassageAt (fun _ => (1 : Unit)) A (fun _ => P) (fun _ => hP) w ()

/-! ## Right-linear maps -/

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- **Right-linear maps** `F(Y) → F(V)`: they intertwine the right actions. -/
def RightLin (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜) (PV : RefPassage Λ V 𝕜)
    (X : Matrix (Λ × V) (Λ × Y) 𝕜) : Prop :=
  ∀ z, X * passRightAct A PY z = passRightAct A PV z * X

/-- **Completed coupons are right-linear** (Lemma 13.25: `c_V^{-1}(f ⊗ I)c_Y` commutes with the
transported right multiplication). -/
theorem rightLin_conjugate (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜) (PV : RefPassage Λ V 𝕜)
    (f : Matrix V Y 𝕜) : RightLin A PY PV (conjugate PY PV f) := by
  intro z
  have hcomm : (f ⊗ₖ (1 : Matrix Λ Λ 𝕜)) * ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A z) =
      ((1 : Matrix V V 𝕜) ⊗ₖ rightMulR A z) * (f ⊗ₖ (1 : Matrix Λ Λ 𝕜)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  unfold conjugate passRightAct
  calc PV.cinv * (f ⊗ₖ 1) * PY.c * (PY.cinv * (1 ⊗ₖ rightMulR A z) * PY.c)
        = PV.cinv * ((f ⊗ₖ 1) * (1 ⊗ₖ rightMulR A z)) * PY.c := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc PY.c PY.cinv, PY.c_cinv, Matrix.one_mul]
    _ = PV.cinv * ((1 ⊗ₖ rightMulR A z) * (f ⊗ₖ 1)) * PY.c := by rw [hcomm]
    _ = PV.cinv * (1 ⊗ₖ rightMulR A z) * PV.c * (PV.cinv * (f ⊗ₖ 1) * PY.c) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc PV.c PV.cinv, PV.c_cinv, Matrix.one_mul]

/-- Composites of right-linear maps are right-linear. -/
theorem RightLin.mul {A : RegAlgebra Λ 𝕜} {PY : RefPassage Λ Y 𝕜} {PV : RefPassage Λ V 𝕜}
    {PW : RefPassage Λ W 𝕜} {Z : Matrix (Λ × W) (Λ × V) 𝕜} {X : Matrix (Λ × V) (Λ × Y) 𝕜}
    (hZ : RightLin A PV PW Z) (hX : RightLin A PY PV X) : RightLin A PY PW (Z * X) := by
  intro z
  rw [Matrix.mul_assoc, hX z, ← Matrix.mul_assoc, hZ z, Matrix.mul_assoc]

/-- Entries of `(N ⊗ I) T`. -/
theorem kron_one_mul_apply'' {P P' Q Z : Type} [Fintype P'] [Fintype Z] [DecidableEq Z]
    (N : Matrix P P' 𝕜) (T : Matrix (P' × Z) Q 𝕜) (p : P) (z : Z) (q : Q) :
    ((N ⊗ₖ (1 : Matrix Z Z 𝕜)) * T) (p, z) q = ∑ p', N p p' * T (p', z) q := by
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The commutant of the right multiplications consists of left multiplications**: an
operator `Y ⊗ R → V ⊗ R` commuting with every `I ⊗ R_z` is `∑ w(v, y, t) E_{v y} ⊗ L_t`, with
`w(v, y, t)` its entry at `y ⊗ 1`. -/
theorem eq_leftType_of_comm_rightMul (A : RegAlgebra Λ 𝕜) {T : Matrix (V × Λ) (Y × Λ) 𝕜}
    (hT : ∀ z, T * ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A z) = ((1 : Matrix V V 𝕜) ⊗ₖ rightMulR A z) * T)
    (v : V) (a : Λ) (y : Y) (b : Λ) :
    T (v, a) (y, b) = ∑ t, (∑ u, A.unit u * T (v, t) (y, u)) * A.mul a (t, b) := by
  have h : ∀ u, A.unit u * (T * ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A (Pi.single b 1))) (v, a) (y, u) =
      A.unit u * (((1 : Matrix V V 𝕜) ⊗ₖ rightMulR A (Pi.single b 1)) * T) (v, a) (y, u) := by
    intro u; rw [hT]
  have hsum := Finset.sum_congr rfl fun u (_ : u ∈ Finset.univ) => h u
  simp only [mul_one_kron_apply, one_kron_mul_apply, rightMulR, Matrix.of_apply, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  -- left side: `∑_u 1_u ∑_s T(a, s) m_s(u, b) = T(a, b)`
  have lhs : ∑ u, A.unit u * ∑ s, T (v, a) (y, s) * A.mul s (u, b) = T (v, a) (y, b) := by
    rw [show ∑ u, A.unit u * ∑ s, T (v, a) (y, s) * A.mul s (u, b) =
        ∑ s, T (v, a) (y, s) * ∑ u, A.unit u * A.mul s (u, b) by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring]
    simp only [A.unit_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← lhs, hsum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Left multiplication type passes operators commuting with left multiplication.** -/
theorem leftType_pass {V' Y' : Type} [Fintype V'] [Fintype Y'] [DecidableEq V'] [DecidableEq Y']
    (A : RegAlgebra Λ 𝕜) {S : Matrix (Λ × V') (Λ × Y') 𝕜}
    (hS : ∀ x, (leftMulR A x ⊗ₖ (1 : Matrix V' V' 𝕜)) * S = S * (leftMulR A x ⊗ₖ (1 : Matrix Y' Y' 𝕜)))
    (w : Λ → 𝕜) (a : Λ) (v' : V') (b : Λ) (y' : Y') :
    ∑ a', (∑ t, w t * A.mul a (t, a')) * S (a', v') (b, y') =
      ∑ a', S (a, v') (a', y') * ∑ t, w t * A.mul a' (t, b) := by
  have h : ∀ t, ((leftMulR A (Pi.single t 1) ⊗ₖ (1 : Matrix V' V' 𝕜)) * S) (a, v') (b, y') =
      (S * (leftMulR A (Pi.single t 1) ⊗ₖ (1 : Matrix Y' Y' 𝕜))) (a, v') (b, y') := by
    intro t; rw [hS]
  simp only [kron_one_mul_apply'', mul_kron_one_apply', leftMulR_single] at h
  calc ∑ a', (∑ t, w t * A.mul a (t, a')) * S (a', v') (b, y')
        = ∑ t, w t * ∑ a', A.mul a (t, a') * S (a', v') (b, y') := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t, w t * ∑ a', S (a, v') (a', y') * A.mul a' (t, b) := by simp only [h]
    _ = ∑ a', S (a, v') (a', y') * ∑ t, w t * A.mul a' (t, b) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Entries of the right action. -/
theorem rightAct_apply (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (z : Λ → 𝕜) (p q : Λ × Y) :
    passRightAct A P z p q = ∑ y₁, ∑ t₁, ∑ t₂, P.cinv p (y₁, t₁) * rightMulR A z t₁ t₂ * P.c (y₁, t₂) q := by
  rw [passRightAct, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [mul_one_kron_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **The right action on a word of two letters**: `r_{YY'}(z) = (c_Y^{-1} ⊗ I)(I ⊗ r_{Y'}(z))(c_Y ⊗ I)`,
in coordinates. -/
theorem rightAct_cable_apply (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (P' : RefPassage Λ Y' 𝕜)
    (z : Λ → 𝕜) (u : Λ) (w : Y) (w' : Y') (b : Λ) (y : Y) (y' : Y') :
    passRightAct A (P.cable P') z (u, (w, w')) (b, (y, y')) =
      ∑ y₁, ∑ s, ∑ s', P.cinv (u, w) (y₁, s) * passRightAct A P' z (s, w') (s', y') *
        P.c (y₁, s') (b, y) := by
  simp only [rightAct_apply, Fintype.sum_prod_type, RefPassage.cable_c_apply,
    RefPassage.cable_cinv_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  conv_lhs => enter [2, a, 2, b, 2, c]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a, 2, b]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, a, 2, b, 2, c]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a, 2, b]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

/-- `∑_i f_i ∑_k g_{i k} = ∑_k ∑_i f_i g_{i k}`. -/
theorem sum_mul_sum_swap' {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → 𝕜) (g : ι → κ → 𝕜) :
    ∑ i, f i * ∑ k, g i k = ∑ k, ∑ i, f i * g i k := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-! ### The unit law and the right action in the text's form -/

/-- **The unit law of a passage** (Lemma 13.19, unit flip): `c(1 ⊗ y) = y ⊗ 1`. -/
def RefPassage.PassUnit (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) : Prop :=
  ∀ y' v y, ∑ u, A.unit u * P.c (y', v) (u, y) = if y' = y then A.unit v else 0

/-- The trivial passage passes the unit. -/
theorem passUnit_trivial (A : RegAlgebra Λ 𝕜) : (RefPassage.trivial Λ 𝕜).PassUnit A := by
  intro _ v _
  simp [RefPassage.trivial]

/-- The cable of two passages passing the unit passes the unit. -/
theorem passUnit_cable (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (P' : RefPassage Λ Y' 𝕜)
    (hP : P.PassUnit A) (hP' : P'.PassUnit A) : (P.cable P').PassUnit A := by
  intro ⟨y, y'⟩ v ⟨z, z'⟩
  simp only [RefPassage.cable_c_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ t, ∑ u, A.unit u * (P.c (y, t) (u, z) * P'.c (y', v) (t, z')) =
      (if y = z then A.unit t else 0) * P'.c (y', v) (t, z') := by
    intro t
    rw [← hP y t z, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [h, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.injEq]
  rw [hP' y' v z']
  by_cases hy : y = z <;> by_cases hy' : y' = z' <;> simp [hy, hy']

/-- **The unit law for a word at a lift**, from that of its letters at their lifts. -/
theorem passUnit_wordPassageAt {n : ℕ} {dim : Fin n → ℕ} {H : Type} [Group H] (σ : Fin n → H)
    (A : RegAlgebra Λ 𝕜) (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜) (hP : ∀ l a, (P l a).PassUnit A) :
    ∀ w l, (wordPassageAt σ P w l).PassUnit A
  | [], _ => passUnit_trivial A
  | a :: w, l => passUnit_cable A (P l a) (wordPassageAt σ P w (σ a * l)) (hP l a)
      (passUnit_wordPassageAt σ A P hP w (σ a * l))

/-- The word passage of passages passing the unit passes the unit. -/
theorem passUnit_word {n : ℕ} {dim : Fin n → ℕ} (A : RegAlgebra Λ 𝕜)
    (P : ∀ a, RefPassage Λ (Fin (dim a)) 𝕜) (hP : ∀ a, (P a).PassUnit A) (w : List (Fin n)) :
    (wordPassage P w).PassUnit A := by
  rw [← wordPassageAt_const (fun _ => (1 : Unit)) P w ()]
  exact passUnit_wordPassageAt (fun _ => (1 : Unit)) A (fun _ => P) (fun _ => hP) w ()

/-- **The right action in the text's form** `r_Y(b ⊗ y ⊗ z) = b · c_Y^{-1}(y ⊗ z)`, under the
product law and the unit law. -/
theorem rightAct_text (A : RegAlgebra Λ 𝕜) (hA : A.Assoc) (P : RefPassage Λ Y 𝕜)
    (hP : P.PassLeft A) (hU : P.PassUnit A)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (z : Λ → 𝕜) (b' : Λ) (y' : Y) (b : Λ) (y : Y) :
    passRightAct A P z (b', y') (b, y) = ∑ s, A.mul b' (b, s) * ∑ t, P.cinv (s, y') (y, t) * z t := by
  -- read the entry through `L_b (1 ⊗ y)`
  have hcomm := leftMul_comm_rightAct A hA P hP (Pi.single b 1) z
  have hRu : ∀ t₁, ∑ t₂, rightMulR A z t₁ t₂ * A.unit t₂ = z t₁ := by
    intro t₁
    simp only [rightMulR, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ b, ∑ t₂, A.mul t₁ (t₂, b) * z b * A.unit t₂
          = ∑ b, (∑ t₂, A.unit t₂ * A.mul t₁ (t₂, b)) * z b := by
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = z t₁ := by
            simp only [A.unit_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
              ite_true]
  have hcol : ∀ x, ∑ u, A.unit u * passRightAct A P z (x, y') (u, y) =
      ∑ t, P.cinv (x, y') (y, t) * z t := by
    intro x
    have e1 : ∀ u, A.unit u * passRightAct A P z (x, y') (u, y) =
        ∑ y₁, ∑ t₁, ∑ t₂, P.cinv (x, y') (y₁, t₁) * rightMulR A z t₁ t₂ *
          (A.unit u * P.c (y₁, t₂) (u, y)) := by
      intro u
      rw [rightAct_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl fun u _ => e1 u]
    have e2 : ∀ y₁ t₁ t₂, ∑ u, P.cinv (x, y') (y₁, t₁) * rightMulR A z t₁ t₂ *
        (A.unit u * P.c (y₁, t₂) (u, y)) =
        P.cinv (x, y') (y₁, t₁) * rightMulR A z t₁ t₂ * (if y₁ = y then A.unit t₂ else 0) := by
      intro y₁ t₁ t₂
      rw [← hU y₁ t₂ y, Finset.mul_sum]
    calc ∑ u, ∑ y₁, ∑ t₁, ∑ t₂, P.cinv (x, y') (y₁, t₁) * rightMulR A z t₁ t₂ *
            (A.unit u * P.c (y₁, t₂) (u, y))
          = ∑ y₁, ∑ t₁, ∑ t₂, ∑ u, P.cinv (x, y') (y₁, t₁) * rightMulR A z t₁ t₂ *
            (A.unit u * P.c (y₁, t₂) (u, y)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ y₁, ∑ t₁, ∑ t₂, P.cinv (x, y') (y₁, t₁) * rightMulR A z t₁ t₂ *
            (if y₁ = y then A.unit t₂ else 0) := by
            refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun t₁ _ =>
              Finset.sum_congr rfl fun t₂ _ => e2 y₁ t₁ t₂
      _ = ∑ t₁, P.cinv (x, y') (y, t₁) * ∑ t₂, rightMulR A z t₁ t₂ * A.unit t₂ := by
            rw [Finset.sum_eq_single y (fun y₁ _ hy => by simp [hy]) (by simp)]
            refine Finset.sum_congr rfl fun t₁ _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by simp only [ite_true]; ring
      _ = ∑ t, P.cinv (x, y') (y, t) * z t := by
            exact Finset.sum_congr rfl fun t₁ _ => by rw [hRu t₁]
  -- the entry through `L_b (1 ⊗ y)`
  have hu : ∀ u, ∑ x, leftMulR A (Pi.single b 1) b' x * passRightAct A P z (x, y') (u, y) =
      ∑ x, passRightAct A P z (b', y') (x, y) * leftMulR A (Pi.single b 1) x u := by
    intro u
    have h := congrFun (congrFun hcomm (b', y')) (u, y)
    rw [kron_one_mul_apply'', mul_kron_one_apply'] at h
    exact h
  have hsum : ∑ u, A.unit u * ∑ x, passRightAct A P z (b', y') (x, y) * leftMulR A (Pi.single b 1) x u =
      passRightAct A P z (b', y') (b, y) := by
    simp only [leftMulR_single]
    rw [sum_mul_sum_swap']
    calc ∑ x, ∑ u, A.unit u * (passRightAct A P z (b', y') (x, y) * A.mul x (b, u))
          = ∑ x, passRightAct A P z (b', y') (x, y) * ∑ u, A.unit u * A.mul x (b, u) := by
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
      _ = passRightAct A P z (b', y') (b, y) := by
            simp only [hmu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← hsum, ← Finset.sum_congr rfl fun u _ => congrArg (A.unit u * ·) (hu u)]
  simp only [leftMulR_single]
  rw [sum_mul_sum_swap']
  calc ∑ x, ∑ u, A.unit u * (A.mul b' (b, x) * passRightAct A P z (x, y') (u, y))
        = ∑ x, A.mul b' (b, x) * ∑ u, A.unit u * passRightAct A P z (x, y') (u, y) := by
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := Finset.sum_congr rfl fun x _ => by rw [hcol x]

/-! ### The tensor rule as a product of three matrices -/

section TensorFactors

variable {V' : Type} [Fintype V'] [DecidableEq V']

/-- `c_Y ⊗ I_{Y'}`, from `R ⊗ Y ⊗ Y'` to `Y ⊗ R ⊗ Y'`. -/
def passFirst (P : RefPassage Λ Y 𝕜) (Y' : Type) [DecidableEq Y'] :
    Matrix (Y × (Λ × Y')) (Λ × (Y × Y')) 𝕜 :=
  Matrix.of fun p q => P.c (p.1, p.2.1) (q.1, q.2.1) * if p.2.2 = q.2.2 then 1 else 0

/-- `c_Y^{-1} ⊗ I_{Y'}`. -/
def passFirstInv (P : RefPassage Λ Y 𝕜) (Y' : Type) [DecidableEq Y'] :
    Matrix (Λ × (Y × Y')) (Y × (Λ × Y')) 𝕜 :=
  Matrix.of fun p q => P.cinv (p.1, p.2.1) (q.1, q.2.1) * if p.2.2 = q.2.2 then 1 else 0

/-- `I_Y ⊗ S`. -/
def onSecond (Y : Type) [DecidableEq Y] {B C : Type} (S : Matrix (Λ × B) (Λ × C) 𝕜) :
    Matrix (Y × (Λ × B)) (Y × (Λ × C)) 𝕜 :=
  Matrix.of fun p q => if p.1 = q.1 then S p.2 q.2 else 0

/-- `T ⊗ I_{V'}` for `T : Y ⊗ R → R ⊗ V`. -/
def onFirst {V : Type} (T : Matrix (Λ × V) (Y × Λ) 𝕜) (V' : Type) [DecidableEq V'] :
    Matrix (Λ × (V × V')) (Y × (Λ × V')) 𝕜 :=
  Matrix.of fun p q => T (p.1, p.2.1) (q.1, q.2.1) * if p.2.2 = q.2.2 then 1 else 0

/-- The first-factor passage times its inverse is the identity. -/
theorem passFirst_mul_inv (P : RefPassage Λ Y 𝕜) :
    passFirst P Y' * passFirstInv P Y' = 1 := by
  ext ⟨y, s, y'⟩ ⟨y₁, s₁, y₁'⟩
  have h := congrFun (congrFun P.c_cinv (y, s)) (y₁, s₁)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq] at h
  simp only [passFirst, passFirstInv, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  by_cases hy : y' = y₁'
  · subst hy; simp only [and_true]; rw [← h]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · simp [hy]

omit [DecidableEq Λ] in
/-- Acting on the second factor is multiplicative. -/
theorem onSecond_mul {B C D : Type} [Fintype C] (S : Matrix (Λ × B) (Λ × C) 𝕜)
    (S' : Matrix (Λ × C) (Λ × D) 𝕜) : onSecond Y S * onSecond Y S' = onSecond Y (S * S') := by
  ext ⟨y, p⟩ ⟨y₁, q⟩
  simp only [onSecond, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, ite_mul, zero_mul]
  by_cases h : y = y₁
  · subst h; simp
  · simp [h]

omit [Fintype V] [DecidableEq V] in
/-- **The tensor rule at two lifts** as `(Ẑ c_B^{-1} ⊗ I)(I ⊗ X_0)(c_F ⊗ I)`: the left word passes forward by `c_F`
and back by `c_B` (Lemma 13.25 in global coordinates). -/
theorem tensorConjAt_eq (A : RegAlgebra Λ 𝕜) (PF PB : RefPassage Λ Y 𝕜)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) :
    tensorConjAt A PF PB Z X =
      onFirst (atUnit A Z * PB.cinv) V' * onSecond Y (atUnit A X) * passFirst PF Y' := by
  ext ⟨i, v, v'⟩ ⟨u, w, w'⟩
  simp only [tensorConjAt, onFirst, onSecond, passFirst, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.sum_mul]

omit [Fintype V] [DecidableEq V] in
/-- The tensor rule as `(Ẑ ⊗ I)(I ⊗ X_0)(c_Y ⊗ I)`. -/
theorem tensorConj_eq (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) :
    tensorConj A PY Z X =
      onFirst (atUnit A Z * PY.cinv) V' * onSecond Y (atUnit A X) * passFirst PY Y' :=
  tensorConjAt_eq A PY PY Z X

/-- `T ⊗ I_{V'}` for `T : Y ⊗ R → V ⊗ R`. -/
def kronFirst {V : Type} (T : Matrix (V × Λ) (Y × Λ) 𝕜) (V' : Type) [DecidableEq V'] :
    Matrix (V × (Λ × V')) (Y × (Λ × V')) 𝕜 :=
  Matrix.of fun p q => T (p.1, p.2.1) (q.1, q.2.1) * if p.2.2 = q.2.2 then 1 else 0

/-- The right action on a word of two letters as a product of three matrices. -/
theorem rightAct_cable_eq (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (P' : RefPassage Λ Y' 𝕜)
    (z : Λ → 𝕜) :
    passRightAct A (P.cable P') z = passFirstInv P Y' * onSecond Y (passRightAct A P' z) * passFirst P Y' := by
  ext ⟨u, w, w'⟩ ⟨b, y, y'⟩
  rw [rightAct_cable_apply]
  simp only [passFirstInv, onSecond, passFirst, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [Fintype Y] [DecidableEq Y] in
/-- The first-factor action of `PV.cinv T` is the inverse passage times the first-factor extension
of `T`. -/
theorem passFirst_onFirst {V : Type} [Fintype V] [DecidableEq V] (PV : RefPassage Λ V 𝕜)
    (T : Matrix (V × Λ) (Y × Λ) 𝕜) :
    onFirst (PV.cinv * T) V' = passFirstInv PV V' * kronFirst T V' := by
  ext ⟨i, v, v'⟩ ⟨y, a, x'⟩
  simp only [onFirst, passFirstInv, kronFirst, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **An operator of left-multiplication type passes `I ⊗ S`** when `S` commutes with left
multiplications. -/
theorem onSecond_kronFirst_comm {V : Type} [Fintype V] [DecidableEq V] (A : RegAlgebra Λ 𝕜)
    {T : Matrix (V × Λ) (Y × Λ) 𝕜} (w : V → Y → Λ → 𝕜)
    (hT : ∀ v a y b, T (v, a) (y, b) = ∑ t, w v y t * A.mul a (t, b))
    {S : Matrix (Λ × V') (Λ × V') 𝕜}
    (hS : ∀ x, (leftMulR A x ⊗ₖ (1 : Matrix V' V' 𝕜)) * S = S * (leftMulR A x ⊗ₖ (1 : Matrix V' V' 𝕜))) :
    onSecond V S * kronFirst T V' = kronFirst T V' * onSecond Y S := by
  ext ⟨v, a, v'⟩ ⟨y, b, y'⟩
  simp only [onSecond, kronFirst, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [hT]
  exact (leftType_pass A hS (w v y) a v' b y').symm

/-- **The tensor rule at two lifts keeps right-linearity** (Lemma 13.25: the opened tensor product of bimodule maps is
a bimodule map), under the product law for the second output letter: the left map is
right-linear from the backward passage `PB`, the forward passage `PF` is that of the input word. -/
theorem rightLin_tensorConjAt {V : Type} [Fintype V] [DecidableEq V] (A : RegAlgebra Λ 𝕜)
    (hA : A.Assoc) (PF PB : RefPassage Λ Y 𝕜) (PY' : RefPassage Λ Y' 𝕜) (PV : RefPassage Λ V 𝕜)
    (PV' : RefPassage Λ V' 𝕜) (hPV' : PV'.PassLeft A)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜)
    (hZ : RightLin A PB PV (atUnit A Z)) (hX : RightLin A PY' PV' (atUnit A X)) :
    RightLin A (PF.cable PY') (PV.cable PV') (tensorConjAt A PF PB Z X) := by
  intro z
  set Tt := PV.c * atUnit A Z * PB.cinv with hTtdef
  have hTt : ∀ z', Tt * ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A z') =
      ((1 : Matrix V V 𝕜) ⊗ₖ rightMulR A z') * Tt := by
    intro z'
    have h := hZ z'
    unfold passRightAct at h
    calc PV.c * atUnit A Z * PB.cinv * ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A z')
          = PV.c * (atUnit A Z * (PB.cinv * ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A z') * PB.c)) *
              PB.cinv := by
            simp only [Matrix.mul_assoc, PB.c_cinv, Matrix.mul_one]
      _ = PV.c * (PV.cinv * ((1 : Matrix V V 𝕜) ⊗ₖ rightMulR A z') * PV.c * atUnit A Z) *
              PB.cinv := by rw [h]
      _ = ((1 : Matrix V V 𝕜) ⊗ₖ rightMulR A z') * (PV.c * atUnit A Z * PB.cinv) := by
            simp only [← Matrix.mul_assoc, PV.c_cinv, Matrix.one_mul]
  have hZhat : atUnit A Z * PB.cinv = PV.cinv * Tt := by
    simp only [Tt, ← Matrix.mul_assoc, PV.cinv_c, Matrix.one_mul]
  have hTe := eq_leftType_of_comm_rightMul A hTt
  have hS : ∀ x, (leftMulR A x ⊗ₖ (1 : Matrix V' V' 𝕜)) * passRightAct A PV' z =
      passRightAct A PV' z * (leftMulR A x ⊗ₖ (1 : Matrix V' V' 𝕜)) :=
    fun x => leftMul_comm_rightAct A hA PV' hPV' x z
  have hcomm := onSecond_kronFirst_comm (Y := Y) (V' := V') A
    (fun v y t => ∑ u, A.unit u * Tt (v, t) (y, u)) hTe hS
  rw [tensorConjAt_eq, rightAct_cable_eq, rightAct_cable_eq, hZhat, passFirst_onFirst]
  calc passFirstInv PV V' * kronFirst Tt V' * onSecond Y (atUnit A X) * passFirst PF Y' *
        (passFirstInv PF Y' * onSecond Y (passRightAct A PY' z) * passFirst PF Y')
        = passFirstInv PV V' * kronFirst Tt V' * onSecond Y (atUnit A X * passRightAct A PY' z) *
            passFirst PF Y' := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (passFirst PF Y'), passFirst_mul_inv, Matrix.one_mul,
            ← Matrix.mul_assoc (onSecond Y (atUnit A X)), onSecond_mul]
    _ = passFirstInv PV V' * (kronFirst Tt V' * onSecond Y (passRightAct A PV' z)) *
            onSecond Y (atUnit A X) * passFirst PF Y' := by
          rw [hX z, ← onSecond_mul]
          simp only [Matrix.mul_assoc]
    _ = passFirstInv PV V' * onSecond V (passRightAct A PV' z) * passFirst PV V' *
          (passFirstInv PV V' * kronFirst Tt V' * onSecond Y (atUnit A X) * passFirst PF Y') := by
          rw [← hcomm]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (passFirst PV V'), passFirst_mul_inv, Matrix.one_mul]

/-- **The tensor rule keeps right-linearity** (Lemma 13.25: the opened tensor product of bimodule
maps is a bimodule map), under the product law for the second output letter. -/
theorem rightLin_tensorConj {V : Type} [Fintype V] [DecidableEq V] (A : RegAlgebra Λ 𝕜)
    (hA : A.Assoc) (PY : RefPassage Λ Y 𝕜) (PY' : RefPassage Λ Y' 𝕜) (PV : RefPassage Λ V 𝕜)
    (PV' : RefPassage Λ V' 𝕜) (hPV' : PV'.PassLeft A)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜)
    (hZ : RightLin A PY PV (atUnit A Z)) (hX : RightLin A PY' PV' (atUnit A X)) :
    RightLin A (PY.cable PY') (PV.cable PV') (tensorConj A PY Z X) :=
  rightLin_tensorConjAt A hA PY PY PY' PV PV' hPV' Z X hZ hX

end TensorFactors

/-! ### Reindexing a passage -/

/-- The right action of a reindexed passage is the reindexed right action. -/
theorem passRightAct_reindex {Y₂ : Type} [Fintype Y₂] [DecidableEq Y₂] (A : RegAlgebra Λ 𝕜)
    (P : RefPassage Λ Y 𝕜) (P₂ : RefPassage Λ Y₂ 𝕜) (e : Y₂ ≃ Y)
    (hc : P₂.c = P.c.submatrix (Equiv.prodCongr e (Equiv.refl Λ)) (Equiv.prodCongr (Equiv.refl Λ) e))
    (hcinv : P₂.cinv = P.cinv.submatrix (Equiv.prodCongr (Equiv.refl Λ) e)
      (Equiv.prodCongr e (Equiv.refl Λ))) (z : Λ → 𝕜) :
    passRightAct A P₂ z = (passRightAct A P z).submatrix (Equiv.prodCongr (Equiv.refl Λ) e)
      (Equiv.prodCongr (Equiv.refl Λ) e) := by
  have h1 : ((1 : Matrix Y₂ Y₂ 𝕜) ⊗ₖ rightMulR A z) = ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A z).submatrix
      (Equiv.prodCongr e (Equiv.refl Λ)) (Equiv.prodCongr e (Equiv.refl Λ)) := by
    ext ⟨a, s⟩ ⟨b, t⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, e.injective.eq_iff]
  rw [passRightAct, passRightAct, hc, hcinv, h1, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- **Right-linearity is kept by reindexing the letters.** -/
theorem RightLin.reindex {Y₂ V₂ : Type} [Fintype Y₂] [DecidableEq Y₂] [Fintype V₂] [DecidableEq V₂]
    {A : RegAlgebra Λ 𝕜} {PY : RefPassage Λ Y 𝕜} {PV : RefPassage Λ V 𝕜}
    {PY₂ : RefPassage Λ Y₂ 𝕜} {PV₂ : RefPassage Λ V₂ 𝕜} (eY : Y₂ ≃ Y) (eV : V₂ ≃ V)
    (hY : ∀ z, passRightAct A PY₂ z = (passRightAct A PY z).submatrix
      (Equiv.prodCongr (Equiv.refl Λ) eY) (Equiv.prodCongr (Equiv.refl Λ) eY))
    (hV : ∀ z, passRightAct A PV₂ z = (passRightAct A PV z).submatrix
      (Equiv.prodCongr (Equiv.refl Λ) eV) (Equiv.prodCongr (Equiv.refl Λ) eV))
    {X : Matrix (Λ × V) (Λ × Y) 𝕜} (hX : RightLin A PY PV X) :
    RightLin A PY₂ PV₂ (X.submatrix (Equiv.prodCongr (Equiv.refl Λ) eV)
      (Equiv.prodCongr (Equiv.refl Λ) eY)) := by
  intro z
  rw [hY, hV, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hX z]

end SymPlGH.Evaluation.Odd.Record
