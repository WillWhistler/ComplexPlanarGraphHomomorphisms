module

public import SymPlGH.Paper.Section17StepsSlidingLaws
public import SymPlGH.Evaluation.Frames.CableBraid
/-!
# Lemma 17.13: the tensor product over `𝒩` keeps the two properties

The braid relation of the passages (`ProbeHalfBraid`, cabled for the list wire) gives the relation of the
passage of `𝒩` back through a wire `Y` with the passages of `𝒩` and of `Y` through a colour wire
(`ybt`): passing `x ∈ 𝒩` through the colour wire and then back through `Y`, after `Y` has passed the colour wire,
is passing `x` back through `Y` first.

The tensor product over `𝒩` of two maps, `t ⊗_𝒩 t'`, has the elements
`(t ⊗_𝒩 t')_{(a, a'), (b, b')} = ∑_c pv_Y(c, b, t'_{a'b'}) t_{ac}` (`tensorT`); it keeps the two properties
(`good_tensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumbering
open scoped Matrix Kronecker

theorem sum3_rev {α β γ M : Type} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M] (f : α → β → γ → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

section Braid

variable {P Q X : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]
  (C : Matrix (Q × P) (P × Q) ℂ) (R : Matrix (X × P) (P × X) ℂ) (S : Matrix (X × Q) (Q × X) ℂ)

/-- The passage `R ⊗ 1` with the third factor kept. -/
def braidA₂ : Matrix (X × (P × Q)) (P × (X × Q)) ℂ :=
  Matrix.of fun a b => R (a.1, a.2.1) (b.1, b.2.1) * if a.2.2 = b.2.2 then 1 else 0

/-- The passage `S ⊗ 1` with the third factor kept. -/
def braidB₁ : Matrix (X × (Q × P)) (Q × (X × P)) ℂ :=
  Matrix.of fun a b => S (a.1, a.2.1) (b.1, b.2.1) * if a.2.2 = b.2.2 then 1 else 0

/-- The crossing `C ⊗ 1` with the third factor kept. -/
def braidB₃ : Matrix (Q × (P × X)) (P × (Q × X)) ℂ :=
  Matrix.of fun a b => C (a.1, a.2.1) (b.1, b.2.1) * if a.2.2 = b.2.2 then 1 else 0

theorem braid_matrices (h : ProbeHalfBraid C R S) :
    ((1 : Matrix X X ℂ) ⊗ₖ C) * braidA₂ R * ((1 : Matrix P P ℂ) ⊗ₖ S) =
      braidB₁ S * ((1 : Matrix Q Q ℂ) ⊗ₖ R) * braidB₃ C := by
  ext ⟨y, v, u⟩ ⟨p, q, z⟩
  have e := congrFun (congrFun (h p u q v) y) z
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, passageBlock,
    Fintype.sum_prod_type] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, braidA₂, braidB₁,
    braidB₃, Matrix.of_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  refine Eq.trans ?_ (e.trans ?_)
  · simp only [Finset.sum_mul, Finset.mul_sum]
    rw [sum3_rev]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem braidA₂_unit (hR : R * Rᴴ = 1) : braidA₂ (Q := Q) R * (braidA₂ (Q := Q) R)ᴴ = 1 := by
  ext ⟨y, h, x⟩ ⟨y₀, h₀, x₀⟩
  have e := congrFun (congrFun hR (y, h)) (y₀, h₀)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.one_apply] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, braidA₂, Matrix.of_apply,
    Matrix.one_apply, star_mul', apply_ite star, star_one, star_zero]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  by_cases hx : x = x₀
  · subst hx
    simp only [ite_true, Prod.mk.injEq, and_true]
    rw [e]
    simp only [Prod.mk.injEq]
  · simp [hx]

theorem braidB₁_unit (hS : Sᴴ * S = 1) : (braidB₁ (P := P) S)ᴴ * braidB₁ (P := P) S = 1 := by
  ext ⟨x, y, u⟩ ⟨x₀, y₀, u₀⟩
  have e := congrFun (congrFun hS (x, y)) (x₀, y₀)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.one_apply] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, braidB₁, Matrix.of_apply,
    Matrix.one_apply, star_mul', apply_ite star, star_one, star_zero]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  by_cases hu : u = u₀
  · subst hu
    simp only [ite_true, Prod.mk.injEq, and_true]
    rw [e]
    simp only [Prod.mk.injEq]
  · simp [hu, Ne.symm hu]

theorem braid_inverse (h : ProbeHalfBraid C R S) (hR : R * Rᴴ = 1) (hR' : Rᴴ * R = 1) (hS : S * Sᴴ = 1)
    (hS' : Sᴴ * S = 1) :
    ((1 : Matrix Q Q ℂ) ⊗ₖ R)ᴴ * (braidB₁ (P := P) S)ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ C) =
      braidB₃ (X := X) C * ((1 : Matrix P P ℂ) ⊗ₖ S)ᴴ * (braidA₂ (Q := Q) R)ᴴ := by
  have yb := braid_matrices C R S h
  have u2 := braidA₂_unit (Q := Q) R hR
  have u3 : ((1 : Matrix P P ℂ) ⊗ₖ S) * ((1 : Matrix P P ℂ) ⊗ₖ S)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hS,
      Matrix.one_kronecker_one]
  have v1 := braidB₁_unit (P := P) S hS'
  have v2 : ((1 : Matrix Q Q ℂ) ⊗ₖ R)ᴴ * ((1 : Matrix Q Q ℂ) ⊗ₖ R) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hR',
      Matrix.one_kronecker_one]
  set A₁ := (1 : Matrix X X ℂ) ⊗ₖ C
  set A₂ := braidA₂ (Q := Q) R
  set A₃ := (1 : Matrix P P ℂ) ⊗ₖ S
  set B₁ := braidB₁ (P := P) S
  set B₂ := (1 : Matrix Q Q ℂ) ⊗ₖ R
  set B₃ := braidB₃ (X := X) C
  have hA : A₂ * A₃ * A₃ᴴ * A₂ᴴ = 1 := by rw [Matrix.mul_assoc A₂ A₃, u3, Matrix.mul_one, u2]
  have hB : B₂ᴴ * B₁ᴴ * (B₁ * B₂) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B₁ᴴ, v1, Matrix.one_mul, v2]
  calc B₂ᴴ * B₁ᴴ * A₁ = B₂ᴴ * B₁ᴴ * A₁ * (A₂ * A₃ * A₃ᴴ * A₂ᴴ) := by rw [hA, Matrix.mul_one]
    _ = B₂ᴴ * B₁ᴴ * (A₁ * A₂ * A₃) * A₃ᴴ * A₂ᴴ := by simp only [Matrix.mul_assoc]
    _ = B₂ᴴ * B₁ᴴ * (B₁ * B₂ * B₃) * A₃ᴴ * A₂ᴴ := by rw [yb]
    _ = B₂ᴴ * B₁ᴴ * (B₁ * B₂) * B₃ * A₃ᴴ * A₂ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hB, Matrix.one_mul]

theorem braid_inverse_apply (h : ProbeHalfBraid C R S) (hR : R * Rᴴ = 1) (hR' : Rᴴ * R = 1)
    (hS : S * Sᴴ = 1) (hS' : Sᴴ * S = 1) (u'' : Q) (t : P) (c₁ y₁ : X) (h' : P) (u' : Q) :
    ∑ v, ∑ k, (∑ y'', star (R (y'', k) (t, c₁)) * star (S (y₁, v) (u'', y''))) * C (v, k) (h', u') =
      ∑ k, ∑ c, (∑ w, C (u'', t) (k, w) * star (S (c, u') (w, c₁))) * star (R (y₁, h') (k, c)) := by
  have e := congrFun (congrFun (braid_inverse C R S h hR hR' hS hS') (u'', t, c₁)) (y₁, h', u')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, braidA₂, braidB₁, braidB₃, Matrix.of_apply, star_mul', apply_ite star, star_one,
    star_zero] at e
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at e
  exact e

end Braid

theorem sum4_rev {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ d, ∑ c, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ => sum3_rev _
    _ = ∑ d, ∑ a, ∑ c, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem sum4_swap14 {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ b, ∑ c, ∑ a, f a b c d := by
  rw [sum4_rev]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

local notation "H" => (Fin (n + 2) → F.X s)
local notation "O" => F.regularProjection s n
local notation "m" => F.regularMul s n

section Passing

variable {YK : Type} [Fintype YK] [DecidableEq YK] (K : F.Carrier YK)

/-- On `𝒩`, the passage through a wire `K` is read off the cable passage itself. -/
theorem colPassK_eq_cable (u' u : YK) {x : H → ℂ} (hx : InN F s n x) :
    colPassK F s n K u' u x =
      fun k => ∑ h, orderedCablePassage (K.pass s) (n + 2) (u', k) (h, u) * x h := by
  have reg := regPass_carrier F s n K
  have hx' := fun b => congrFun hx b
  simp only [Matrix.mulVec, dotProduct] at hx'
  funext k
  have e : ∀ j, ∑ h, orderedCablePassage (K.pass s) (n + 2) (u', k) (h, u) * O h j =
      numK F s n K (u', k) (j, u) := by
    intro j
    have e := congrFun (congrFun reg (u', k)) (j, u)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply] at e
    show _ = numPass F s n (K.pass s) (u', k) (j, u)
    rw [numPass_apply]
    have l : ∑ h, orderedCablePassage (K.pass s) (n + 2) (u', k) (h, u) * O h j =
        ∑ x, ∑ x_1, orderedCablePassage (K.pass s) (n + 2) (u', k) (x, x_1) *
          (O x j * if x_1 = u then 1 else 0) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single u]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    have r : ∑ v₁, O k v₁ * orderedCablePassage (K.pass s) (n + 2) (u', v₁) (j, u) =
        ∑ x, ∑ x_1, (if u' = x then 1 else 0) * O k x_1 *
          orderedCablePassage (K.pass s) (n + 2) (x, x_1) (j, u) := by
      rw [Finset.sum_eq_single u']
      · simp
      · intro b _ hb; refine Finset.sum_eq_zero fun _ _ => ?_; simp [Ne.symm hb]
      · simp
    rw [l, r]
    exact e
  simp only [colPassK]
  calc ∑ h, numK F s n K (u', k) (h, u) * x h
      = ∑ h, (∑ j, orderedCablePassage (K.pass s) (n + 2) (u', k) (j, u) * O j h) * x h := by
        simp only [e]
    _ = ∑ j, orderedCablePassage (K.pass s) (n + 2) (u', k) (j, u) * ∑ h, O j h * x h := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp only [hx']


theorem passK_tensor {Y Y' : Type} [Fintype Y] [Fintype Y'] (SA : Matrix (Y × YK) (YK × Y) ℂ)
    (SB : Matrix (Y' × YK) (YK × Y') ℂ) (u' : YK) (a₁ y₁ : Y) (a₂ y₂ : Y') (u : YK) :
    passK (successiveCarrierPassage SA SB) u' (a₁, a₂) (y₁, y₂) u = ∑ v, passK SA u' a₁ y₁ v * passK SB v a₂ y₂ u := by
  simp only [passK, successiveCarrierPassage_adjoint]
  simp only [successiveCablePassage, passageBlock, Matrix.mul_apply]

end Passing

theorem colPass_eq_cable (c : σ) (u' u : F.X c) {x : H → ℂ} (hx : InN F s n x) :
    col_pass F s n c u' u x =
      fun k => ∑ h, orderedCablePassage ((F.lineCarrier c).pass s) (n + 2) (u', k) (h, u) * x h :=
  colPassK_eq_cable F s n (F.lineCarrier c) u' u hx

variable {F}

section Passing

variable {YK : Type} [Fintype YK] [DecidableEq YK] (K : F.Carrier YK)

/-- **The braid relation in coordinates**: for `x ∈ 𝒩`, passing `x` through the wire `K` and then back
through `Y` (after `Y` has passed `K`) is passing `x` back through `Y` first and then through `K`. -/
theorem ybtK (A : Wire F) {SA : Matrix (A.Y × YK) (YK × A.Y) ℂ} (hb0 : ProbeHalfBraid (K.pass s) (A.P.pass s) SA)
    (uS : SAᴴ * SA = 1 ∧ SA * SAᴴ = 1) {x : H → ℂ} (hx : InN F s n x) (u'' u' : YK) (c₁ y₁ : A.Y) :
    ∑ y₁', ∑ v, passK SA u'' y₁' y₁ v • A.pv s n c₁ y₁' (colPassK F s n K v u' x) =
      ∑ c', ∑ w, passK SA w c₁ c' u' • colPassK F s n K u'' w (A.pv s n c' y₁ x) := by
  set Cc := orderedCablePassage (K.pass s) (n + 2) with hCc
  set R := orderedCablePassage (A.P.pass s) (n + 2) with hR
  set S := SA with hS
  have hb : ProbeHalfBraid Cc R S :=
    ProbeHalfBraid.cablePass (fun _ : Fin (n + 2) => K.pass s) (fun _ : Fin (n + 2) => A.P.pass s)
      SA (fun _ => hb0)
  have uR := orderedCablePassage_unitary (A.P.pass s) (A.P.unitary s).1 (A.P.unitary s).2 (n + 2)
  have key := fun t h' => braid_inverse_apply Cc R S hb uR.2 uR.1 uS.2 uS.1 u'' t c₁ y₁ h' u'
  have pvx : ∀ (a y : A.Y) (z : H → ℂ), InN F s n z → A.pv s n a y z = fun t => ∑ h, star (R (y, h) (t, a)) * z h :=
    fun a y z hz => passVec_eq_cable F s n _ _ _ hz
  have cpx : ∀ (v w : YK) (z : H → ℂ), InN F s n z → colPassK F s n K v w z =
      fun k => ∑ h, Cc (v, k) (h, w) * z h := fun v w z hz => colPassK_eq_cable F s n K v w hz
  have wpe : ∀ (u₁ : YK) (y' y : A.Y) (u₂ : YK), passK SA u₁ y' y u₂ = star (S (y, u₂) (u₁, y')) :=
    fun _ _ _ _ => rfl
  have L : ∀ (a y : A.Y) (v : YK), A.pv s n a y (colPassK F s n K v u' x) =
      fun t => ∑ h, star (R (y, h) (t, a)) * colPassK F s n K v u' x h :=
    fun a y v => pvx a y _ (colPassK_inN F s n K _ _ _)
  have M : ∀ (a y : A.Y) (w : YK), colPassK F s n K u'' w (A.pv s n a y x) =
      fun k => ∑ h, Cc (u'', k) (h, w) * A.pv s n a y x h :=
    fun a y w => cpx u'' w _ (passVec_inN F s n _ _ _ _)
  simp only [L, M]
  simp only [cpx _ _ _ hx, pvx _ _ _ hx, wpe]
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ y₁', ∑ v, star (S (y₁, v) (u'', y₁')) * ∑ h, star (R (y₁', h) (t, c₁)) * ∑ h', Cc (v, h) (h', u') * x h'
      = ∑ h', x h' * ∑ v, ∑ k, (∑ y₁', star (R (y₁', k) (t, c₁)) * star (S (y₁, v) (u'', y₁'))) *
          Cc (v, k) (h', u') := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [sum4_swap14]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ h', x h' * ∑ k, ∑ c', (∑ w, Cc (u'', t) (k, w) * star (S (c', u') (w, c₁))) *
          star (R (y₁, h') (k, c')) := by simp only [key]
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [sum4_rev, Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by simp only [passK, Matrix.conjTranspose_apply]; ring

end Passing

/-- **The braid relation in coordinates**: for `x ∈ 𝒩`, passing `x` through the colour wire `c` and then back
through `Y` (after `Y` has passed `c`) is passing `x` back through `Y` first and then through `c`. -/
theorem ybt (A : Wire F) (c : σ) {x : H → ℂ} (hx : InN F s n x) (u'' u' : F.X c) (c₁ y₁ : A.Y) :
    ∑ y₁', ∑ v, A.wp c u'' y₁' y₁ v • A.pv s n c₁ y₁' (col_pass F s n c v u' x) =
      ∑ c', ∑ w, A.wp c w c₁ c' u' • col_pass F s n c u'' w (A.pv s n c' y₁ x) :=
  ybtK s n (F.lineCarrier c) A (A.P.braid s c) (A.P.unitary c) hx u'' u' c₁ y₁


variable (F)

theorem pv_sum (A : Wire F) (a y : A.Y) {ι : Type} [Fintype ι] (x : ι → H → ℂ) :
    A.pv s n a y (∑ i, x i) = ∑ i, A.pv s n a y (x i) := by
  funext t
  simp only [Wire.pv, passVec, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem pv_smul (A : Wire F) (a y : A.Y) (r : ℂ) (x : H → ℂ) :
    A.pv s n a y (r • x) = r • A.pv s n a y x := passVec_smul F s n A.P a y r x

variable {F}

/-- The elements of the tensor product over `𝒩` of two maps:
`(t ⊗_𝒩 t')_{(a, a'), (b, b')} = ∑_c pv_Y(c, b, t'_{a'b'}) t_{ac}`. -/
def tensorT {A B A' B' : Wire F} (t : B.Y → A.Y → H → ℂ) (t' : B'.Y → A'.Y → H → ℂ) :
    (B.tensor B').Y → (A.tensor A').Y → H → ℂ :=
  fun p q => ∑ c, prod F s n (A.pv s n c q.1 (t' p.2 q.2)) (t p.1 c)

variable (F)

theorem tensorT_inN {A B A' B' : Wire F} (t : B.Y → A.Y → H → ℂ) (t' : B'.Y → A'.Y → H → ℂ)
    (p : (B.tensor B').Y) (q : (A.tensor A').Y) : InN F s n (tensorT s n t t' p q) :=
  inN_sum F s n _ fun _ => prod_inN F s n _ _

theorem commutesRight_tensor {A B A' B' : Wire F} {t : B.Y → A.Y → H → ℂ} {t' : B'.Y → A'.Y → H → ℂ}
    (hN : ∀ a b, InN F s n (t a b)) (hN' : ∀ a b, InN F s n (t' a b))
    (hR : CommutesRight F s n A B t) (hR' : CommutesRight F s n A' B' t') :
    CommutesRight F s n (A.tensor A') (B.tensor B') (tensorT s n t t') := by
  intro w hw a b
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  have pvN : ∀ (C : Wire F) (x y : C.Y) (z : H → ℂ), InN F s n (C.pv s n x y z) :=
    fun C x y z => passVec_inN F s n C.P x y z
  simp only [Fintype.sum_prod_type, tensorT]
  rw [show (∑ x, ∑ y, prod F s n ((A.tensor A').pv s n (x, y) (b₁, b₂) w)
      (∑ c, prod F s n (A.pv s n c x (t' a₂ y)) (t a₁ c))) =
      ∑ x, ∑ y, prod F s n (A.pv s n x b₁ (A'.pv s n y b₂ w))
      (∑ c, prod F s n (A.pv s n c x (t' a₂ y)) (t a₁ c)) from by
    simp only [pv_tensor F s n A A' _ _ _ _ hw]]
  rw [show (∑ x, ∑ y, prod F s n (∑ c, prod F s n (A.pv s n c b₁ (t' y b₂)) (t x c))
      ((B.tensor B').pv s n (a₁, a₂) (x, y) w)) =
      ∑ x, ∑ y, prod F s n (∑ c, prod F s n (A.pv s n c b₁ (t' y b₂)) (t x c))
      (B.pv s n a₁ x (B'.pv s n a₂ y w)) from by
    simp only [pv_tensor F s n B B' _ _ _ _ hw]]
  calc ∑ c₁, ∑ c₂, prod F s n (A.pv s n c₁ b₁ (A'.pv s n c₂ b₂ w))
        (∑ d, prod F s n (A.pv s n d c₁ (t' a₂ c₂)) (t a₁ d))
      = ∑ c₂, ∑ d, prod F s n (∑ c₁, prod F s n (A.pv s n c₁ b₁ (A'.pv s n c₂ b₂ w))
          (A.pv s n d c₁ (t' a₂ c₂))) (t a₁ d) := by
        simp only [prod_sum_r, prod_sum_l, prod_assoc]
        rw [sum3_rev]
        exact Finset.sum_comm
    _ = ∑ c₂, ∑ d, prod F s n (A.pv s n d b₁ (prod F s n (A'.pv s n c₂ b₂ w) (t' a₂ c₂))) (t a₁ d) := by
        simp only [passVec_mul F s n A.P _ _ (pvN _ _ _ _) (hN' _ _)]
    _ = ∑ d, prod F s n (A.pv s n d b₁ (∑ c₂, prod F s n (A'.pv s n c₂ b₂ w) (t' a₂ c₂))) (t a₁ d) := by
        simp only [pv_sum, prod_sum_l]
        rw [Finset.sum_comm]
    _ = ∑ d, prod F s n (A.pv s n d b₁ (∑ c₂, prod F s n (t' c₂ b₂) (B'.pv s n a₂ c₂ w))) (t a₁ d) := by
        rw [hR' w hw a₂ b₂]
    _ = ∑ c₂, ∑ d, prod F s n (∑ e, prod F s n (A.pv s n e b₁ (t' c₂ b₂)) (A.pv s n d e (B'.pv s n a₂ c₂ w)))
          (t a₁ d) := by
        simp only [pv_sum, prod_sum_l, passVec_mul F s n A.P _ _ (hN' _ _) (pvN _ _ _ _)]
        rw [Finset.sum_comm]
    _ = ∑ c₂, ∑ e, prod F s n (A.pv s n e b₁ (t' c₂ b₂)) (∑ d, prod F s n (A.pv s n d e (B'.pv s n a₂ c₂ w))
          (t a₁ d)) := by
        refine Finset.sum_congr rfl fun c₂ _ => ?_
        simp only [prod_sum_l, prod_sum_r, prod_assoc]
        rw [Finset.sum_comm]
    _ = ∑ c₂, ∑ e, prod F s n (A.pv s n e b₁ (t' c₂ b₂)) (∑ d, prod F s n (t d e)
          (B.pv s n a₁ d (B'.pv s n a₂ c₂ w))) := by
        simp only [hR _ (pvN _ _ _ _) a₁]
    _ = _ := by
        simp only [prod_sum_r, prod_sum_l, prod_assoc]
        rw [sum3_rev]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

section Passing

variable {YK : Type} [Fintype YK] [DecidableEq YK] (K : F.Carrier YK)

theorem slidesK_tensor {A B A' B' : Wire F} {t : B.Y → A.Y → H → ℂ} {t' : B'.Y → A'.Y → H → ℂ}
    {SA : Matrix (A.Y × YK) (YK × A.Y) ℂ} {SB : Matrix (B.Y × YK) (YK × B.Y) ℂ}
    {SA' : Matrix (A'.Y × YK) (YK × A'.Y) ℂ} {SB' : Matrix (B'.Y × YK) (YK × B'.Y) ℂ}
    (hN : ∀ a b, InN F s n (t a b)) (hN' : ∀ a b, InN F s n (t' a b))
    (hbA : ProbeHalfBraid (K.pass s) (A.P.pass s) SA) (uA : SAᴴ * SA = 1 ∧ SA * SAᴴ = 1)
    (hS : SlidesK F s n K SA SB t) (hS' : SlidesK F s n K SA' SB' t') :
    SlidesK F s n K (successiveCarrierPassage SA SA') (successiveCarrierPassage SB SB') (tensorT s n t t') := by
  unfold SlidesK at hS hS' ⊢
  intro u'' a' y u
  obtain ⟨a₁', a₂'⟩ := a'
  obtain ⟨y₁, y₂⟩ := y
  simp only [Fintype.sum_prod_type, passK_tensor, tensorT]
  calc ∑ y₁', ∑ y₂', (∑ v, passK SA u'' y₁' y₁ v * passK SA' v y₂' y₂ u) •
        ∑ c₁, prod F s n (A.pv s n c₁ y₁' (t' a₂' y₂')) (t a₁' c₁)
      = ∑ c₁, prod F s n (∑ y₁', ∑ v, passK SA u'' y₁' y₁ v •
          A.pv s n c₁ y₁' (∑ y₂', passK SA' v y₂' y₂ u • t' a₂' y₂')) (t a₁' c₁) := by
        simp only [pv_sum, pv_smul, Finset.smul_sum, smul_smul, prod_sum_l, prod_smul_l, Finset.sum_smul]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          ⟨fun p => (p.2.2.1, p.1, p.2.2.2, p.2.1), fun r => (r.2.1, r.2.2.2, r.1, r.2.2.1),
            fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk])
    _ = ∑ c₁, prod F s n (∑ y₁', ∑ v, passK SA u'' y₁' y₁ v •
          A.pv s n c₁ y₁' (∑ a₂, ∑ u', passK SB' u' a₂' a₂ u • colPassK F s n K v u' (t' a₂ y₂))) (t a₁' c₁) := by
        simp only [hS']
    _ = ∑ a₂, ∑ u', passK SB' u' a₂' a₂ u • ∑ c₁, prod F s n (∑ y₁', ∑ v, passK SA u'' y₁' y₁ v •
          A.pv s n c₁ y₁' (colPassK F s n K v u' (t' a₂ y₂))) (t a₁' c₁) := by
        simp only [pv_sum, pv_smul, Finset.smul_sum, smul_smul, prod_sum_l, prod_smul_l]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          ⟨fun p => (p.2.2.2.1, p.2.2.2.2, p.1, p.2.1, p.2.2.1),
            fun r => (r.2.2.1, r.2.2.2.1, r.2.2.2.2, r.1, r.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
          (fun _ => by simp only [Equiv.coe_fn_mk, mul_comm])
    _ = ∑ a₂, ∑ u', passK SB' u' a₂' a₂ u • ∑ c₁, prod F s n (∑ c', ∑ w, passK SA w c₁ c' u' •
          colPassK F s n K u'' w (A.pv s n c' y₁ (t' a₂ y₂))) (t a₁' c₁) := by
        simp only [ybtK s n K A hbA uA (hN' _ _)]
    _ = ∑ a₂, ∑ u', passK SB' u' a₂' a₂ u • ∑ c', ∑ w, prod F s n (colPassK F s n K u'' w (A.pv s n c' y₁ (t' a₂ y₂)))
          (∑ c₁, passK SA w c₁ c' u' • t a₁' c₁) := by
        simp only [prod_sum_l, prod_sum_r, prod_smul_l, prod_smul_r]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a₂, ∑ u', passK SB' u' a₂' a₂ u • ∑ c', ∑ w, prod F s n (colPassK F s n K u'' w (A.pv s n c' y₁ (t' a₂ y₂)))
          (∑ a₁, ∑ u₃, passK SB u₃ a₁' a₁ u' • colPassK F s n K w u₃ (t a₁ c')) := by
        simp only [hS]
    _ = _ := by
        simp only [colPassK_sum_univ, colPassK_mul, prod_sum_r, prod_smul_r, Finset.smul_sum, smul_smul,
          Finset.sum_smul]
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          ⟨fun p => (p.2.2.2.2.1, p.1, p.2.2.2.2.2, p.2.2.1, p.2.2.2.1, p.2.1),
            fun r => (r.2.1, r.2.2.2.2.2, r.2.2.2.1, r.2.2.2.2.1, r.1, r.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
          (fun _ => by simp only [Equiv.coe_fn_mk, mul_comm])

end Passing

theorem slides_tensor {A B A' B' : Wire F} {t : B.Y → A.Y → H → ℂ} {t' : B'.Y → A'.Y → H → ℂ}
    (hN : ∀ a b, InN F s n (t a b)) (hN' : ∀ a b, InN F s n (t' a b))
    (c : σ) (hS : Slides F s n A B t c) (hS' : Slides F s n A' B' t' c) :
    Slides F s n (A.tensor A') (B.tensor B') (tensorT s n t t') c :=
  slidesK_tensor F s n (F.lineCarrier c) hN hN' (A.P.braid s c) (A.P.unitary c) hS hS'


/-- **The tensor product over `𝒩` keeps the two properties.** -/
theorem good_tensor {A B A' B' : Wire F} {t : B.Y → A.Y → H → ℂ} {t' : B'.Y → A'.Y → H → ℂ}
    (h : Good F s n A B t) (h' : Good F s n A' B' t') :
    Good F s n (A.tensor A') (B.tensor B') (tensorT s n t t') :=
  ⟨tensorT_inN F s n t t', commutesRight_tensor F s n h.1 h'.1 h.2.1 h'.2.1,
    fun c => slides_tensor F s n h.1 h'.1 c (h.2.2 c) (h'.2.2 c)⟩

end SymPlGH.Paper.Section17Steps
