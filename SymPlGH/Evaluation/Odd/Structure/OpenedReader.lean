module

public import SymPlGH.Evaluation.Odd.Structure.OpenedAlgebra
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-!
# The opened reader of a pointed code (Lemmas 13.19 and 15.16)

The opened action of `ρ = (I_Y ⊗ p^*) c_Y` at copy `j` is right multiplication by `z_j`, so the opening of
`ρ(p ⊗ I_Y)` is `∑_j L(z_j) R(z_j)`; `F(P_0)` is the sum over `r` of `L(z^R_r) R(z^R_r)`; and the coordinate
embeddings `γ_i : D_s → K` intertwine the passages (Lemmas 13.19 and 15.16).

Coordinates are those of the odd record datum: `K` has coordinates `G`, product `m` and unit `e`.
A pointed code with colours `X` sits in `K` through the slot embeddings `γ_i : D → K`, matrices
`γ i : Matrix G X` whose column `x` is `γ_i(e_x)` (`PointedSlots`): unital algebra maps whose point
images `z_i = γ_i(e_p)` are mutually orthogonal and sum to the unit; they are central
(`PointedSlots.Central`) when the point passes the self-passage of the code by both point flips. A
carrier `Y` is
passed by `K` through `c` and by the code through `c_D`, and the slot embeddings intertwine them,
`c (γ_i ⊗ I) = (I ⊗ γ_i) c_D` (`PointedSlots.Passes`).

* `rightActM m c' z`: the right action of `z ∈ K` on `F(Y) = K ⊗ Y`, `(m ⊗ I)(I ⊗ c^{-1})(· ⊗ z)`.
* `PointedSlots.rightAct_point`: the right action of `z_i` on `F(Y)` is
  `∑_x R_K(γ_i(e_x)) ⊗ ρ'_x`, with `ρ'_x = (e_x^* ⊗ I) c_D^{-1}(· ⊗ e_p)` the reader of the code
  through the inverse passage (Lemma 13.19: the opened reader at copy `i`).
* `PointedSlots.sum_leftMul_rightAct`: `∑_i L(z_i) R(z_i) = I_K ⊗ ρ'_p` (Lemmas 13.19 and 15.16).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open Matrix Finset
open scoped Kronecker

variable {𝕜 : Type} [CommRing 𝕜] {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]

/-- Left multiplication by `w ∈ K`, as a matrix on `K`. -/
def leftMulM (m : Matrix G (G × G) 𝕜) (w : G → 𝕜) : Matrix G G 𝕜 :=
  Matrix.of fun k' k => ∑ a, m k' (a, k) * w a

/-- Right multiplication by `w ∈ K`, as a matrix on `K`. -/
def rightMulM (m : Matrix G (G × G) 𝕜) (w : G → 𝕜) : Matrix G G 𝕜 :=
  Matrix.of fun k' k => ∑ s, m k' (k, s) * w s

/-- The right action of `w ∈ K` on the opening `F(Y) = K ⊗ Y` Lemma 13.19, through the inverse
passage `c'`. -/
def rightActM (m : Matrix G (G × G) 𝕜) (c' : Matrix (G × Y) (Y × G) 𝕜) (w : G → 𝕜) :
    Matrix (G × Y) (G × Y) 𝕜 :=
  Matrix.of fun p q => ∑ s, m p.1 (q.1, s) * ∑ b, c' (s, p.2) (q.2, b) * w b

omit [DecidableEq G] in
/-- For a central element, left and right multiplication agree. -/
theorem leftMulM_eq_rightMulM (m : Matrix G (G × G) 𝕜) (w : G → 𝕜)
    (central : ∀ k b, ∑ a, m k (a, b) * w a = ∑ a, m k (b, a) * w a) :
    leftMulM m w = rightMulM m w := by
  ext k' k
  exact central k' k

omit [DecidableEq G] in
/-- Right multiplications compose to the right multiplication by the product in the opposite
order: `R(w) R(w') = R(w' w)`. -/
theorem rightMulM_mul (m : Matrix G (G × G) 𝕜)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d)) (w w' : G → 𝕜) :
    rightMulM m w * rightMulM m w' = rightMulM m (fun t => ∑ a, ∑ b, m t (a, b) * w' a * w b) := by
  ext k' k
  simp only [rightMulM, Matrix.mul_apply, Matrix.of_apply]
  calc
    _ = ∑ s, ∑ s', w s * w' s' * ∑ t, m k' (t, s) * m t (k, s') := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun x => (x.2.2, x.2.1, x.1), fun x => (x.2.2, x.2.1, x.1),
        fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ s, ∑ s', w s * w' s' * ∑ t, m k' (k, t) * m t (s', s) := by simp only [hm]
    _ = _ := by
      simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun x => (x.2.2, x.2.1, x.1), fun x => (x.2.2, x.2.1, x.1),
        fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

omit [DecidableEq G] in
/-- Right multiplication is additive in the multiplier. -/
theorem rightMulM_sum (m : Matrix G (G × G) 𝕜) {ι : Type} (s : Finset ι) (w : ι → G → 𝕜) :
    rightMulM m (∑ i ∈ s, w i) = ∑ i ∈ s, rightMulM m (w i) := by
  ext k' k
  simp only [rightMulM, Matrix.of_apply, Matrix.sum_apply, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Right multiplication by the unit is the identity. -/
theorem rightMulM_unit (m : Matrix G (G × G) 𝕜) (e : G → 𝕜)
    (mulUnit : ∀ i a, ∑ s, m i (a, s) * e s = if i = a then 1 else 0) : rightMulM m e = 1 := by
  ext k' k
  simp only [rightMulM, Matrix.of_apply, mulUnit, Matrix.one_apply]

/-- **A pointed code in the reference algebra** (for Lemma 13.19): the slot embeddings
`γ_i : D → K` of a code with colours `X` and a named point `p`, unital algebra maps whose point
images `z_i = γ_i(e_p)` are mutually orthogonal and sum to the unit of `K`. Centrality of the
`z_i` holds when the point passes the self-passage of the code by both point flips (Lemma 13.19); it
is the separate proposition `PointedSlots.Central`. -/
structure PointedSlots (m : Matrix G (G × G) 𝕜) (e : G → 𝕜) where
  /-- The colours of the code. -/
  X : Type
  [fintype : Fintype X]
  [decEq : DecidableEq X]
  /-- The number of slots. -/
  slots : ℕ
  /-- The slot embedding `γ_i`, column `x` being `γ_i(e_x)`. -/
  γ : Fin slots → Matrix G X 𝕜
  /-- The named point. -/
  point : X
  /-- `γ_i` is multiplicative for the COPY product of the code. -/
  mul : ∀ i x x' k, ∑ a, ∑ b, m k (a, b) * γ i a x * γ i b x' = if x = x' then γ i k x else 0
  /-- `γ_i` is unital. -/
  unit : ∀ i k, ∑ x, γ i k x = e k
  /-- The point images are mutually orthogonal. -/
  orth : ∀ i j k, i ≠ j → ∑ a, ∑ b, m k (a, b) * γ i a point * γ j b point = 0
  /-- The point images sum to the unit. -/
  sum : ∀ k, ∑ i, γ i k point = e k

attribute [instance] PointedSlots.fintype PointedSlots.decEq

namespace PointedSlots

variable {m : Matrix G (G × G) 𝕜} {e : G → 𝕜} (S : PointedSlots m e)

/-- The point image `z_i = γ_i(e_p)`. -/
def z (i : Fin S.slots) : G → 𝕜 := fun k => S.γ i k S.point

/-- **The point images are central in `K`** (Lemma 13.19, for a point passing the self-passage of the
code by both point flips). -/
def Central : Prop := ∀ i k b, ∑ a, m k (a, b) * S.z i a = ∑ a, m k (b, a) * S.z i a

/-- **The slot embeddings intertwine the passages** (Lemma 13.19): `c (γ_i ⊗ I) = (I ⊗ γ_i) c_D`, with
`c` the passage of `K` through the carrier and `c_D` that of the code. -/
def Passes (c : Matrix (Y × G) (G × Y) 𝕜) (cD : Matrix (Y × S.X) (S.X × Y) 𝕜) : Prop :=
  ∀ i, c * (S.γ i ⊗ₖ (1 : Matrix Y Y 𝕜)) = ((1 : Matrix Y Y 𝕜) ⊗ₖ S.γ i) * cD

/-- The reader of the code through the inverse passage: `ρ'_x(y', y) = c_D^{-1}((x, y'), (y, p))`. -/
def readerInv (cD' : Matrix (S.X × Y) (Y × S.X) 𝕜) (x : S.X) : Matrix Y Y 𝕜 :=
  Matrix.of fun y' y => cD' (x, y') (y, S.point)

/-- The inverse passages intertwine through the slot embeddings. -/
theorem passes_inverse {c : Matrix (Y × G) (G × Y) 𝕜} {c' : Matrix (G × Y) (Y × G) 𝕜}
    {cD : Matrix (Y × S.X) (S.X × Y) 𝕜} {cD' : Matrix (S.X × Y) (Y × S.X) 𝕜}
    (inv : c' * c = 1) (invD : cD * cD' = 1) (passes : S.Passes c cD) (i : Fin S.slots) :
    (S.γ i ⊗ₖ (1 : Matrix Y Y 𝕜)) * cD' = c' * ((1 : Matrix Y Y 𝕜) ⊗ₖ S.γ i) := by
  calc
    _ = c' * c * (S.γ i ⊗ₖ (1 : Matrix Y Y 𝕜)) * cD' := by rw [inv, Matrix.one_mul]
    _ = c' * ((1 : Matrix Y Y 𝕜) ⊗ₖ S.γ i) * (cD * cD') := by
      rw [Matrix.mul_assoc c', passes i]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [invD, Matrix.mul_one]

/-- **(Lemma 13.19): the opened reader at copy `i`.** The right action of `z_i` on `F(Y)` is
`∑_x R_K(γ_i(e_x)) ⊗ ρ'_x`. -/
theorem rightAct_point {c : Matrix (Y × G) (G × Y) 𝕜} {c' : Matrix (G × Y) (Y × G) 𝕜}
    {cD : Matrix (Y × S.X) (S.X × Y) 𝕜} {cD' : Matrix (S.X × Y) (Y × S.X) 𝕜}
    (inv : c' * c = 1) (invD : cD * cD' = 1) (passes : S.Passes c cD) (i : Fin S.slots) :
    rightActM m c' (S.z i) = ∑ x, rightMulM m (fun k => S.γ i k x) ⊗ₖ S.readerInv cD' x := by
  have h := S.passes_inverse inv invD passes i
  have entry : ∀ s y' y, ∑ b, c' (s, y') (y, b) * S.z i b =
      ∑ x, S.γ i s x * cD' (x, y') (y, S.point) := by
    intro s y' y
    have hh := congrFun (congrFun h (s, y')) (y, S.point)
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at hh
    rw [hh, Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  ext ⟨k', y'⟩ ⟨k, y⟩
  simp only [rightActM, Matrix.of_apply, entry, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    rightMulM, readerInv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Lemmas 13.19 and 15.16: `∑_i L(z_i) R(z_i) = I_K ⊗ ρ'_p`** on the opening `F(Y)`. -/
theorem sum_leftMul_rightAct {c : Matrix (Y × G) (G × Y) 𝕜} {c' : Matrix (G × Y) (Y × G) 𝕜}
    {cD : Matrix (Y × S.X) (S.X × Y) 𝕜} {cD' : Matrix (S.X × Y) (Y × S.X) 𝕜}
    (inv : c' * c = 1) (invD : cD * cD' = 1) (passes : S.Passes c cD) (central : S.Central)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d))
    (mulUnit : ∀ i a, ∑ s, m i (a, s) * e s = if i = a then 1 else 0) :
    ∑ i, (leftMulM m (S.z i) ⊗ₖ (1 : Matrix Y Y 𝕜)) * rightActM m c' (S.z i) =
      (1 : Matrix G G 𝕜) ⊗ₖ S.readerInv cD' S.point := by
  have term : ∀ i x, leftMulM m (S.z i) * rightMulM m (fun k => S.γ i k x) =
      if x = S.point then rightMulM m (S.z i) else 0 := by
    intro i x
    have hc : leftMulM m (S.z i) = rightMulM m (S.z i) :=
      leftMulM_eq_rightMulM m (S.z i) (central i)
    rw [hc, rightMulM_mul m hm]
    have prod : (fun t => ∑ a, ∑ b, m t (a, b) * S.γ i a x * S.z i b) =
        if x = S.point then S.z i else 0 := by
      funext t
      rw [show (∑ a, ∑ b, m t (a, b) * S.γ i a x * S.z i b) = if x = S.point then S.γ i t x else 0 from
        S.mul i x S.point t]
      by_cases h : x = S.point
      · subst h; simp [z]
      · simp [h]
    rw [prod]
    by_cases h : x = S.point
    · simp [h]
    · simp only [h, ite_false]
      ext k' k
      simp [rightMulM]
  calc
    _ = ∑ i, ∑ x, (leftMulM m (S.z i) * rightMulM m (fun k => S.γ i k x)) ⊗ₖ
        ((1 : Matrix Y Y 𝕜) * S.readerInv cD' x) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [S.rightAct_point inv invD passes i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => (Matrix.mul_kronecker_mul _ _ _ _).symm
    _ = ∑ i, rightMulM m (S.z i) ⊗ₖ S.readerInv cD' S.point := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single S.point]
      · rw [term]; simp
      · intro x _ hx
        rw [term]
        simp [hx]
      · simp
    _ = _ := by
      have sumK : ∀ (A : Fin S.slots → Matrix G G 𝕜) (B : Matrix Y Y 𝕜),
          ∑ i, A i ⊗ₖ B = (∑ i, A i) ⊗ₖ B := by
        intro A B
        ext ⟨a, b⟩ ⟨a', b'⟩
        simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
      rw [sumK, ← rightMulM_sum, show (∑ i, S.z i) = e from funext fun k => by
        simp only [Finset.sum_apply, z]; exact S.sum k, rightMulM_unit m e mulUnit]

end PointedSlots

end SymPlGH.Evaluation.Odd.Structure
