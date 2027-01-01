module

public import SymPlGH.Paper.Section13StepsNumbering

/-!
# Numbered wires over an algebra of numberings given with its laws

The statements of Sections 13.7 and 13.8 rest on the laws of the algebra of numberings `N`, on
the laws of the maps `γ^{(i)}_j : L_i → N` ("the label of the wire `L_i` numbered `j`"), and on five
properties of the passage `P_{NY}` of the list wire through a wire `Y`: it is unitary on `N`, it
carries the unit, it respects the product, the maps `γ` slide through it, and maps that commute with
the passages commute with both actions. This file takes these as data (`NumAlg`, `NumWires`,
`ListPass`) and proves the statements from them; the algebra of numberings of one label wire and
that of a family of label wires (Lemma 13.29) are instances.

The passage `P_{NY}` may carry the wire `L_i` to another wire `L_{σ(i)}` of the family with the same
labels and numbers; then it carries `γ^{(i)}_j` to `γ^{(σ(i))}_j`.

Coordinates: `N` is the range of the projection `O` on `ℂ^K`; for a family in orthonormal
coordinates of `N`, `O = 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsNumberedAlgebra

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumbering
open scoped Matrix Kronecker

/-- **An algebra of numberings in coordinates**: the product `m` on `ℂ^K`, supported on the range
`N` of the projection `O`, associative, with the unit `u` on `N`. -/
structure NumAlg (K : Type) [Fintype K] [DecidableEq K] where
  m : Matrix K (K × K) ℂ
  u : K → ℂ
  O : Matrix K K ℂ
  O_idem : O * O = O
  O_adj : Oᴴ = O
  assoc : ∀ i a b c, ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c)
  unit_left : ∀ k b, ∑ a, m k (a, b) * u a = O k b
  unit_right : ∀ k b, ∑ a, m k (b, a) * u a = O k b
  out : O * m = m
  left : m * (O ⊗ₖ (1 : Matrix K K ℂ)) = m
  right : m * ((1 : Matrix K K ℂ) ⊗ₖ O) = m

variable {K : Type} [Fintype K] [DecidableEq K] (A : NumAlg K)

namespace NumAlg

/-- An element of `N`. -/
def InNum (w : K → ℂ) : Prop := A.O *ᵥ w = w

/-- The product of two elements. -/
def mul (w w' : K → ℂ) : K → ℂ := fun k => ∑ a, ∑ b, A.m k (a, b) * w a * w' b

/-- A central element of `N`. -/
def IsCentralNum (z : K → ℂ) : Prop := A.InNum z ∧ ∀ w, A.InNum w → A.mul z w = A.mul w z

variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- The left action of `w` on `N ⊗ Y`. -/
def lact (w : K → ℂ) : Matrix (K × Y) (K × Y) ℂ := leftMulM A.m w ⊗ₖ (1 : Matrix Y Y ℂ)

/-- The right action of `w` on `N ⊗ Y` through the inverse of a passage `Π : N ⊗ Y → Y ⊗ N`. -/
def ract (Pn : Matrix (Y × K) (K × Y) ℂ) (w : K → ℂ) : Matrix (K × Y) (K × Y) ℂ :=
  rightActM A.m Pnᴴ w

/-- A map of `N ⊗ Y` to `N ⊗ Y'`, supported on `N` on both sides. -/
def IsMap (T : Matrix (K × Y') (K × Y) ℂ) : Prop :=
  (A.O ⊗ₖ (1 : Matrix Y' Y' ℂ)) * T = T ∧ T * (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) = T

/-- A map that commutes with both actions, the right actions being taken through `Π` and `Pn`. -/
def Commutes (Pn₁ : Matrix (Y × K) (K × Y) ℂ) (Pn₂ : Matrix (Y' × K) (K × Y') ℂ)
    (T : Matrix (K × Y') (K × Y) ℂ) : Prop :=
  A.IsMap T ∧ ∀ w, A.InNum w → T * A.lact w = A.lact w * T ∧ T * A.ract Pn₁ w = A.ract Pn₂ w * T

end NumAlg

/-- **The label wires of a family in an algebra of numberings**: for each wire `i` its labels
`X i`, its numbers `J i`, and the images `γ^{(i)}_j(e_x)`; they lie in `N`, their right
multiplications are self-adjoint, `γ^{(i)}_j` is multiplicative on the basis, the images of one label
at two numbers are orthogonal, and both sums are the unit. -/
structure NumWires (ι : Type) (X : ι → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (J : ι → Type) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] where
  γ : ∀ i, J i → X i → K → ℂ
  inN : ∀ i j x, A.InNum (γ i j x)
  herm : ∀ i j x, (rightMulM A.m (γ i j x))ᴴ = rightMulM A.m (γ i j x)
  mul_same : ∀ i j x x', A.mul (γ i j x) (γ i j x') = if x = x' then γ i j x else 0
  mul_point : ∀ i j j' x, A.mul (γ i j x) (γ i j' x) = if j = j' then γ i j x else 0
  sum_x : ∀ i j, ∑ x, γ i j x = A.u
  sum_j : ∀ i x, ∑ j, γ i j x = A.u

namespace NumAlg

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem out_apply (k : K) (q : K × K) : ∑ j, A.O k j * A.m j q = A.m k q := by
  have h := congrFun (congrFun A.out k) q
  rwa [Matrix.mul_apply] at h

theorem left_apply (k a b : K) : ∑ a', A.m k (a', b) * A.O a' a = A.m k (a, b) := by
  conv_rhs => rw [← A.left]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb; simp [hb]
  · simp

theorem right_apply (k a b : K) : ∑ b', A.m k (a, b') * A.O b' b = A.m k (a, b) := by
  conv_rhs => rw [← A.right]
  symm
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro a' _ ha
    refine Finset.sum_eq_zero fun b' _ => ?_
    simp [ha]
  · simp

theorem O_leftMulM (w : K → ℂ) : A.O * leftMulM A.m w = leftMulM A.m w := by
  ext k' k
  simp only [Matrix.mul_apply, leftMulM, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← A.out_apply k' (a, k), Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem leftMulM_O (w : K → ℂ) : leftMulM A.m w * A.O = leftMulM A.m w := by
  ext k' k
  simp only [Matrix.mul_apply, leftMulM, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← A.right_apply k' a k, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem O_rightMulM (w : K → ℂ) : A.O * rightMulM A.m w = rightMulM A.m w := by
  ext k' k
  simp only [Matrix.mul_apply, rightMulM, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← A.out_apply k' (k, a), Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem rightMulM_O (w : K → ℂ) : rightMulM A.m w * A.O = rightMulM A.m w := by
  ext k' k
  simp only [Matrix.mul_apply, rightMulM, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← A.left_apply k' k a, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem O_rightActM {Z : Type} [Fintype Z] [DecidableEq Z] (c : Matrix (K × Z) (Z × K) ℂ)
    (w : K → ℂ) : (A.O ⊗ₖ (1 : Matrix Z Z ℂ)) * rightActM A.m c w = rightActM A.m c w := by
  ext ⟨k', y'⟩ ⟨k, y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have inner : ∀ j, ∑ y'', (A.O ⊗ₖ (1 : Matrix Z Z ℂ)) (k', y') (j, y'') *
      rightActM A.m c w (j, y'') (k, y) = A.O k' j * rightActM A.m c w (j, y') (k, y) := by
    intro j
    rw [Finset.sum_eq_single y']
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [Finset.sum_congr rfl fun j _ => inner j]
  simp only [rightActM, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← A.out_apply k' (k, t), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem O_lact (w : K → ℂ) : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * A.lact w = A.lact w := by
  rw [lact, ← Matrix.mul_kronecker_mul, Matrix.one_mul, O_leftMulM]

theorem rmul_lmul_comm (w z : K → ℂ) :
    rightMulM A.m z * leftMulM A.m w = leftMulM A.m w * rightMulM A.m z :=
  NumberedWires.rightMulM_leftMulM_of_assoc _ A.assoc w z

theorem rightMulM_mul (w w' : K → ℂ) :
    rightMulM A.m w * rightMulM A.m w' = rightMulM A.m (A.mul w' w) := by
  rw [SymPlGH.Evaluation.Odd.Structure.rightMulM_mul _ A.assoc]
  rfl

theorem rmul_zero : rightMulM A.m (fun _ => (0 : ℂ)) = 0 := by
  ext k k'; simp [rightMulM]

theorem rmul_unit : rightMulM A.m A.u = A.O := by
  ext k b
  simp only [rightMulM, Matrix.of_apply]
  exact A.unit_right k b

theorem leftMulM_unit_vec {x : K → ℂ} (hx : A.InNum x) : leftMulM A.m x *ᵥ A.u = x := by
  funext k
  have hk := congrFun hx k
  simp only [Matrix.mulVec, dotProduct, leftMulM, Matrix.of_apply] at hk ⊢
  rw [← hk]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← A.unit_right k a, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem rightMulM_unit_vec {w : K → ℂ} (hw : A.InNum w) : rightMulM A.m w *ᵥ A.u = w := by
  funext k
  have hk := congrFun hw k
  simp only [Matrix.mulVec, dotProduct, rightMulM, Matrix.of_apply] at hk ⊢
  rw [← hk]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← A.unit_left k b, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end NumAlg

/-- An adjoint criterion: maps of a resolution of `O ⊗ 1` by maps `N ⊗ Z → N` that carry `U` to
`V` have adjoints that carry `V` back to `U`. -/
theorem adjoint_of_resolution' {Z ι : Type} [Fintype Z] [DecidableEq Z] [Fintype ι] [DecidableEq ι]
    (B : ι → Matrix K (K × Z) ℂ) (res : ∑ j, (B j)ᴴ * B j = A.O ⊗ₖ (1 : Matrix Z Z ℂ))
    (orth : ∀ i j, B i * (B j)ᴴ = if i = j then A.O else 0) (U : Matrix (K × Z) (K × Z) ℂ)
    (V : Matrix K K ℂ) (hU : (A.O ⊗ₖ (1 : Matrix Z Z ℂ)) * U = U) (hV : V * A.O = V)
    (comm : ∀ j, B j * U = V * B j) (i : ι) : U * (B i)ᴴ = (B i)ᴴ * V := by
  calc U * (B i)ᴴ = (∑ j, (B j)ᴴ * B j) * U * (B i)ᴴ := by rw [res, hU]
    _ = ∑ j, (B j)ᴴ * V * (B j * (B i)ᴴ) := by
        rw [Matrix.sum_mul, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_assoc ((B j)ᴴ), comm, ← Matrix.mul_assoc ((B j)ᴴ) V, Matrix.mul_assoc]
    _ = (B i)ᴴ * V := by
        simp only [orth]
        rw [Finset.sum_eq_single i]
        · simp only [ite_true]; rw [Matrix.mul_assoc, hV]
        · intro j _ hj; simp [hj]
        · simp

namespace NumWires

variable {A} {ι : Type} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (W : NumWires A ι X J)

/-- `γ^{(i)}_j : L_i → N`, as a matrix. -/
def Gam (i : ι) (j : J i) : Matrix K (X i) ℂ := Matrix.of fun k x => W.γ i j x k

/-- `β^{(i)}_j (η ⊗ v) = η γ^{(i)}_j(v)`. -/
def beta (i : ι) (j : J i) : Matrix K (K × X i) ℂ := A.m * ((1 : Matrix K K ℂ) ⊗ₖ W.Gam i j)

/-- The right multiplication by `γ^{(i)}_j(e_x)`. -/
abbrev rimg (i : ι) (j : J i) (x : X i) : Matrix K K ℂ := rightMulM A.m (W.γ i j x)

theorem beta_apply (i : ι) (j : J i) (k η : K) (x : X i) :
    W.beta i j k (η, x) = W.rimg i j x k η := by
  simp only [beta, Gam, rightMulM, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem rimg_mul_same (i : ι) (j : J i) (x x' : X i) :
    W.rimg i j x * W.rimg i j x' = if x = x' then W.rimg i j x else 0 := by
  rw [NumAlg.rightMulM_mul, W.mul_same i j x' x]
  by_cases h : x = x'
  · subst h; simp
  · simp only [Ne.symm h, h, ite_false]; exact A.rmul_zero

theorem rimg_mul_point (i : ι) (j j' : J i) (x : X i) :
    W.rimg i j x * W.rimg i j' x = if j = j' then W.rimg i j x else 0 := by
  rw [NumAlg.rightMulM_mul, W.mul_point i j' j x]
  by_cases h : j = j'
  · subst h; simp
  · simp only [Ne.symm h, h, ite_false]; exact A.rmul_zero

theorem sum_rimg_x (i : ι) (j : J i) : ∑ x, W.rimg i j x = A.O := by
  rw [← rightMulM_sum, W.sum_x, A.rmul_unit]

theorem sum_rimg_j (i : ι) (x : X i) : ∑ j, W.rimg i j x = A.O := by
  rw [← rightMulM_sum, W.sum_j, A.rmul_unit]

/-- **Lemma 13.19(c) for the wire `L_i`**: `β^{(i)}_j β^{(i)*}_{j'} = [j = j'] O`. -/
theorem beta_mul_adjoint (i : ι) (j j' : J i) :
    W.beta i j * (W.beta i j')ᴴ = if j = j' then A.O else 0 := by
  have blocks : W.beta i j * (W.beta i j')ᴴ = ∑ x, W.rimg i j x * (W.rimg i j' x)ᴴ := by
    ext k k'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, beta_apply,
      Matrix.sum_apply]
    rw [Finset.sum_comm]
  rw [blocks]
  simp only [W.herm, rimg_mul_point]
  by_cases h : j = j'
  · subst h; simp only [ite_true]; exact W.sum_rimg_x i j
  · simp [h]

/-- **Lemma 13.19(c) for the wire `L_i`**: `∑_j β^{(i)*}_j β^{(i)}_j = O ⊗ 1`; with the previous
statement, the `β^{(i)}_j` form a unitary from `N ⊗ L_i` onto the direct sum of `d_i` copies of
`N`. -/
theorem sum_beta_adjoint_mul (i : ι) :
    ∑ j, (W.beta i j)ᴴ * W.beta i j = A.O ⊗ₖ (1 : Matrix (X i) (X i) ℂ) := by
  ext ⟨η, x⟩ ⟨η', x'⟩
  have entry : ∀ j, ((W.beta i j)ᴴ * W.beta i j) (η, x) (η', x') =
      (W.rimg i j x * W.rimg i j x') η η' := by
    intro j
    conv_rhs => rw [← show (W.rimg i j x)ᴴ = W.rimg i j x from W.herm i j x]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, beta_apply]
  simp only [Matrix.sum_apply, entry, rimg_mul_same, kroneckerMap_apply, Matrix.one_apply]
  by_cases h : x = x'
  · subst h
    simp only [ite_true, mul_one]
    rw [← Matrix.sum_apply, W.sum_rimg_j]
  · simp [h]

theorem beta_leftAction (i : ι) (j : J i) (w : K → ℂ) :
    W.beta i j * A.lact w = leftMulM A.m w * W.beta i j := by
  ext k ⟨η, x⟩
  have h := congrFun (congrFun (A.rmul_lmul_comm w (W.γ i j x)) k) η
  simp only [Matrix.mul_apply] at h
  simp only [NumAlg.lact, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    beta_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact h

end NumWires

/-- A vector of `ℂ^K` as a column. -/
def col (v : K → ℂ) : Matrix K Unit ℂ := Matrix.of fun k _ => v k

/-- **The passage of the list wire through a wire `Y`** (Lemma 13.19(a,b)): the passage
`P_{NY} : N ⊗ Y → Y ⊗ N` (`Pn`), with the passages `p i : L_{σ(i)} ⊗ Y → Y ⊗ L_{σ(i)}` (the labels of `L_i` being those of `L_{σ(i)}` by `eX i`) of the wires of the
family through `Y`. It is supported on `N`, unitary on `N`, carries the unit across, respects the
product, and carries `γ^{(i)}_j(v)` across as `p i` carries `v`, the image coming out as
`γ^{(σ(i))}_j`. -/
structure ListPass {ι : Type} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (W : NumWires A ι X J)
    (σ : ι → ι) (eX : ∀ i, X i ≃ X (σ i)) (eJ : ∀ i, J i → J (σ i))
    (Y : Type) [Fintype Y] [DecidableEq Y] where
  p : ∀ i, Matrix (Y × X (σ i)) (X (σ i) × Y) ℂ
  Pn : Matrix (Y × K) (K × Y) ℂ
  proj : ((1 : Matrix Y Y ℂ) ⊗ₖ A.O) * Pn = Pn
  reg : Pn * (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) = Pn
  iso : Pnᴴ * Pn = A.O ⊗ₖ (1 : Matrix Y Y ℂ)
  coiso : Pn * Pnᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ A.O
  unit : ∀ y' v y, ∑ t, A.u t * Pn (y', v) (t, y) = if y' = y then A.u v else 0
  mul : ∀ y' v x y'' y, ∑ t, Pn (y', v) (t, y) * A.m t (x, y'') =
      ∑ y₁, ∑ s', ∑ t, Pn (y₁, s') (y'', y) * Pn (y', t) (x, y₁) * A.m v (t, s')
  slide : ∀ i j x (e : Matrix Y Unit ℂ), Pn * (col (W.γ i j x) ⊗ₖ e) =
      ∑ b, (passageBlock (p i) b (eX i x) * e) ⊗ₖ col (W.γ (σ i) (eJ i j) b)

namespace NumWires

variable {A} {ι : Type} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (W : NumWires A ι X J)

/-- **Lemma 13.19, the equation**, read through a passage `P_{N L_i}` of the list wire through
`L_i`: if `γ^{(i)}_j(v) η' = ∑_k η'_k γ^{(i)}_j(v_k)` for `P⁻¹(v ⊗ η') = ∑_k η'_k ⊗ v_k` (`selfEq`), then
`β^{(i)}_j` carries the right action of `N` on `N ⊗ L_i` to the right multiplication. -/
theorem beta_rightAction (i : ι) (j : J i) (SP : Matrix (X i × K) (K × X i) ℂ)
    (selfEq : A.m * (W.Gam i j ⊗ₖ A.O) = A.m * ((1 : Matrix K K ℂ) ⊗ₖ W.Gam i j) * SPᴴ)
    (w : K → ℂ) (hw : A.InNum w) :
    W.beta i j * A.ract SP w = rightMulM A.m w * W.beta i j := by
  have hw' := fun b' => congrFun hw b'
  simp only [Matrix.mulVec, dotProduct] at hw'
  refine mulWith_rightActM A.m A.assoc _ _ w fun t y => ?_
  have E := congrFun (congrFun selfEq t)
  have lhs : ∀ b', (A.m * (W.Gam i j ⊗ₖ A.O)) t (y, b') = ∑ a, ∑ b, A.m t (a, b) * W.Gam i j a y * A.O b b' := by
    intro b'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [kroneckerMap_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have rhs : ∀ b', (A.m * ((1 : Matrix K K ℂ) ⊗ₖ W.Gam i j) * SPᴴ) t (y, b') =
      ∑ s', ∑ y', (∑ c, A.m t (s', c) * W.Gam i j c y') * SPᴴ (s', y') (y, b') := by
    intro b'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [mulWith_apply]
  calc ∑ a, ∑ b, A.m t (a, b) * W.Gam i j a y * w b
      = ∑ a, ∑ b, A.m t (a, b) * W.Gam i j a y * ∑ b', A.O b b' * w b' := by
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hw' b]
    _ = ∑ b', (∑ a, ∑ b, A.m t (a, b) * W.Gam i j a y * A.O b b') * w b' := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [NumberedWires.sum3_rot'']
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ b', (∑ s', ∑ y', (∑ c, A.m t (s', c) * W.Gam i j c y') * SPᴴ (s', y') (y, b')) * w b' := by
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [← lhs, ← rhs, E]
    _ = _ := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

/-- `β^{(i)*}_j(η) = ∑_a η γ^{(i)}_j(e_a) ⊗ e_a`. -/
theorem beta_adjoint_apply (i : ι) (j : J i) (η : K) (a : X i) (k : K) :
    (W.beta i j)ᴴ (η, a) k = W.rimg i j a η k := by
  rw [Matrix.conjTranspose_apply, beta_apply, ← Matrix.conjTranspose_apply, W.herm]

/-- **Lemma 13.19, the maps `β^*`**: each `β^{(i)*}_j` commutes with both actions. -/
theorem beta_adjoint_actions (i : ι) (j : J i) (SP : Matrix (X i × K) (K × X i) ℂ)
    (selfEq : ∀ j, A.m * (W.Gam i j ⊗ₖ A.O) = A.m * ((1 : Matrix K K ℂ) ⊗ₖ W.Gam i j) * SPᴴ)
    (w : K → ℂ) (hw : A.InNum w) :
    A.lact w * (W.beta i j)ᴴ = (W.beta i j)ᴴ * leftMulM A.m w ∧
      A.ract SP w * (W.beta i j)ᴴ = (W.beta i j)ᴴ * rightMulM A.m w := by
  have res := W.sum_beta_adjoint_mul i
  have orth := W.beta_mul_adjoint i
  exact ⟨adjoint_of_resolution' A _ res orth _ _ (A.O_lact w) (A.leftMulM_O w)
      (fun j' => W.beta_leftAction i j' w) j,
    adjoint_of_resolution' A _ res orth _ _ (A.O_rightActM _ w) (A.rightMulM_O w)
      (fun j' => W.beta_rightAction i j' SP (selfEq j') w hw) j⟩

end NumWires

namespace NumAlg

variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- **Maps that commute with the passages commute with both actions** (Lemma 13.19(d)): if
`(1 ⊗ f) P_{NY}⁻¹ = P_{NY'}⁻¹ (f ⊗ 1)`, then `1 ⊗ f` commutes with the left and with the right action
of every element. -/
theorem kron_commutes (Pn₁ : Matrix (Y × K) (K × Y) ℂ) (Pn₂ : Matrix (Y' × K) (K × Y') ℂ)
    (f : Matrix Y' Y ℂ)
    (nat : ((1 : Matrix K K ℂ) ⊗ₖ f) * Pn₁ᴴ = Pn₂ᴴ * (f ⊗ₖ (1 : Matrix K K ℂ))) (w : K → ℂ) :
    ((1 : Matrix K K ℂ) ⊗ₖ f) * A.lact w = A.lact w * ((1 : Matrix K K ℂ) ⊗ₖ f) ∧
      ((1 : Matrix K K ℂ) ⊗ₖ f) * A.ract Pn₁ w = A.ract Pn₂ w * ((1 : Matrix K K ℂ) ⊗ₖ f) :=
  ⟨SymPlGH.Paper.AdjoiningNumbering.leftAction_carrierMap _ f w,
    SymPlGH.Paper.AdjoiningNumbering.rightActM_carrierMap _ _ _ f nat w⟩

end NumAlg

namespace ListPass

variable {A} {ι : Type} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] {W : NumWires A ι X J}
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The passage of the wire `L_i` through `Y`, for a passage that carries each wire to itself. -/
def listWirePass (L : ListPass A W id (fun _ => Equiv.refl _) (fun _ j => j) Y) (i : ι) :
    Matrix (Y × X i) (X i × Y) ℂ := L.p i

/-- **The slide in matrix form**, for a passage that carries each wire to itself:
`P_{NY} (γ^{(i)}_j ⊗ 1) = (1 ⊗ γ^{(i)}_j) p_i`. -/
theorem slide_mat (L : ListPass A W id (fun _ => Equiv.refl _) (fun _ j => j) Y) (i : ι) (j : J i) :
    L.Pn * (W.Gam i j ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ W.Gam i j) * L.listWirePass i := by
  ext ⟨y', t⟩ ⟨x, y⟩
  have e := congrFun (congrFun (L.slide i j x (Matrix.of fun z (_ : Unit) => if z = y then 1 else 0))
    (y', t)) ((), ())
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.mul_apply, Matrix.of_apply, col,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    NumWires.Gam, passageBlock, Equiv.refl_apply, id, listWirePass] at e ⊢
  rw [e]
  rw [Finset.sum_eq_single y']
  · simp only [ite_true, one_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  · intro b _ hb; simp [Ne.symm hb]
  · simp

end ListPass

namespace NumWires

variable {A} {ι : Type} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (W : NumWires A ι X J)

theorem O_Gam (i : ι) (j : J i) : A.O * W.Gam i j = W.Gam i j := by
  ext t x
  have h := congrFun (W.inN i j x) t
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Gam, Matrix.of_apply] using h

/-- **Lemma 13.19(c), the last clause, for two wires**: passing `L_s` through `L_t` exchanges the
numbered wires, `γ^{(s)}_j(v) γ^{(t)}_{j'}(v') = ∑_k γ^{(t)}_{j'}(v'_k) γ^{(s)}_j(v_k)` for
`P_{st}(v ⊗ v') = ∑_k v'_k ⊗ v_k`. The inputs: the equation of Lemma 13.19 for the wire `L_s` through
the passage `SP` of the list wire through `L_s`, the slide of `γ^{(t)}_{j'}` through it with the
passage `p = P_{ts}` of `L_t` through `L_s`, and `p` unitary, `P_{st} = p^*`. -/
theorem mul_exchange (s t : ι) (j : J s) (j' : J t) (SP : Matrix (X s × K) (K × X s) ℂ)
    (p : Matrix (X s × X t) (X t × X s) ℂ)
    (selfEq : A.m * (W.Gam s j ⊗ₖ A.O) = A.m * ((1 : Matrix K K ℂ) ⊗ₖ W.Gam s j) * SPᴴ)
    (iso : SPᴴ * SP = A.O ⊗ₖ (1 : Matrix (X s) (X s) ℂ))
    (slide : SP * (W.Gam t j' ⊗ₖ (1 : Matrix (X s) (X s) ℂ)) =
      ((1 : Matrix (X s) (X s) ℂ) ⊗ₖ W.Gam t j') * p)
    (pu : p * pᴴ = 1) :
    A.m * (W.Gam s j ⊗ₖ W.Gam t j') = A.m * (W.Gam t j' ⊗ₖ W.Gam s j) * pᴴ := by
  have back : SPᴴ * ((1 : Matrix (X s) (X s) ℂ) ⊗ₖ W.Gam t j') =
      (W.Gam t j' ⊗ₖ (1 : Matrix (X s) (X s) ℂ)) * pᴴ := by
    have h := congrArg (fun M => SPᴴ * M * pᴴ) slide
    simp only at h
    rw [← Matrix.mul_assoc, iso, ← Matrix.mul_kronecker_mul, Matrix.one_mul, O_Gam, Matrix.mul_assoc,
      Matrix.mul_assoc, pu, Matrix.mul_one] at h
    exact h.symm
  calc A.m * (W.Gam s j ⊗ₖ W.Gam t j')
      = A.m * (W.Gam s j ⊗ₖ A.O) * ((1 : Matrix (X s) (X s) ℂ) ⊗ₖ W.Gam t j') := by
        rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, O_Gam]
    _ = A.m * ((1 : Matrix K K ℂ) ⊗ₖ W.Gam s j) * (SPᴴ * ((1 : Matrix (X s) (X s) ℂ) ⊗ₖ W.Gam t j')) := by
        rw [selfEq]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [back, ← Matrix.mul_assoc, Matrix.mul_assoc A.m, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          Matrix.mul_one]

/-- `β^{(s,t)}_{jj'}(η ⊗ v ⊗ v') = η γ^{(s)}_j(v) γ^{(t)}_{j'}(v')`. -/
def beta₂ (s t : ι) (j : J s) (j' : J t) : Matrix K (K × (X s × X t)) ℂ :=
  A.m * ((1 : Matrix K K ℂ) ⊗ₖ (A.m * (W.Gam s j ⊗ₖ W.Gam t j')))

/-- **Lemma 13.19(c) for a pair of wires**: `β^{(t,s)}_{j'j} (1 ⊗ P_{st}) = β^{(s,t)}_{jj'}`. -/
theorem beta₂_exchange (s t : ι) (j : J s) (j' : J t) (SP : Matrix (X s × K) (K × X s) ℂ)
    (p : Matrix (X s × X t) (X t × X s) ℂ)
    (selfEq : A.m * (W.Gam s j ⊗ₖ A.O) = A.m * ((1 : Matrix K K ℂ) ⊗ₖ W.Gam s j) * SPᴴ)
    (iso : SPᴴ * SP = A.O ⊗ₖ (1 : Matrix (X s) (X s) ℂ))
    (slide : SP * (W.Gam t j' ⊗ₖ (1 : Matrix (X s) (X s) ℂ)) =
      ((1 : Matrix (X s) (X s) ℂ) ⊗ₖ W.Gam t j') * p)
    (pu : p * pᴴ = 1) :
    W.beta₂ t s j' j * ((1 : Matrix K K ℂ) ⊗ₖ pᴴ) = W.beta₂ s t j j' := by
  unfold beta₂
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    ← W.mul_exchange s t j j' SP p selfEq iso slide pu]

end NumWires

/-! ### Lemma 13.20: maps taken at numbered wires -/

section NumberedMaps

variable {Y Y' Z X' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  [Fintype Z] [DecidableEq Z] [Fintype X'] [DecidableEq X']

/-- `P⁻¹(y ⊗ w)` read at the label `a` of `Y`. -/
def listPv (Pn : Matrix (Y × K) (K × Y) ℂ) (a y : Y) (w : K → ℂ) : K → ℂ :=
  fun t => ∑ h, Pnᴴ (t, a) (y, h) * w h

theorem blk_ract (Pn : Matrix (Y × K) (K × Y) ℂ) (w : K → ℂ) (a b : Y) :
    (Matrix.of fun p q => A.ract Pn w (p, a) (q, b)) = rightMulM A.m (listPv Pn a b w) := by
  ext k' k
  simp [NumAlg.ract, rightActM, rightMulM, listPv]

theorem blk_one_kron (f : Matrix Y' Y ℂ) (a : Y') (b : Y) :
    (Matrix.of fun p q => ((1 : Matrix K K ℂ) ⊗ₖ f) (p, a) (q, b)) = f a b • (1 : Matrix K K ℂ) := by
  ext k' k
  simp [Matrix.one_apply, mul_comm]

/-- **The map `t` with numbered wires at its label legs** (Lemma 13.20(b)):
`t_J = (1 ⊗ t)(β_J^* ⊗ 1) : N ⊗ X' → N ⊗ Y`, for a map `β_J^* : N → N ⊗ Z`. -/
def numMap (Bt : Matrix (K × Z) K ℂ) (t : Matrix Y (Z × X') ℂ) : Matrix (K × Y) (K × X') ℂ :=
  Matrix.of fun p q => ∑ a, t p.2 (a, q.2) * Bt (p.1, a) q.1

theorem blk_numMap (Bt : Matrix (K × Z) K ℂ) (t : Matrix Y (Z × X') ℂ) (y : Y) (x : X') :
    (Matrix.of fun p q => numMap Bt t (p, y) (q, x)) = ∑ a, t y (a, x) • colBlock Bt a := by
  ext p q
  simp [numMap, colBlock, Matrix.sum_apply, Matrix.smul_apply]

/-- **Lemma 13.20(b) over the algebra**: if the blocks of `β_J^*` lie in `N`, commute with the left
multiplications and slide through the passage of the list wire through `Z`, and if `t : Z ⊗ X' → Y`
commutes with the passages (`nat`), the passage through `Z ⊗ X'` being the passage through `X'`
followed by that through `Z` (`comp`), then `t_J` commutes with both actions. -/
theorem numMap_commutes (Bt : Matrix (K × Z) K ℂ) (t : Matrix Y (Z × X') ℂ)
    (PZ : Matrix (Z × K) (K × Z) ℂ) (PX : Matrix (X' × K) (K × X') ℂ) (PY : Matrix (Y × K) (K × Y) ℂ)
    (PZX : Matrix ((Z × X') × K) (K × (Z × X')) ℂ)
    (supL : ∀ a, A.O * colBlock Bt a = colBlock Bt a) (supR : ∀ a, colBlock Bt a * A.O = colBlock Bt a)
    (left : ∀ a w, colBlock Bt a * leftMulM A.m w = leftMulM A.m w * colBlock Bt a)
    (slideB : ∀ a v, A.InNum v → ∑ a', rightMulM A.m (listPv PZ a a' v) * colBlock Bt a' =
      colBlock Bt a * rightMulM A.m v)
    (pvIn : ∀ x' x w, A.InNum (listPv PX x' x w))
    (comp : ∀ a a' x' x w, A.InNum w → listPv PZX (a, x') (a', x) w = listPv PZ a a' (listPv PX x' x w))
    (nat : ((1 : Matrix K K ℂ) ⊗ₖ t) * PZXᴴ = PYᴴ * (t ⊗ₖ (1 : Matrix K K ℂ))) :
    A.Commutes PX PY (numMap Bt t) := by
  have natR := fun w => (A.kron_commutes PZX PY t nat w).2
  refine ⟨⟨?_, ?_⟩, fun w hw => ⟨?_, ?_⟩⟩
  · refine blk_ext fun y x => ?_
    refine (blk_kron_mul _ _ y x).trans ?_
    rw [blk_numMap, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Matrix.mul_smul, supL]
  · refine blk_ext fun y x => ?_
    refine (blk_mul_kron _ _ y x).trans ?_
    rw [blk_numMap, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [Matrix.smul_mul, supR]
  · refine blk_ext fun y x => ?_
    refine (blk_mul_kron _ _ y x).trans (Eq.trans ?_ (blk_kron_mul _ _ y x).symm)
    rw [blk_numMap, Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Matrix.smul_mul, Matrix.mul_smul, left]
  · have natB : ∀ (y : Y) (q : Z × X'), ∑ c : Z × X', t y c • rightMulM A.m (listPv PZX c q w) =
        ∑ c, t c q • rightMulM A.m (listPv PY y c w) := by
      intro y q
      have e := congrArg (fun M => Matrix.of fun p r => M (p, y) (r, q)) (natR w)
      simp only [numBlk_mul] at e
      simp only [blk_one_kron, blk_ract, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one] at e
      exact e
    refine blk_ext fun y x => ?_
    refine (numBlk_mul _ _ y x).trans (Eq.trans ?_ (numBlk_mul _ _ y x).symm)
    simp only [blk_ract, blk_numMap, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    calc ∑ x', ∑ a, t y (a, x') • (colBlock Bt a * rightMulM A.m (listPv PX x' x w))
        = ∑ x', ∑ a, t y (a, x') • ∑ a', rightMulM A.m (listPv PZX (a, x') (a', x) w) * colBlock Bt a' := by
          refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun a _ => ?_
          rw [← slideB a _ (pvIn x' x w)]
          simp only [comp _ _ _ _ _ hw]
      _ = ∑ a', (∑ c : Z × X', t y c • rightMulM A.m (listPv PZX c (a', x) w)) * colBlock Bt a' := by
          simp only [Fintype.sum_prod_type, Matrix.sum_mul, Finset.smul_sum, Matrix.smul_mul]
          exact sum3_swap13_gen _
      _ = ∑ a', (∑ c, t c (a', x) • rightMulM A.m (listPv PY y c w)) * colBlock Bt a' := by
          simp only [natB]
      _ = _ := by
          simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul]
          exact Finset.sum_comm

/-- `t ↦ t_J` is linear. -/
theorem numMap_linear (Bt : Matrix (K × Z) K ℂ) (c : ℂ) (t t' : Matrix Y (Z × X') ℂ) :
    numMap Bt (c • t + t') = c • numMap Bt t + numMap Bt t' := by
  ext p q
  simp only [numMap, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

end NumberedMaps

namespace NumWires

section Words

variable {A} {ι : Type} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (W : NumWires A ι X J)
  {Z : Type} [Fintype Z] [DecidableEq Z]

omit [DecidableEq K] in
/-- The passage through `Y₁ ⊗ Y₂` one factor after the other: `Y₂` first, then `Y₁`. -/
theorem pv_successive {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    (P₁ : Matrix (Y₁ × K) (K × Y₁) ℂ) (P₂ : Matrix (Y₂ × K) (K × Y₂) ℂ) (a₁ y₁ : Y₁) (a₂ y₂ : Y₂)
    (w : K → ℂ) :
    listPv (successiveCarrierPassage P₁ P₂) (a₁, a₂) (y₁, y₂) w = listPv P₁ a₁ y₁ (listPv P₂ a₂ y₂ w) := by
  funext t
  rw [listPv, successiveCarrierPassage_adjoint]
  simp only [successiveCablePassage, passageBlock, Matrix.mul_apply, listPv, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The column blocks of `β^{(i)*}_j` are the right multiplications `R_{γ^{(i)}_j(e_x)}`. -/
theorem colBlock_beta_adjoint (i : ι) (j : J i) (x : X i) :
    colBlock (W.beta i j)ᴴ x = W.rimg i j x := by
  ext η k; exact W.beta_adjoint_apply i j η x k

/-- The slide of `β^{(i)*}_j` in blocks. -/
theorem rimg_colSlide (i : ι) (j : J i) (SP : Matrix (X i × K) (K × X i) ℂ)
    (selfEq : ∀ j, A.m * (W.Gam i j ⊗ₖ A.O) = A.m * ((1 : Matrix K K ℂ) ⊗ₖ W.Gam i j) * SPᴴ)
    (x : X i) (v : K → ℂ) (hv : A.InNum v) :
    ∑ x', rightMulM A.m (listPv SP x x' v) * W.rimg i j x' = W.rimg i j x * rightMulM A.m v := by
  have h := (W.beta_adjoint_actions i j SP selfEq v hv).2
  have e := congrArg (fun M => colBlock M x) h
  simp only [colBlock_mul, colBlock_mul_right, colBlock_beta_adjoint] at e
  simpa only [blk_ract] using e

/-- The slide of `β^{(i)}_j` in blocks. -/
theorem rimg_rowSlide (i : ι) (j : J i) (SP : Matrix (X i × K) (K × X i) ℂ)
    (selfEq : A.m * (W.Gam i j ⊗ₖ A.O) = A.m * ((1 : Matrix K K ℂ) ⊗ₖ W.Gam i j) * SPᴴ)
    (x : X i) (v : K → ℂ) (hv : A.InNum v) :
    ∑ x', W.rimg i j x' * rightMulM A.m (listPv SP x' x v) = rightMulM A.m v * W.rimg i j x := by
  have h := W.beta_rightAction i j SP selfEq v hv
  have e := congrArg (fun M => rowBlock M x) h
  simp only [rowBlock_mul, rowBlock_mul_left] at e
  have rb : ∀ x', rowBlock (W.beta i j) x' = W.rimg i j x' := fun x' => by
    ext k η; exact W.beta_apply i j k η x'
  simpa only [rb, blk_ract] using e

/-- **A word of numbered wires, adjoint form**: from `β_J^* : N → N ⊗ Z` to
`β_{J,(i,j)}^* : N → N ⊗ Z ⊗ L_i`, whose blocks are `C_z R_{γ^{(i)}_j(e_x)}`. -/
def consAdj (Bt : Matrix (K × Z) K ℂ) (i : ι) (j : J i) : Matrix (K × (Z × X i)) K ℂ :=
  Matrix.of fun p k => (colBlock Bt p.2.1 * W.rimg i j p.2.2) p.1 k

/-- **A word of numbered wires**: from `β_J : N ⊗ Z → N` to `β_{J,(i,j)} : N ⊗ Z ⊗ L_i → N`,
`η ⊗ z ⊗ v ↦ β_J(η ⊗ z) γ^{(i)}_j(v)`. -/
def cons (B : Matrix K (K × Z) ℂ) (i : ι) (j : J i) : Matrix K (K × (Z × X i)) ℂ :=
  Matrix.of fun k q => (W.rimg i j q.2.2 * rowBlock B q.2.1) k q.1

theorem colBlock_consAdj (Bt : Matrix (K × Z) K ℂ) (i : ι) (j : J i) (z : Z) (x : X i) :
    colBlock (W.consAdj Bt i j) (z, x) = colBlock Bt z * W.rimg i j x := by
  ext η k; rfl

theorem rowBlock_cons (B : Matrix K (K × Z) ℂ) (i : ι) (j : J i) (z : Z) (x : X i) :
    rowBlock (W.cons B i j) (z, x) = W.rimg i j x * rowBlock B z := by
  ext k η; rfl

/-- **Lemma 13.20(a), one more leg, adjoint form**: the four properties of the blocks of `β_J^*`
(in `N` on both sides, commuting with the left multiplications, sliding through the passage of the
list wire) pass to `β_{J,(i,j)}^*`, the passage through `Z ⊗ L_i` being that through `L_i` followed by
that through `Z`. -/
theorem consAdj_props (Bt : Matrix (K × Z) K ℂ) (i : ι) (j : J i)
    (PZ : Matrix (Z × K) (K × Z) ℂ) (SP : Matrix (X i × K) (K × X i) ℂ)
    (PZX : Matrix ((Z × X i) × K) (K × (Z × X i)) ℂ)
    (selfEq : ∀ j, A.m * (W.Gam i j ⊗ₖ A.O) = A.m * ((1 : Matrix K K ℂ) ⊗ₖ W.Gam i j) * SPᴴ)
    (supL : ∀ a, A.O * colBlock Bt a = colBlock Bt a) (supR : ∀ a, colBlock Bt a * A.O = colBlock Bt a)
    (left : ∀ a w, colBlock Bt a * leftMulM A.m w = leftMulM A.m w * colBlock Bt a)
    (slideB : ∀ a v, A.InNum v → ∑ a', rightMulM A.m (listPv PZ a a' v) * colBlock Bt a' =
      colBlock Bt a * rightMulM A.m v)
    (pvIn : ∀ x' x w, A.InNum (listPv SP x' x w))
    (comp : ∀ a a' x' x w, A.InNum w → listPv PZX (a, x') (a', x) w = listPv PZ a a' (listPv SP x' x w)) :
    (∀ a, A.O * colBlock (W.consAdj Bt i j) a = colBlock (W.consAdj Bt i j) a) ∧
      (∀ a, colBlock (W.consAdj Bt i j) a * A.O = colBlock (W.consAdj Bt i j) a) ∧
      (∀ a w, colBlock (W.consAdj Bt i j) a * leftMulM A.m w =
        leftMulM A.m w * colBlock (W.consAdj Bt i j) a) ∧
      (∀ a v, A.InNum v → ∑ a', rightMulM A.m (listPv PZX a a' v) * colBlock (W.consAdj Bt i j) a' =
        colBlock (W.consAdj Bt i j) a * rightMulM A.m v) := by
  refine ⟨fun ⟨z, x⟩ => ?_, fun ⟨z, x⟩ => ?_, fun ⟨z, x⟩ w => ?_, fun ⟨z, x⟩ v hv => ?_⟩
  · rw [colBlock_consAdj, ← Matrix.mul_assoc, supL]
  · rw [colBlock_consAdj, Matrix.mul_assoc, A.rightMulM_O]
  · rw [colBlock_consAdj, Matrix.mul_assoc, A.rmul_lmul_comm, ← Matrix.mul_assoc, left,
      Matrix.mul_assoc]
  · rw [Fintype.sum_prod_type]
    simp only [colBlock_consAdj, comp _ _ _ _ _ hv]
    rw [Finset.sum_comm]
    calc ∑ x', ∑ z', rightMulM A.m (listPv PZ z z' (listPv SP x x' v)) * (colBlock Bt z' * W.rimg i j x')
        = ∑ x', colBlock Bt z * rightMulM A.m (listPv SP x x' v) * W.rimg i j x' := by
          refine Finset.sum_congr rfl fun x' _ => ?_
          simp only [← Matrix.mul_assoc]
          rw [← Matrix.sum_mul, slideB z _ (pvIn x x' v)]
      _ = _ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_sum, W.rimg_colSlide i j SP selfEq x v hv]

/-- **Lemma 13.20(a), one more leg**: the corresponding properties of the blocks of `β_J`. -/
theorem cons_props (B : Matrix K (K × Z) ℂ) (i : ι) (j : J i)
    (PZ : Matrix (Z × K) (K × Z) ℂ) (SP : Matrix (X i × K) (K × X i) ℂ)
    (PZX : Matrix ((Z × X i) × K) (K × (Z × X i)) ℂ)
    (selfEq : A.m * (W.Gam i j ⊗ₖ A.O) = A.m * ((1 : Matrix K K ℂ) ⊗ₖ W.Gam i j) * SPᴴ)
    (left : ∀ a w, rowBlock B a * leftMulM A.m w = leftMulM A.m w * rowBlock B a)
    (slideB : ∀ a v, A.InNum v → ∑ a', rowBlock B a' * rightMulM A.m (listPv PZ a' a v) =
      rightMulM A.m v * rowBlock B a)
    (pvIn : ∀ x' x w, A.InNum (listPv SP x' x w))
    (comp : ∀ a a' x' x w, A.InNum w → listPv PZX (a', x') (a, x) w = listPv PZ a' a (listPv SP x' x w)) :
    (∀ a w, rowBlock (W.cons B i j) a * leftMulM A.m w = leftMulM A.m w * rowBlock (W.cons B i j) a) ∧
      (∀ a v, A.InNum v → ∑ a', rowBlock (W.cons B i j) a' * rightMulM A.m (listPv PZX a' a v) =
        rightMulM A.m v * rowBlock (W.cons B i j) a) := by
  refine ⟨fun ⟨z, x⟩ w => ?_, fun ⟨z, x⟩ v hv => ?_⟩
  · rw [rowBlock_cons, Matrix.mul_assoc, left, ← Matrix.mul_assoc, A.rmul_lmul_comm,
      Matrix.mul_assoc]
  · rw [Fintype.sum_prod_type]
    simp only [rowBlock_cons, comp _ _ _ _ _ hv]
    rw [Finset.sum_comm]
    calc ∑ x', ∑ z', W.rimg i j x' * rowBlock B z' * rightMulM A.m (listPv PZ z' z (listPv SP x' x v))
        = ∑ x', W.rimg i j x' * (rightMulM A.m (listPv SP x' x v) * rowBlock B z) := by
          refine Finset.sum_congr rfl fun x' _ => ?_
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_sum, slideB z _ (pvIn x' x v)]
      _ = _ := by
          simp only [← Matrix.mul_assoc]
          rw [← Matrix.sum_mul, W.rimg_rowSlide i j SP selfEq x v hv]

end Words

end NumWires

namespace NumWires

section WordBase

variable {A} {ι : Type} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (W : NumWires A ι X J)
  {Z : Type} [Fintype Z] [DecidableEq Z]

/-- The four properties of the blocks of `β^{(i)*}_j`, the word of one leg. -/
theorem betaAdj_props (i : ι) (j : J i) (SP : Matrix (X i × K) (K × X i) ℂ)
    (selfEq : ∀ j, A.m * (W.Gam i j ⊗ₖ A.O) = A.m * ((1 : Matrix K K ℂ) ⊗ₖ W.Gam i j) * SPᴴ) :
    (∀ a, A.O * colBlock (W.beta i j)ᴴ a = colBlock (W.beta i j)ᴴ a) ∧
      (∀ a, colBlock (W.beta i j)ᴴ a * A.O = colBlock (W.beta i j)ᴴ a) ∧
      (∀ a w, colBlock (W.beta i j)ᴴ a * leftMulM A.m w = leftMulM A.m w * colBlock (W.beta i j)ᴴ a) ∧
      (∀ a v, A.InNum v → ∑ a', rightMulM A.m (listPv SP a a' v) * colBlock (W.beta i j)ᴴ a' =
        colBlock (W.beta i j)ᴴ a * rightMulM A.m v) := by
  simp only [colBlock_beta_adjoint]
  exact ⟨fun a => A.O_rightMulM _, fun a => A.rightMulM_O _, fun a w => A.rmul_lmul_comm w _,
    fun a v hv => W.rimg_colSlide i j SP selfEq a v hv⟩

/-- The two properties of the blocks of `β^{(i)}_j`, the word of one leg. -/
theorem beta_props (i : ι) (j : J i) (SP : Matrix (X i × K) (K × X i) ℂ)
    (selfEq : A.m * (W.Gam i j ⊗ₖ A.O) = A.m * ((1 : Matrix K K ℂ) ⊗ₖ W.Gam i j) * SPᴴ) :
    (∀ a w, rowBlock (W.beta i j) a * leftMulM A.m w = leftMulM A.m w * rowBlock (W.beta i j) a) ∧
      (∀ a v, A.InNum v → ∑ a', rowBlock (W.beta i j) a' * rightMulM A.m (listPv SP a' a v) =
        rightMulM A.m v * rowBlock (W.beta i j) a) := by
  have rb : ∀ x', rowBlock (W.beta i j) x' = W.rimg i j x' := fun x' => by
    ext k η; exact W.beta_apply i j k η x'
  simp only [rb]
  exact ⟨fun a w => A.rmul_lmul_comm w _, fun a v hv => W.rimg_rowSlide i j SP selfEq a v hv⟩

end WordBase

end NumWires

section Blocks

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- **A map `N ⊗ Z → N` whose blocks slide commutes with the actions.** -/
theorem rowBlocks_commute (B : Matrix K (K × Z) ℂ) (PZ : Matrix (Z × K) (K × Z) ℂ)
    (left : ∀ a w, rowBlock B a * leftMulM A.m w = leftMulM A.m w * rowBlock B a)
    (slide : ∀ a v, A.InNum v → ∑ a', rowBlock B a' * rightMulM A.m (listPv PZ a' a v) =
      rightMulM A.m v * rowBlock B a) (w : K → ℂ) (hw : A.InNum w) :
    B * A.lact w = leftMulM A.m w * B ∧ B * A.ract PZ w = rightMulM A.m w * B := by
  refine ⟨rowBlock_ext fun a => ?_, rowBlock_ext fun a => ?_⟩
  · refine (rowBlock_mul_kron _ _ a).trans (Eq.trans (left a w) (rowBlock_mul_left _ _ a).symm)
  · refine (rowBlock_mul _ _ a).trans (Eq.trans ?_ (rowBlock_mul_left _ _ a).symm)
    simp only [blk_ract]
    exact slide a w hw

/-- **A map `N → N ⊗ Z` whose blocks slide commutes with the actions.** -/
theorem colBlocks_commute (Bt : Matrix (K × Z) K ℂ) (PZ : Matrix (Z × K) (K × Z) ℂ)
    (left : ∀ a w, colBlock Bt a * leftMulM A.m w = leftMulM A.m w * colBlock Bt a)
    (slide : ∀ a v, A.InNum v → ∑ a', rightMulM A.m (listPv PZ a a' v) * colBlock Bt a' =
      colBlock Bt a * rightMulM A.m v) (w : K → ℂ) (hw : A.InNum w) :
    A.lact w * Bt = Bt * leftMulM A.m w ∧ A.ract PZ w * Bt = Bt * rightMulM A.m w := by
  refine ⟨colBlock_ext fun a => ?_, colBlock_ext fun a => ?_⟩
  · exact (colBlock_kron_mul _ _ a).trans (Eq.trans (left a w).symm (colBlock_mul_right _ _ a).symm)
  · refine (colBlock_mul _ _ a).trans (Eq.trans ?_ (colBlock_mul_right _ _ a).symm)
    simp only [blk_ract]
    exact slide a w hw

end Blocks

/-! ### The step "Numbered parts" -/

namespace NumWires

variable {A} {ι : Type} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (W : NumWires A ι X J)
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The projections `Q_a = θ(e_a ⊗ ·)` of a map `θ : L_i ⊗ Y → Y`. -/
def decQ {i : ι} (θ : Matrix Y (X i × Y) ℂ) (a : X i) : Matrix Y Y ℂ := Matrix.of fun y y' => θ y (a, y')

/-- **The decomposition at the wire numbered `j`**: `Θ_j(η ⊗ y) = ∑_a η γ^{(i)}_j(e_a) ⊗ Q_a y`. -/
def Theta {i : ι} (θ : Matrix Y (X i × Y) ℂ) (j : J i) : Matrix (K × Y) (K × Y) ℂ :=
  ∑ a, W.rimg i j a ⊗ₖ decQ θ a

/-- `Θ_j` is the map `θ` with the wire numbered `j` at its label leg. -/
theorem Theta_eq_numMap {i : ι} (θ : Matrix Y (X i × Y) ℂ) (j : J i) :
    W.Theta θ j = numMap (W.beta i j)ᴴ θ := by
  ext ⟨k', y'⟩ ⟨k, y⟩
  simp only [Theta, numMap, decQ, Matrix.sum_apply, kroneckerMap_apply, Matrix.of_apply,
    W.beta_adjoint_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **Numbered parts** (the step of Section 13.7): for a decomposition, the `Θ_j` are projections,
pairwise orthogonal, with sum `O ⊗ 1`, supported on `N`. -/
theorem Theta_parts {i : ι} (θ : Matrix Y (X i × Y) ℂ) (herm : ∀ a, (decQ θ a).IsHermitian)
    (idem : ∀ a, decQ θ a * decQ θ a = decQ θ a) (sum : ∑ a, decQ θ a = 1) :
    (∀ j, A.IsMap (W.Theta θ j)) ∧ (∀ j, (W.Theta θ j)ᴴ = W.Theta θ j) ∧
      (∀ j j', W.Theta θ j * W.Theta θ j' = if j = j' then W.Theta θ j else 0) ∧
      ∑ j, W.Theta θ j = A.O ⊗ₖ (1 : Matrix Y Y ℂ) := by
  have qprod := product_eq_of_projection_sum (decQ θ) herm (fun a => (idem a : _)) sum
  refine ⟨fun j => ⟨?_, ?_⟩, fun j => ?_, fun j j' => ?_, ?_⟩
  · rw [Theta, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, A.O_rightMulM]
  · rw [Theta, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, A.rightMulM_O]
  · rw [Theta, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_kronecker, W.herm, (herm a).eq]
  · have e : ∀ a, (∑ b, (W.rimg i j a * W.rimg i j' b) ⊗ₖ (decQ θ a * decQ θ b)) =
        (if j = j' then W.rimg i j a else 0) ⊗ₖ decQ θ a := by
      intro a
      simp only [qprod]
      rw [Finset.sum_eq_single a]
      · simp [W.rimg_mul_point]
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    rw [Theta, Theta, Matrix.sum_mul]
    simp only [Matrix.mul_sum, ← Matrix.mul_kronecker_mul, e]
    by_cases h : j = j'
    · simp [h]
    · simp [h]
  · simp only [Theta]
    rw [Finset.sum_comm]
    simp only [← numSum_kron, W.sum_rimg_j, ← numKron_sum, sum]

/-- **The `Θ_j` commute with both actions**: `Θ_j = θ_j`, the map `θ` with the wire numbered `j` at
its label leg (Lemma 13.20(b)). -/
theorem Theta_commutes {i : ι} (θ : Matrix Y (X i × Y) ℂ) (j : J i) (SP : Matrix (X i × K) (K × X i) ℂ)
    (PY : Matrix (Y × K) (K × Y) ℂ) (PLY : Matrix ((X i × Y) × K) (K × (X i × Y)) ℂ)
    (selfEq : ∀ j, A.m * (W.Gam i j ⊗ₖ A.O) = A.m * ((1 : Matrix K K ℂ) ⊗ₖ W.Gam i j) * SPᴴ)
    (pvIn : ∀ y' y w, A.InNum (listPv PY y' y w))
    (comp : ∀ a a' y' y w, A.InNum w → listPv PLY (a, y') (a', y) w = listPv SP a a' (listPv PY y' y w))
    (nat : ((1 : Matrix K K ℂ) ⊗ₖ θ) * PLYᴴ = PYᴴ * (θ ⊗ₖ (1 : Matrix K K ℂ))) :
    A.Commutes PY PY (W.Theta θ j) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := W.betaAdj_props i j SP selfEq
  rw [Theta_eq_numMap]
  exact numMap_commutes A _ θ SP PY PY PLY h₁ h₂ h₃ h₄ pvIn comp nat

end NumWires

/-! ### Lemma 13.21: a criterion for a carried decomposition -/

namespace NumAlg

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The left and the right action commute. -/
theorem lact_ract (Pn : Matrix (Y × K) (K × Y) ℂ) (x w : K → ℂ) :
    A.lact x * A.ract Pn w = A.ract Pn w * A.lact x := by
  have hc : ∀ k' k s', ∑ j, leftMulM A.m x k' j * A.m j (k, s') =
      ∑ j, A.m k' (j, s') * leftMulM A.m x j k := by
    intro k' k s'
    have e := congrFun (congrFun (A.rmul_lmul_comm x (fun t => if t = s' then 1 else 0)) k') k
    simp only [Matrix.mul_apply, rightMulM, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    exact e.symm
  ext ⟨k', y'⟩ ⟨k, y⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have l : ∀ j, ∑ y'', A.lact x (k', y') (j, y'') * A.ract Pn w (j, y'') (k, y) =
      leftMulM A.m x k' j * A.ract Pn w (j, y') (k, y) := by
    intro j
    rw [Finset.sum_eq_single y']
    · simp [lact]
    · intro b _ hb; simp [lact, Ne.symm hb]
    · simp
  have r : ∀ j, ∑ y'', A.ract Pn w (k', y') (j, y'') * A.lact x (j, y'') (k, y) =
      A.ract Pn w (k', y') (j, y) * leftMulM A.m x j k := by
    intro j
    rw [Finset.sum_eq_single y]
    · simp [lact]
    · intro b _ hb; simp [lact, hb]
    · simp
  rw [Finset.sum_congr rfl fun j _ => l j, Finset.sum_congr rfl fun j _ => r j]
  have key : ∀ B : K → ℂ, ∑ j, leftMulM A.m x k' j * ∑ s', A.m j (k, s') * B s' =
      ∑ j, (∑ s', A.m k' (j, s') * B s') * leftMulM A.m x j k := by
    intro B
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ => ?_
    have h := hc k' k s'
    calc ∑ j, leftMulM A.m x k' j * (A.m j (k, s') * B s') =
          (∑ j, leftMulM A.m x k' j * A.m j (k, s')) * B s' := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (∑ j, A.m k' (j, s') * leftMulM A.m x j k) * B s' := by rw [h]
      _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [ract, rightActM, Matrix.of_apply]
  exact key (fun s' => ∑ b, Pnᴴ (s', y') (y, b) * w b)

/-- The vector `x ⊗ z` of `N ⊗ Y`. -/
def vecNY' (x : K → ℂ) (z : Y → ℂ) : K × Y → ℂ := fun p => x p.1 * z p.2

/-- The vector `z ⊗ w` of `Y ⊗ N`. -/
def vecYN' (z : Y → ℂ) (w : K → ℂ) : Y × K → ℂ := fun q => z q.1 * w q.2

theorem inN_col (b : K) : A.InNum (fun j => A.O j b) := by
  funext k
  have h := congrFun (congrFun A.O_idem k) b
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h

/-- **The inverse passage at the unit**: `P⁻¹(z ⊗ w) = (1 ⊗ z) · w`, when the inverse passage takes
values in `N`. -/
theorem adjoint_vec (Pn : Matrix (Y × K) (K × Y) ℂ)
    (reg : Pn * (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) = Pn) (z : Y → ℂ) (w : K → ℂ) :
    Pnᴴ *ᵥ vecYN' z w = A.ract Pn w *ᵥ vecNY' A.u z := by
  have regH : (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * Pnᴴ = Pnᴴ := by
    have h := congrArg Matrix.conjTranspose reg
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, A.O_adj,
      Matrix.conjTranspose_one] at h
  have pvIn : ∀ a y, A.InNum (listPv Pn a y w) := by
    intro a y
    funext t
    simp only [Matrix.mulVec, dotProduct, listPv, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    have e := congrFun (congrFun regH (t, a)) (y, h)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
    rw [← e, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single a]
    · simp only [kroneckerMap_apply, Matrix.one_apply, ite_true, mul_one]; ring
    · intro c _ hc; simp [Ne.symm hc]
    · simp
  funext ⟨t, a⟩
  have hpv := fun y => congrFun (pvIn a y) t
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, vecYN', vecNY'] at hpv ⊢
  simp only [ract, rightActM, Matrix.of_apply]
  have step : ∀ y, ∑ k, (∑ x₂, A.m t (k, x₂) * listPv Pn a y w x₂) * (A.u k * z y) =
      z y * listPv Pn a y w t := by
    intro y
    rw [← hpv y]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← A.unit_left t j, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_comm (f := fun x y => _ * (A.u x * z y))]
  simp only [listPv] at step
  rw [Finset.sum_congr rfl fun y _ => step y]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem lact_vec {x : K → ℂ} (hx : A.InNum x) (z : Y → ℂ) :
    A.lact x *ᵥ vecNY' A.u z = vecNY' x z := by
  funext ⟨k, y⟩
  have e := congrFun (A.leftMulM_unit_vec hx) k
  simp only [Matrix.mulVec, dotProduct] at e
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, lact, vecNY', kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [← e, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single y]
  · simp; ring
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem kron_one_vecYN' (Q : Matrix Y Y ℂ) (z : Y → ℂ) (w : K → ℂ) :
    (Q ⊗ₖ (1 : Matrix K K ℂ)) *ᵥ vecYN' z w = vecYN' (Q *ᵥ z) w := by
  funext ⟨y, h⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, vecYN', kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_eq_single h]
  · simp; ring
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- Two maps of `Y ⊗ N` supported on `N` agree if they agree on the vectors `z ⊗ w`, `w ∈ N`. -/
theorem eq_of_vecYN' {Z : Type} {M M' : Matrix Z (Y × K) ℂ}
    (hM : M * ((1 : Matrix Y Y ℂ) ⊗ₖ A.O) = M) (hM' : M' * ((1 : Matrix Y Y ℂ) ⊗ₖ A.O) = M')
    (h : ∀ (z : Y → ℂ) (w : K → ℂ), A.InNum w → M *ᵥ vecYN' z w = M' *ᵥ vecYN' z w) :
    M = M' := by
  rw [← hM, ← hM']
  ext p ⟨y, k⟩
  have e := congrFun (h (fun y' => if y' = y then 1 else 0) (fun j => A.O j k) (A.inN_col k)) p
  simp only [Matrix.mulVec, dotProduct, vecYN', Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  convert e using 2 <;> simp [mul_comm]

end NumAlg

namespace NumWires

section Criterion

variable {A} {ι : Type} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (W : NumWires A ι X J)
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- `Θ_j (1 ⊗ z) = ∑_a γ^{(i)}_j(e_a) ⊗ Q_a z`. -/
theorem Theta_vec {iw : ι} (θ : Matrix Y (X iw × Y) ℂ) (i : J iw) (z : Y → ℂ) :
    W.Theta θ i *ᵥ NumAlg.vecNY' A.u z = ∑ a, NumAlg.vecNY' (W.γ iw i a) (decQ θ a *ᵥ z) := by
  rw [Theta, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e := A.rightMulM_unit_vec (W.inN iw i a)
  funext ⟨k, y⟩
  have ek := congrFun e k
  simp only [Matrix.mulVec, dotProduct] at ek
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, NumAlg.vecNY', kroneckerMap_apply]
  rw [← ek]
  simp only [rimg, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The first step of Lemma 13.21**: `Θ_j P_{NY}⁻¹ = ∑_a (lm_{γ^{(i)}_j(e_a)} ⊗ 1) P_{NY}⁻¹ (Q_a ⊗ 1)`, on
the vectors `z ⊗ w`. -/
theorem Theta_pn_vec {iw : ι} (θ : Matrix Y (X iw × Y) ℂ) (i : J iw) (Pn : Matrix (Y × K) (K × Y) ℂ)
    (reg : Pn * (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) = Pn) (hΘ : A.Commutes Pn Pn (W.Theta θ i))
    (z : Y → ℂ) {w : K → ℂ} (hw : A.InNum w) :
    (W.Theta θ i * Pnᴴ) *ᵥ NumAlg.vecYN' z w =
      (∑ a, ((A.lact (W.γ iw i a) * Pnᴴ : Matrix (K × Y) (Y × K) ℂ) *
        (decQ θ a ⊗ₖ (1 : Matrix K K ℂ)) : Matrix (K × Y) (Y × K) ℂ)) *ᵥ NumAlg.vecYN' z w := by
  have comm := (hΘ.2 w hw).2
  rw [← Matrix.mulVec_mulVec, A.adjoint_vec Pn reg, Matrix.mulVec_mulVec, comm,
    ← Matrix.mulVec_mulVec, Theta_vec, Matrix.sum_mulVec, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc A.ract Pn w *ᵥ NumAlg.vecNY' (W.γ iw i a) (decQ θ a *ᵥ z)
      = A.lact (W.γ iw i a) *ᵥ (A.ract Pn w *ᵥ NumAlg.vecNY' A.u (decQ θ a *ᵥ z)) := by
        rw [Matrix.mulVec_mulVec, A.lact_ract, ← Matrix.mulVec_mulVec, A.lact_vec (W.inN iw i a)]
    _ = A.lact (W.γ iw i a) *ᵥ (Pnᴴ *ᵥ ((decQ θ a ⊗ₖ (1 : Matrix K K ℂ)) *ᵥ NumAlg.vecYN' z w)) := by
        rw [NumAlg.kron_one_vecYN', A.adjoint_vec Pn reg]
    _ = _ := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- **Lemma 13.19(a,b) together**: the passage of `N` through `Y` carries the left multiplication by
`γ^{(i)}_j(e_a)` to `∑_b P_{ba} ⊗ lm_{γ^{(i)}_j(e_b)}`, since `γ^{(i)}_j(e_a)` passes `Y` as `e_a`
does and the passage respects the product. -/
theorem pn_lact_slot (L : ListPass A W id (fun _ => Equiv.refl _) (fun _ j => j) Y) (iw : ι)
    (i : J iw) (a : X iw) :
    L.Pn * A.lact (W.γ iw i a) =
      ∑ b, (passageBlock (L.listWirePass iw) b a ⊗ₖ leftMulM A.m (W.γ iw i b)) * L.Pn := by
  have slot := (matrixPassNatural_iff_block _ _ _).1 (L.slide_mat iw i)
  set Pn := L.Pn with hPn
  have prodE : ∀ (v u₁ u₂ : K) (y' y : Y), ∑ w, A.m w (u₁, u₂) * Pn (y', v) (w, y) =
      ∑ w₁, ∑ w₂, A.m v (w₁, w₂) * ∑ y'', Pn (y', w₁) (u₁, y'') * Pn (y'', w₂) (u₂, y) := by
    intro v u₁ u₂ y' y
    have e := L.mul y' v u₁ u₂ y
    rw [show (∑ w, A.m w (u₁, u₂) * Pn (y', v) (w, y)) = ∑ t, Pn (y', v) (t, y) * A.m t (u₁, u₂) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, e]
    rw [Finset.sum_comm, NumberedWires.sum3_swap13']
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have slotE : ∀ (v : K) (x : X iw) (y' y : Y), ∑ w, W.Gam iw i w x * Pn (y', v) (w, y) =
      ∑ x', W.Gam iw i v x' * L.listWirePass iw (y', x') (x, y) := by
    intro v x y' y
    have e := congrFun (congrFun (slot v x) y') y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, passageBlock] at e
    exact e
  ext ⟨y', v⟩ ⟨u, y⟩
  erw [Matrix.mul_apply]
  rw [Fintype.sum_prod_type, Matrix.sum_apply]
  have l : ∀ w, ∑ y'', Pn (y', v) (w, y'') * A.lact (W.γ iw i a) (w, y'') (u, y) =
      Pn (y', v) (w, y) * ∑ j, A.m w (j, u) * W.Gam iw i j a := by
    intro w
    rw [Finset.sum_eq_single y]
    · simp [NumAlg.lact, leftMulM, Gam]
    · intro b _ hb; simp [NumAlg.lact, hb]
    · simp
  rw [Finset.sum_congr rfl fun w _ => l w]
  have r : ∀ b, ((passageBlock (L.listWirePass iw) b a ⊗ₖ leftMulM A.m (W.γ iw i b)) * Pn)
      (y', v) (u, y) = ∑ y'', ∑ w, L.listWirePass iw (y', b) (a, y'') *
        (∑ w₁, A.m v (w₁, w) * W.Gam iw i w₁ b) * Pn (y'', w) (u, y) := by
    intro b
    erw [Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    simp [passageBlock, leftMulM, Gam, kroneckerMap_apply]
  rw [Finset.sum_congr rfl fun b _ => r b]
  calc ∑ w, Pn (y', v) (w, y) * ∑ j, A.m w (j, u) * W.Gam iw i j a
      = ∑ j, W.Gam iw i j a * ∑ w, A.m w (j, u) * Pn (y', v) (w, y) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ j, W.Gam iw i j a * ∑ w₁, ∑ w₂, A.m v (w₁, w₂) *
          ∑ y'', Pn (y', w₁) (j, y'') * Pn (y'', w₂) (u, y) := by simp only [prodE]
    _ = ∑ j, ∑ w₁, ∑ w₂, ∑ y'', W.Gam iw i j a * Pn (y', w₁) (j, y'') *
          (A.m v (w₁, w₂) * Pn (y'', w₂) (u, y)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ w₁, ∑ w₂, ∑ y'', (∑ j, W.Gam iw i j a * Pn (y', w₁) (j, y'')) *
          (A.m v (w₁, w₂) * Pn (y'', w₂) (u, y)) := by
        rw [sum4_cycle]
        simp only [Finset.sum_mul]
    _ = ∑ w₁, ∑ w₂, ∑ y'', (∑ x', W.Gam iw i w₁ x' * L.listWirePass iw (y', x') (a, y'')) *
          (A.m v (w₁, w₂) * Pn (y'', w₂) (u, y)) := by simp only [slotE]
    _ = ∑ w₁, ∑ w₂, ∑ y'', ∑ x', L.listWirePass iw (y', x') (a, y'') *
          (A.m v (w₁, w₂) * W.Gam iw i w₁ x') * Pn (y'', w₂) (u, y) := by
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [numSum4_rev]
        simp only [Finset.sum_mul, Finset.mul_sum]

end Criterion

end NumWires

namespace NumWires

section CriterionMain

variable {A} {ι : Type} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (W : NumWires A ι X J)
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A carried decomposition**: the decomposition `θ` by the wire `L_i` is carried by projections
`Q'_a` on `Y` with sum `1` if for each number `j` there are elements `h_a` of `N`, equal to their
squares and with sum `1_N`, such that `P_{NY} Θ_j P_{NY}^{-1} = ∑_a Q'_a ⊗ lm_{h_a}` on `Y ⊗ N`. -/
def IsCarried {iw : ι} (Pn : Matrix (Y × K) (K × Y) ℂ) (θ : Matrix Y (X iw × Y) ℂ)
    (Q' : X iw → Matrix Y Y ℂ) : Prop :=
  (∀ a, (Q' a)ᴴ = Q' a ∧ Q' a * Q' a = Q' a) ∧ ∑ a, Q' a = 1 ∧
    ∀ j, ∃ h : X iw → K → ℂ, (∀ a, A.InNum (h a) ∧ A.mul (h a) (h a) = h a) ∧ ∑ a, h a = A.u ∧
      Pn * W.Theta θ j * Pnᴴ = ∑ a, Q' a ⊗ₖ (leftMulM A.m (h a) * A.O)

/-- **A criterion for a carried decomposition (Lemma 13.22)**, over the five properties of the
passage: let `θ` decompose `Y` by the wire `L_i` with `Θ_j` commuting with both actions, and let
`θ' : Y ⊗ L_i → Y` commute with the passages of `L_i` (through `Y` and through itself, the self-passage
fixing the copying tensor), with `Q'_a = θ'(· ⊗ e_a)` projections of sum `1` and `θ = θ' P_{L_i Y}`.
Then the decomposition is carried by the projections `Q'_a`, with `h_a = γ^{(i)}_j(e_a)`. -/
theorem criterion (L : ListPass A W id (fun _ => Equiv.refl _) (fun _ j => j) Y) (iw : ι)
    (θ : Matrix Y (X iw × Y) ℂ) (hΘ : ∀ j, A.Commutes L.Pn L.Pn (W.Theta θ j))
    (pmagic : CheckerboardBlockProjections (L.listWirePass iw))
    (pii : Matrix (X iw × X iw) (X iw × X iw) ℂ)
    (hfix : pii * SymPlGH.Evaluation.Frames.copyMatrix (X iw) = SymPlGH.Evaluation.Frames.copyMatrix (X iw))
    (θ' : Matrix Y (Y × X iw) ℂ)
    (passes' : ∀ a b, passageBlock (L.listWirePass iw) a b * θ' =
      θ' * passageBlock (successiveCarrierPassage (L.listWirePass iw) pii) a b)
    (herm' : ∀ a, (Matrix.of fun y y' => θ' y (y', a)).IsHermitian)
    (idem' : ∀ a, (Matrix.of fun y y' => θ' y (y', a)) * (Matrix.of fun y y' => θ' y (y', a)) =
      Matrix.of fun y y' => θ' y (y', a))
    (sum' : ∑ a, (Matrix.of fun y y' => θ' y (y', a)) = 1)
    (hθ : θ = θ' * L.listWirePass iw) :
    W.IsCarried L.Pn θ (fun a => Matrix.of fun y y' => θ' y (y', a)) ∧
      ∀ j, L.Pn * W.Theta θ j * L.Pnᴴ =
        ∑ a, (Matrix.of fun y y' => θ' y (y', a)) ⊗ₖ (leftMulM A.m (W.γ iw j a) * A.O) := by
  set Q' : X iw → Matrix Y Y ℂ := fun a => Matrix.of fun y y' => θ' y (y', a) with hQ'
  set Pn := L.Pn with hPn
  have hQ : ∀ a, decQ θ a = ∑ x, Q' x * passageBlock (L.listWirePass iw) x a := by
    intro a
    ext y y'
    simp only [decQ, hθ, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.sum_apply, passageBlock, hQ']
    rw [Finset.sum_comm]
  have pQ : ∀ b a x, passageBlock (L.listWirePass iw) b a * Q' x =
      ∑ h, ∑ c, passageBlock pii b h c x • (Q' c * passageBlock (L.listWirePass iw) h a) := by
    intro b a x
    ext y' y
    have e := congrFun (congrFun (passes' b a) y') (y, x)
    rw [passageBlock_successiveCarrierPassage] at e
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, kroneckerMap_apply] at e
    simp only [hQ', Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [e]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [NumberedWires.sum3_swap13']
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have fix : ∀ b x c, passageBlock pii b x c x = if c = b ∧ b = x then 1 else 0 := by
    intro b x c
    have e := congrFun (congrFun hfix (c, b)) x
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x] at e
    · rw [Finset.sum_eq_single x] at e
      · simp only [SymPlGH.Evaluation.Frames.copyMatrix, and_self, ite_true, mul_one] at e
        show pii (c, b) (x, x) = _
        rw [e]
        by_cases h1 : c = x <;> by_cases h2 : b = x <;> simp [h1, h2]
      · intro c' _ hc'; simp [SymPlGH.Evaluation.Frames.copyMatrix, hc']
      · simp
    · intro c' _ hc'; refine Finset.sum_eq_zero fun d _ => ?_
      simp [SymPlGH.Evaluation.Frames.copyMatrix, hc']
    · simp
  have hS : ∀ b, ∑ a, passageBlock (L.listWirePass iw) b a * decQ θ a = Q' b := by
    intro b
    simp only [hQ, Matrix.mul_sum, ← Matrix.mul_assoc, pQ, Matrix.sum_mul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc, pmagic.columnProduct, mul_ite, Matrix.mul_zero, smul_ite, smul_zero]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, fix, ite_smul, one_smul, zero_smul]
    simp only [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Matrix.mul_sum, pmagic.rowSum, Matrix.mul_one]
  have hproj : Pnᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ A.O) = Pnᴴ := by
    have h := congrArg Matrix.conjTranspose L.proj
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, A.O_adj,
      Matrix.conjTranspose_one] at h
  have main : ∀ j, Pn * W.Theta θ j * Pnᴴ = ∑ a, Q' a ⊗ₖ (leftMulM A.m (W.γ iw j a) * A.O) := by
    intro j
    have c1 : W.Theta θ j * Pnᴴ = ∑ a, ((A.lact (W.γ iw j a) * Pnᴴ :
        Matrix (K × Y) (Y × K) ℂ) * (decQ θ a ⊗ₖ (1 : Matrix K K ℂ)) : Matrix (K × Y) (Y × K) ℂ) := by
      refine A.eq_of_vecYN' ?_ ?_ fun z w hw => W.Theta_pn_vec θ j Pn L.reg (hΘ j) z hw
      · rw [Matrix.mul_assoc, hproj]
      · rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        have kc : (decQ θ a ⊗ₖ (1 : Matrix K K ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ A.O) =
            ((1 : Matrix Y Y ℂ) ⊗ₖ A.O) * (decQ θ a ⊗ₖ (1 : Matrix K K ℂ)) := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; simp
        simp only [Matrix.mul_assoc, kc]
        simp only [← Matrix.mul_assoc Pnᴴ, hproj]
    have hpp : Pn * Pnᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ A.O := L.coiso
    rw [Matrix.mul_assoc, c1, Matrix.mul_sum]
    calc ∑ a, Pn * (A.lact (Y := Y) (W.γ iw j a) * Pnᴴ * (decQ θ a ⊗ₖ (1 : Matrix K K ℂ)))
        = ∑ a, ∑ b, (passageBlock (L.listWirePass iw) b a * decQ θ a) ⊗ₖ
            (leftMulM A.m (W.γ iw j b) * A.O) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, W.pn_lact_slot L iw j a,
            Matrix.sum_mul, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Matrix.mul_assoc _ Pn, hpp, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          simp only [Matrix.mul_one, Matrix.one_mul]
      _ = ∑ b, (∑ a, passageBlock (L.listWirePass iw) b a * decQ θ a) ⊗ₖ
            (leftMulM A.m (W.γ iw j b) * A.O) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => (numSum_kron _ _).symm
      _ = _ := by simp only [hS]
  refine ⟨⟨fun a => ⟨(herm' a).eq, idem' a⟩, sum', fun j => ⟨W.γ iw j,
    fun a => ⟨W.inN iw j a, ?_⟩, W.sum_x iw j, main j⟩⟩, main⟩
  rw [W.mul_same iw j a a]
  simp

end CriterionMain

end NumWires

end SymPlGH.Paper.StepsNumberedAlgebra
