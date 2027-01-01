module

public import SymPlGH.Evaluation.Odd.Chains.BimTwist
public import SymPlGH.Evaluation.Odd.Chains.BalancedIso
public import SymPlGH.Evaluation.Odd.Structure.Opened

@[expose] public section

attribute [local simp] Function.swap

/-!
# The lines of a star automorphism of the reference and the maps from them (Section 44)

See Section 44.

* `BimCat.lineObj F a`: **the line of a star automorphism `a`** of the reference, the reference over itself with the
  right action twisted by `a`;
* `BimCat.TwistVec M a v`: the vectors `v` of a bimodule with `v·b = a(b)·v`;
* `BimCat.lineMap`: **the map from the line with a given value at the unit**, `k ↦ k·v`, for such a vector, and
  `BimCat.eq_lineMap`: every map from the line is of this form, at its value at the unit (`lineMap_unit`,
  `twistVec_unit`);
* `BimCat.balancedVec`, `BimCat.twistVec_balanced`, `BimCat.lineJoin`: **the join** (Theorem 43.9):
  the balanced product of
  vectors of the lines of `a` and `a'` is a vector of the line of `a ∘ a'`;
* `BimCat.slotPart`, `BimCat.twistVec_slotPart`, `BimCat.sum_slotPart`: **the slot parts** (Lemma 13.27): `K ⊗ K` acts
  on a bimodule by its two actions; an element twisted by `a` in the outer actions (as `π_g^* η`) takes every vector
  to a vector of the line of `a`, and elements summing to `1 ⊗ 1` resolve every vector;
* `BimCat.lineCross`, `BimCat.linePass`: **the crossing of a line with a bimodule along a unitary `U` twisted by `a`**
  (Lemma 13.27, rule 2, the unitary `W_g`): `η ⊗ x ↦ U(x) ⊗ η` (`lineCross_unit`), well defined since
  `U(k x) = a(k) U(x)`, unitary (`lineCross_adj_mul`, `lineCross_mul_adj`), a passage of the line when `U` is a twisted
  automorphism of the bimodule;
* `BimCat.lineBend`: **the bend** (Theorem 43.9): the cup of a carrier inserted right of the line,
  the line passed through
  the carrier, the map on the middle leg.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory Matrix MulOpposite

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] (F : RefFrobenius K)

/-- **The line of a star automorphism of the reference** (Lemma 13.27 and Theorem 43.9): the reference over
itself, with the right action twisted by `a` (the bimodule `L_g` of the twisted unitaries `TwistIso`). -/
abbrev lineObj (a : K ≃⋆ₐ[ℂ] K) : BimCat F :=
  ⟨{ ι := Fin F.k
     left := F.leftMat
     right := F.rightMat.comp (AlgHom.op a.toAlgEquiv.toAlgHom)
     left_star := F.regular.left_star
     right_star := fun c => by
       change F.rightMat (op (a (star c))) = (F.rightMat (op (a c)))ᴴ
       rw [map_star]
       exact F.regular.right_star (a c)
     commute := fun x c => F.regular.commute x (a c) }⟩

/-- The coordinates of the unit of the reference in its orthonormal basis. -/
def unitVec : Fin F.k → ℂ := fun j => F.τ (F.b j)

variable {F}

/-- **The vectors of a line in a bimodule** (Theorem 43.9): `v·b = a(b)·v` for every `b`. -/
def TwistVec (M : BimCat F) (a : K ≃⋆ₐ[ℂ] K) (v : M.bim.ι → ℂ) : Prop :=
  ∀ b : K, M.bim.right (op b) *ᵥ v = M.bim.left (a b) *ᵥ v

/-- The action of an element of the reference on a vector, in the expansion of the element in the basis. -/
theorem left_mulVec_expand (M : BimCat F) (x : K) (v : M.bim.ι → ℂ) :
    ∑ l, F.τ (F.b l * x) • (M.bim.left (F.b l) *ᵥ v) = M.bim.left x *ᵥ v := by
  conv_rhs => rw [← F.expand x]
  rw [map_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, Matrix.smul_mulVec]

/-- **The map from a line with a given value at the unit** (Theorem 43.9). -/
def lineMap (M : BimCat F) (a : K ≃⋆ₐ[ℂ] K) (v : M.bim.ι → ℂ) (hv : TwistVec M a v) : lineObj F a ⟶ M :=
  ofMat (Matrix.of fun i j => (M.bim.left (F.b j) *ᵥ v) i)
    (fun x => by
      ext i j
      have e := congrFun (left_mulVec_expand M (x * F.b j) v) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
      change ∑ l, (M.bim.left (F.b l) *ᵥ v) i * F.τ (F.b l * (x * F.b j)) =
        ∑ l, M.bim.left x i l * (M.bim.left (F.b j) *ᵥ v) l
      rw [show ∑ l, (M.bim.left (F.b l) *ᵥ v) i * F.τ (F.b l * (x * F.b j)) =
          ∑ l, F.τ (F.b l * (x * F.b j)) * (M.bim.left (F.b l) *ᵥ v) i from
        Finset.sum_congr rfl fun l _ => mul_comm _ _, e, map_mul, ← Matrix.mulVec_mulVec]
      rfl)
    (fun c => by
      ext i j
      obtain ⟨y, rfl⟩ : ∃ y, op y = c := ⟨unop c, op_unop c⟩
      have e := congrFun (left_mulVec_expand M (F.b j * a y) v) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
      change ∑ l, (M.bim.left (F.b l) *ᵥ v) i * F.τ (F.b l * (F.b j * a y)) =
        ∑ l, M.bim.right (op y) i l * (M.bim.left (F.b j) *ᵥ v) l
      rw [show ∑ l, (M.bim.left (F.b l) *ᵥ v) i * F.τ (F.b l * (F.b j * a y)) =
          ∑ l, F.τ (F.b l * (F.b j * a y)) * (M.bim.left (F.b l) *ᵥ v) i from
        Finset.sum_congr rfl fun l _ => mul_comm _ _, e, map_mul, ← Matrix.mulVec_mulVec, ← hv y,
        Matrix.mulVec_mulVec, M.bim.commute, ← Matrix.mulVec_mulVec]
      rfl)

/-- The matrix of the map from the line of a twisted vector `v` has column `j` equal to the left
    action of the basis element `b j` applied to `v`. -/
@[simp] theorem mat_lineMap (M : BimCat F) (a : K ≃⋆ₐ[ℂ] K) (v : M.bim.ι → ℂ) (hv : TwistVec M a v) :
    mat (lineMap M a v hv) = Matrix.of fun i j => (M.bim.left (F.b j) *ᵥ v) i := rfl

/-- The unit of the reference in the left regular action: `L(x) η` has the coordinates of `x`. -/
theorem leftMat_unitVec (x : K) : F.leftMat x *ᵥ unitVec F = fun i => F.τ (F.b i * x) := by
  ext i
  change ∑ j, F.τ (F.b i * (x * F.b j)) * F.τ (F.b j) = F.τ (F.b i * x)
  have h := F.sum_coord 1 (F.sandwich (F.b i * x) 1)
  simp only [RefFrobenius.sandwich_apply, mul_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, mul_assoc]

/-- The unit of the reference in the right regular action: `η R(x)` has the coordinates of `x`. -/
theorem rightMat_unitVec (x : K) : F.rightMat (op x) *ᵥ unitVec F = fun i => F.τ (F.b i * x) := by
  ext i
  change ∑ j, F.τ (F.b i * (F.b j * x)) * F.τ (F.b j) = F.τ (F.b i * x)
  have h := F.sum_coord 1 (F.sandwich (F.b i) x)
  simp only [RefFrobenius.sandwich_apply, one_mul, mul_one] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The basis vectors in the left regular action at the unit: `L(b_j) η` is the `j`-th coordinate vector. -/
theorem leftMat_b_unitVec (j : Fin F.k) : F.leftMat (F.b j) *ᵥ unitVec F = Pi.single j 1 := by
  rw [leftMat_unitVec]
  ext i
  rw [F.orthonormal, Pi.single_apply]

/-- **The value at the unit of a map from a line** (Theorem 43.9): `lineMap v` takes the unit to `v`. -/
theorem lineMap_unit (M : BimCat F) (a : K ≃⋆ₐ[ℂ] K) (v : M.bim.ι → ℂ) (hv : TwistVec M a v) :
    mat (lineMap M a v hv) *ᵥ unitVec F = v := by
  ext i
  have e := congrFun (left_mulVec_expand M 1 v) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one, map_one, Matrix.one_mulVec] at e
  rw [← e]
  change ∑ j, (M.bim.left (F.b j) *ᵥ v) i * F.τ (F.b j) = _
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **The value at the unit of a map from a line is a vector of the line** (Theorem 43.9). -/
theorem twistVec_unit {M : BimCat F} {a : K ≃⋆ₐ[ℂ] K} (u : lineObj F a ⟶ M) :
    TwistVec M a (mat u *ᵥ unitVec F) := by
  intro b
  have hr := u.right_comm (op b)
  have hl := u.left_comm (a b)
  have e : (lineObj F a).bim.right (op b) *ᵥ unitVec F = (lineObj F a).bim.left (a b) *ᵥ unitVec F := by
    change F.rightMat (op (a b)) *ᵥ unitVec F = F.leftMat (a b) *ᵥ unitVec F
    rw [rightMat_unitVec, leftMat_unitVec]
  calc M.bim.right (op b) *ᵥ (mat u *ᵥ unitVec F)
      = (M.bim.right (op b) * mat u) *ᵥ unitVec F := Matrix.mulVec_mulVec _ _ _
    _ = (mat u * (lineObj F a).bim.right (op b)) *ᵥ unitVec F := by rw [← hr]
    _ = mat u *ᵥ ((lineObj F a).bim.right (op b) *ᵥ unitVec F) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = mat u *ᵥ ((lineObj F a).bim.left (a b) *ᵥ unitVec F) := by rw [e]
    _ = (mat u * (lineObj F a).bim.left (a b)) *ᵥ unitVec F := Matrix.mulVec_mulVec _ _ _
    _ = (M.bim.left (a b) * mat u) *ᵥ unitVec F := by rw [hl]
    _ = M.bim.left (a b) *ᵥ (mat u *ᵥ unitVec F) := (Matrix.mulVec_mulVec _ _ _).symm

/-- **A map from a line is determined by its value at the unit** (Section 43: a bimodule map `u : L_g → F(T)`
is determined by `r = u(η)`, since `u(k) = kr`). -/
theorem eq_lineMap {M : BimCat F} {a : K ≃⋆ₐ[ℂ] K} (u : lineObj F a ⟶ M) :
    u = lineMap M a (mat u *ᵥ unitVec F) (twistVec_unit u) := by
  apply mat_injective
  ext i j
  have hl := u.left_comm (F.b j)
  have e : (lineObj F a).bim.left (F.b j) *ᵥ unitVec F = Pi.single j 1 := leftMat_b_unitVec j
  show mat u i j = (M.bim.left (F.b j) *ᵥ (mat u *ᵥ unitVec F)) i
  calc mat u i j = (mat u *ᵥ Pi.single j 1) i := by rw [Matrix.mulVec_single_one]; rfl
    _ = (mat u *ᵥ ((lineObj F a).bim.left (F.b j) *ᵥ unitVec F)) i := by rw [e]
    _ = ((mat u * (lineObj F a).bim.left (F.b j)) *ᵥ unitVec F) i := congrFun (Matrix.mulVec_mulVec _ _ _) i
    _ = ((M.bim.left (F.b j) * mat u) *ᵥ unitVec F) i := by rw [hl]
    _ = (M.bim.left (F.b j) *ᵥ (mat u *ᵥ unitVec F)) i := (congrFun (Matrix.mulVec_mulVec _ _ _) i).symm

/-! ### Joins -/

section Join

open MonoidalCategory
open scoped Kronecker

/-- The Kronecker product of two matrices on the Kronecker product of two vectors. -/
theorem kronecker_mulVec_prod {m m' n n' : Type*} [Fintype m'] [Fintype n'] (A : Matrix m m' ℂ)
    (B : Matrix n n' ℂ) (v : m' → ℂ) (w : n' → ℂ) :
    (A ⊗ₖ B) *ᵥ (fun p : m' × n' => v p.1 * w p.2) = fun p : m × n => (A *ᵥ v) p.1 * (B *ᵥ w) p.2 := by
  ext p
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The balanced class of `v ⊗ w`** (Theorem 43.4: `a ⋆ b`, the image under the balanced tensorator). -/
def balancedVec {M N : BimCat F} (v : M.bim.ι → ℂ) (w : N.bim.ι → ℂ) : (M ⊗ N).bim.ι → ℂ :=
  (bc M N).Eᴴ *ᵥ (fun p : M.bim.ι × N.bim.ι => v p.1 * w p.2)

/-- **The balanced product of vectors of two lines is a vector of the composite line** (Theorem 43.9, the join,
using the inverse of `x ⋆ y ↦ x α_g(y)` to identify the input): `(v ⋆ w)·k = v ⋆ (a'(k)·w) = a(a'(k))·(v ⋆ w)`. -/
theorem twistVec_balanced {M N : BimCat F} {a a' : K ≃⋆ₐ[ℂ] K} {v : M.bim.ι → ℂ} {w : N.bim.ι → ℂ}
    (hv : TwistVec M a v) (hw : TwistVec N a' w) : TwistVec (M ⊗ N) (a'.trans a) (balancedVec v w) := by
  intro k
  set B := bc M N
  have kr : B.Eᴴ * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ N.bim.right (op k)) * B.E * B.Eᴴ =
      B.Eᴴ * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ N.bim.right (op k)) := by
    rw [Matrix.mul_assoc _ B.E, B.range, Matrix.mul_assoc, ← M.bim.balancing_right_comm N.bim _ k,
      ← Matrix.mul_assoc, B.adj_balancing]
  have kl : B.Eᴴ * (M.bim.left (a (a' k)) ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) * B.E * B.Eᴴ =
      B.Eᴴ * (M.bim.left (a (a' k)) ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) := by
    rw [Matrix.mul_assoc _ B.E, B.range, Matrix.mul_assoc, ← M.bim.balancing_left_comm N.bim _ (a (a' k)),
      ← Matrix.mul_assoc, B.adj_balancing]
  change (B.Eᴴ * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ N.bim.right (op k)) * B.E) *ᵥ
      (B.Eᴴ *ᵥ fun p => v p.1 * w p.2) =
    (B.Eᴴ * (M.bim.left (a (a' k)) ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) * B.E) *ᵥ
      (B.Eᴴ *ᵥ fun p => v p.1 * w p.2)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, kr, kl, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    kronecker_mulVec_prod, kronecker_mulVec_prod, Matrix.one_mulVec, Matrix.one_mulVec, hw k, ← hv (a' k)]
  have hb := congrArg (· *ᵥ (fun p : M.bim.ι × N.bim.ι => v p.1 * w p.2)) (B.adj_balanced (a' k))
  simp only [← Matrix.mulVec_mulVec, kronecker_mulVec_prod, Matrix.one_mulVec] at hb
  exact hb.symm

/-- **The join of two maps from lines** (Theorem 43.9). -/
def lineJoin {M N : BimCat F} {a a' : K ≃⋆ₐ[ℂ] K} (u : lineObj F a ⟶ M) (u' : lineObj F a' ⟶ N) :
    lineObj F (a'.trans a) ⟶ M ⊗ N :=
  lineMap (M ⊗ N) (a'.trans a) (balancedVec (mat u *ᵥ unitVec F) (mat u' *ᵥ unitVec F))
    (twistVec_balanced (twistVec_unit u) (twistVec_unit u'))

/-- The join takes the unit to the balanced product of the values at the unit. -/
theorem lineJoin_unit {M N : BimCat F} {a a' : K ≃⋆ₐ[ℂ] K} (u : lineObj F a ⟶ M) (u' : lineObj F a' ⟶ N) :
    mat (lineJoin u u') *ᵥ unitVec F = balancedVec (mat u *ᵥ unitVec F) (mat u' *ᵥ unitVec F) :=
  lineMap_unit _ _ _ _

end Join

/-! ### Slot parts -/

section Slot

open TensorProduct

/-- **The two-sided action of `K ⊗ K` on a bimodule** (Lemma 13.27, the outer bimodule `E = K ⊗ K` acting through
the two actions): `x ⊗ y ↦ l(x) r(y)`. At `π_g^* η` it is the projection onto the part of a bimodule twisted by
`α_g`. -/
def slotPart (M : BimCat F) : K ⊗[ℂ] K →ₗ[ℂ] Matrix M.bim.ι M.bim.ι ℂ :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun x y => M.bim.left x * M.bim.right (op y))
    (fun x x' y => by rw [map_add, Matrix.add_mul])
    (fun c x y => by rw [map_smul, Matrix.smul_mul])
    (fun x y y' => by rw [MulOpposite.op_add, map_add, Matrix.mul_add])
    (fun c x y => by rw [MulOpposite.op_smul, map_smul, Matrix.mul_smul]))

/-- The slot part of `x ⊗ y` on `M` is the left action of `x` times the right action of `y`. -/
@[simp] theorem slotPart_tmul (M : BimCat F) (x y : K) :
    slotPart M (x ⊗ₜ y) = M.bim.left x * M.bim.right (op y) := rfl

/-- The right action after the two-sided action: `r(k) Σ l(x_i) r(y_i) = Σ l(x_i) r(y_i k)`. -/
theorem right_mul_slotPart (M : BimCat F) (k : K) (e : K ⊗[ℂ] K) :
    M.bim.right (op k) * slotPart M e = slotPart M (TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ k) e) := by
  induction e using TensorProduct.inductionOn with
  | tmul x y =>
    rw [TensorProduct.map_tmul, slotPart_tmul, slotPart_tmul, LinearMap.id_apply, LinearMap.mulRight_apply,
      ← Matrix.mul_assoc, ← M.bim.commute, Matrix.mul_assoc, ← map_mul, ← MulOpposite.op_mul]
  | add e e' he he' => rw [map_add, Matrix.mul_add, he, he', map_add, map_add]

/-- The left action after the two-sided action: `l(k) Σ l(x_i) r(y_i) = Σ l(k x_i) r(y_i)`. -/
theorem left_mul_slotPart (M : BimCat F) (k : K) (e : K ⊗[ℂ] K) :
    M.bim.left k * slotPart M e = slotPart M (TensorProduct.map (LinearMap.mulLeft ℂ k) LinearMap.id e) := by
  induction e using TensorProduct.inductionOn with
  | tmul x y =>
    rw [TensorProduct.map_tmul, slotPart_tmul, slotPart_tmul, LinearMap.id_apply, LinearMap.mulLeft_apply,
      ← Matrix.mul_assoc, ← map_mul]
  | add e e' he he' => rw [map_add, Matrix.mul_add, he, he', map_add, map_add]

/-- **The slot part of a vector is a vector of the line** (Lemma 13.27 and Theorem 43.9): for an element `e` of `K ⊗ K`
with `e·k = a(k)·e` in the outer actions (as `π_g^* η`), `e` acting on any vector gives a vector twisted by `a`. -/
theorem twistVec_slotPart (M : BimCat F) {a : K ≃⋆ₐ[ℂ] K} {e : K ⊗[ℂ] K}
    (he : ∀ k, TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ k) e =
      TensorProduct.map (LinearMap.mulLeft ℂ (a k)) LinearMap.id e) (v : M.bim.ι → ℂ) :
    TwistVec M a (slotPart M e *ᵥ v) := by
  intro k
  rw [Matrix.mulVec_mulVec, right_mul_slotPart, he, ← left_mul_slotPart, ← Matrix.mulVec_mulVec]

/-- **The slot parts of a vector sum to the vector** (Theorem 43.9): for elements of `K ⊗ K` summing to `1 ⊗ 1`. -/
theorem sum_slotPart (M : BimCat F) {ι' : Type*} (s : Finset ι') (e : ι' → K ⊗[ℂ] K)
    (hsum : ∑ i ∈ s, e i = 1 ⊗ₜ 1) (v : M.bim.ι → ℂ) : ∑ i ∈ s, slotPart M (e i) *ᵥ v = v := by
  rw [← Matrix.sum_mulVec, ← map_sum, hsum, slotPart_tmul, map_one, MulOpposite.op_one, map_one, Matrix.mul_one,
    Matrix.one_mulVec]

end Slot

/-! ### Crossings of a line with a twisted bimodule -/

section Cross

open MonoidalCategory
open scoped Kronecker

variable {a : K ≃⋆ₐ[ℂ] K} {M M' : BimCat F}

/-- The left action through the adjoint of the right action map: `(l(k) ⊗ 1) R^* = R^* l(k)`. -/
theorem left_mul_actR_adj (M : BimCat F) (k : K) :
    (M.bim.left k ⊗ₖ (1 : Matrix (Fin F.k) (Fin F.k) ℂ)) * (actR M)ᴴ = (actR M)ᴴ * M.bim.left k := by
  have h := congrArg conjTranspose (actR_left M (star k))
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, M.bim.left_star,
    conjTranspose_conjTranspose] at h
  exact h

/-- The right action through the adjoint of the right action map: `(1 ⊗ r_K(x)) R^* = R^* r(x)`. -/
theorem rightMat_mul_actR_adj (M : BimCat F) (x : K) :
    ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ F.rightMat (op x)) * (actR M)ᴴ = (actR M)ᴴ * M.bim.right (op x) := by
  have h := congrArg conjTranspose (actR_right M (op (star x)))
  have e1 : (F.regular.right (op (star x)))ᴴ = F.rightMat (op x) := by
    rw [F.regular.right_star, conjTranspose_conjTranspose]
  have e2 : (M.bim.right (op (star x)))ᴴ = M.bim.right (op x) := by
    rw [M.bim.right_star, conjTranspose_conjTranspose]
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, e1, e2] at h
  exact h

/-- The balancing projection of a bimodule and a line is that of the bimodule and the reference: the line has the
left action of the reference. -/
theorem balancing_lineObj (M : BimCat F) :
    M.bim.balancing (lineObj F a).bim F.toSeparability = M.bim.balancing F.regular F.toSeparability := rfl

/-- **A unitary twisted by the automorphism of a line moves the balancing projection of the line and a bimodule to
that of the reference**: `(1 ⊗ U) Π_{L_a M} = Π_{K M'} (1 ⊗ U)`, the image of the separability element under `a`
giving the same projection. -/
theorem kron_mul_lineBalancing (U : TwistIso a M M') :
    ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U) * (lineObj F a).bim.balancing M.bim F.toSeparability =
      F.regular.balancing M'.bim F.toSeparability * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U) := by
  rw [← RefBimodule.balancing_eq F.regular M'.bim (F.toSeparability.map a) F.toSeparability]
  simp only [RefBimodule.balancing, Matrix.mul_sum, Matrix.sum_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [U.left_comm]
  rfl

/-- **The raw crossing of a line with a twisted bimodule**: `b_i ⊗ x ↦ ∑_j (b_i U(x) b_j) ⊗ b_j`, the left action
after `U`, read back through the right action. -/
def lineCrossRaw (U : TwistIso a M M') : Matrix (M'.bim.ι × Fin F.k) (Fin F.k × M.bim.ι) ℂ :=
  (actR M')ᴴ * actL M' * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U)

/-- The balancing projection fixes the raw line crossing on the left. -/
theorem balancing_mul_lineCrossRaw (U : TwistIso a M M') :
    M'.bim.balancing (lineObj F a).bim F.toSeparability * lineCrossRaw U = lineCrossRaw U := by
  rw [balancing_lineObj, ← actR_adj_mul]
  unfold lineCrossRaw
  calc (actR M')ᴴ * actR M' * ((actR M')ᴴ * actL M' * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U))
      = (actR M')ᴴ * (actR M' * (actR M')ᴴ) * actL M' * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [actR_mul_adj, Matrix.mul_one]

/-- The balancing projection fixes the raw line crossing on the right. -/
theorem lineCrossRaw_mul_balancing (U : TwistIso a M M') :
    lineCrossRaw U * (lineObj F a).bim.balancing M.bim F.toSeparability = lineCrossRaw U := by
  unfold lineCrossRaw
  calc (actR M')ᴴ * actL M' * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U) *
        (lineObj F a).bim.balancing M.bim F.toSeparability
      = (actR M')ᴴ * actL M' * (F.regular.balancing M'.bim F.toSeparability *
          ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U)) := by
        rw [Matrix.mul_assoc _ ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U), kron_mul_lineBalancing]
    _ = (actR M')ᴴ * (actL M' * (actL M')ᴴ) * actL M' * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U) := by
        rw [← actL_adj_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [actL_mul_adj, Matrix.mul_one]

/-- The source projection of the raw line crossing is the balancing projection. -/
theorem lineCrossRaw_adj_mul (U : TwistIso a M M') :
    (lineCrossRaw U)ᴴ * lineCrossRaw U = (lineObj F a).bim.balancing M.bim F.toSeparability := by
  have hU : ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U)ᴴ * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, U.adj_mul,
      one_kronecker_one]
  unfold lineCrossRaw
  calc ((actR M')ᴴ * actL M' * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U))ᴴ *
        ((actR M')ᴴ * actL M' * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U))
      = ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U)ᴴ * (actL M')ᴴ * (actR M' * (actR M')ᴴ) * actL M' *
          ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U) := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U)ᴴ * (F.regular.balancing M'.bim F.toSeparability *
          ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U)) := by
        rw [actR_mul_adj, Matrix.mul_one, ← actL_adj_mul]; simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U)ᴴ * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U) *
          (lineObj F a).bim.balancing M.bim F.toSeparability := by
        rw [← kron_mul_lineBalancing, Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.one_mul]

/-- The range projection of the raw line crossing is the balancing projection. -/
theorem lineCrossRaw_mul_adj (U : TwistIso a M M') :
    lineCrossRaw U * (lineCrossRaw U)ᴴ = M'.bim.balancing (lineObj F a).bim F.toSeparability := by
  have hU : ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U) * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U)ᴴ = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, U.mul_adj,
      one_kronecker_one]
  rw [balancing_lineObj, ← actR_adj_mul]
  unfold lineCrossRaw
  calc (actR M')ᴴ * actL M' * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U) *
        ((actR M')ᴴ * actL M' * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U))ᴴ
      = (actR M')ᴴ * actL M' * (((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U) *
          ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U)ᴴ) * (actL M')ᴴ * actR M' := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (actR M')ᴴ * (actL M' * (actL M')ᴴ) * actR M' := by
        rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [actL_mul_adj, Matrix.mul_one]

/-- The raw crossing intertwines the left actions. -/
theorem lineCrossRaw_left (U : TwistIso a M M') (k : K) :
    lineCrossRaw U * ((lineObj F a).bim.left k ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) =
      (M'.bim.left k ⊗ₖ (1 : Matrix (Fin F.k) (Fin F.k) ℂ)) * lineCrossRaw U := by
  change lineCrossRaw U * (F.regular.left k ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) = _
  have hk : ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U) * (F.regular.left k ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) =
      (F.regular.left k ⊗ₖ (1 : Matrix M'.bim.ι M'.bim.ι ℂ)) * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U) := by
    simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  unfold lineCrossRaw
  calc (actR M')ᴴ * actL M' * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U) *
        (F.regular.left k ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ))
      = (actR M')ᴴ * (actL M' * (F.regular.left k ⊗ₖ (1 : Matrix M'.bim.ι M'.bim.ι ℂ))) *
          ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U) := by
        rw [Matrix.mul_assoc _ ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U), hk]
        simp only [Matrix.mul_assoc]
    _ = (actR M')ᴴ * M'.bim.left k * actL M' * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U) := by
        rw [actL_left]; simp only [Matrix.mul_assoc]
    _ = (M'.bim.left k ⊗ₖ (1 : Matrix (Fin F.k) (Fin F.k) ℂ)) *
          ((actR M')ᴴ * actL M' * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U)) := by
        rw [← left_mul_actR_adj]; simp only [Matrix.mul_assoc]

/-- The raw crossing intertwines the right actions, the right action of the line being twisted by `a`. -/
theorem lineCrossRaw_right (U : TwistIso a M M') (c : Kᵐᵒᵖ) :
    lineCrossRaw U * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ M.bim.right c) =
      ((1 : Matrix M'.bim.ι M'.bim.ι ℂ) ⊗ₖ (lineObj F a).bim.right c) * lineCrossRaw U := by
  obtain ⟨x, rfl⟩ : ∃ x, op x = c := ⟨unop c, op_unop c⟩
  change _ = ((1 : Matrix M'.bim.ι M'.bim.ι ℂ) ⊗ₖ F.rightMat (op (a x))) * lineCrossRaw U
  have hc : ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U) *
      ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ M.bim.right (op x)) =
      ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ M'.bim.right (op (a x))) *
        ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, U.right_comm]
  unfold lineCrossRaw
  calc (actR M')ᴴ * actL M' * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U) *
        ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ M.bim.right (op x))
      = (actR M')ᴴ * (actL M' * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ M'.bim.right (op (a x)))) *
          ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U) := by
        rw [Matrix.mul_assoc _ ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U), hc]
        simp only [Matrix.mul_assoc]
    _ = (actR M')ᴴ * M'.bim.right (op (a x)) * actL M' * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ U.U) := by
        rw [actL_right]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← rightMat_mul_actR_adj]; simp only [Matrix.mul_assoc]

/-- **The crossing of a line with a bimodule along a twisted unitary** (Lemma 13.27, rule 2, the unitary `W_g`): for `U`
twisted by `a`, `η ⊗ x ↦ U(x) ⊗ η` from `L_a M` to `M' L_a`, in the balanced coordinates; it is well defined since
`U(k x) = a(k) U(x)`. -/
def lineCross (U : TwistIso a M M') : lineObj F a ⊗ M ⟶ M' ⊗ lineObj F a :=
  ofMat ((bc M' (lineObj F a)).Eᴴ * lineCrossRaw U * (bc (lineObj F a) M).E)
    (fun k => bim_compress_intertwine (bc (lineObj F a) M).range (bc M' (lineObj F a)).range
      (bc (lineObj F a) M).iso (bc M' (lineObj F a)).iso
      (by rw [balancing_mul_lineCrossRaw, lineCrossRaw_mul_balancing])
      ((lineObj F a).bim.balancing_left_comm M.bim F.toSeparability k) (lineCrossRaw_left U k))
    (fun c => bim_compress_intertwine (bc (lineObj F a) M).range (bc M' (lineObj F a)).range
      (bc (lineObj F a) M).iso (bc M' (lineObj F a)).iso
      (by rw [balancing_mul_lineCrossRaw, lineCrossRaw_mul_balancing])
      ((lineObj F a).bim.balancing_right_comm M.bim F.toSeparability (unop c)) (lineCrossRaw_right U c))

/-- The line crossing is an isometry. -/
theorem lineCross_adj_mul (U : TwistIso a M M') : (mat (lineCross U))ᴴ * mat (lineCross U) = 1 := by
  change ((bc M' (lineObj F a)).Eᴴ * lineCrossRaw U * (bc (lineObj F a) M).E)ᴴ *
      ((bc M' (lineObj F a)).Eᴴ * lineCrossRaw U * (bc (lineObj F a) M).E) = 1
  calc _ = (bc (lineObj F a) M).Eᴴ * ((lineCrossRaw U)ᴴ * ((bc M' (lineObj F a)).E * (bc M' (lineObj F a)).Eᴴ *
          lineCrossRaw U)) * (bc (lineObj F a) M).E := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (bc (lineObj F a) M).Eᴴ * ((lineCrossRaw U)ᴴ * lineCrossRaw U) * (bc (lineObj F a) M).E := by
        rw [(bc M' (lineObj F a)).range, balancing_mul_lineCrossRaw]
    _ = 1 := by
        rw [lineCrossRaw_adj_mul, Matrix.mul_assoc, (bc (lineObj F a) M).balancing_E, (bc (lineObj F a) M).iso]

/-- The line crossing is a coisometry. -/
theorem lineCross_mul_adj (U : TwistIso a M M') : mat (lineCross U) * (mat (lineCross U))ᴴ = 1 := by
  change ((bc M' (lineObj F a)).Eᴴ * lineCrossRaw U * (bc (lineObj F a) M).E) *
      ((bc M' (lineObj F a)).Eᴴ * lineCrossRaw U * (bc (lineObj F a) M).E)ᴴ = 1
  calc _ = (bc M' (lineObj F a)).Eᴴ * lineCrossRaw U * ((bc (lineObj F a) M).E * (bc (lineObj F a) M).Eᴴ) *
          (lineCrossRaw U)ᴴ * (bc M' (lineObj F a)).E := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (bc M' (lineObj F a)).Eᴴ * (lineCrossRaw U * (lineCrossRaw U)ᴴ) * (bc M' (lineObj F a)).E := by
        rw [(bc (lineObj F a) M).range, Matrix.mul_assoc ((bc M' (lineObj F a)).Eᴴ) (lineCrossRaw U),
          lineCrossRaw_mul_balancing]
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [lineCrossRaw_mul_adj, Matrix.mul_assoc, (bc M' (lineObj F a)).balancing_E, (bc M' (lineObj F a)).iso]

/-- **The passage of a line through a bimodule with a unitary twisted by the automorphism of the line** (Lemma 13.27,
rule 2: the unitary `W_g` of a carrier with the slot action). -/
def linePass (U : TwistIso a M M) : SymPlGH.Evaluation.Odd.Structure.Passage bimMonoidalDagger (lineObj F a) M where
  map := lineCross U
  unitary_left := mat_injective (lineCross_adj_mul U)
  unitary_right := mat_injective (lineCross_mul_adj U)

/-- The left action map takes `η ⊗ w` to `w`. -/
theorem actL_mulVec_unit (M : BimCat F) (w : M.bim.ι → ℂ) :
    actL M *ᵥ (fun p : Fin F.k × M.bim.ι => unitVec F p.1 * w p.2) = w := by
  ext m
  have e := congrFun (left_mulVec_expand M 1 w) m
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one, map_one, Matrix.one_mulVec] at e
  rw [← e]
  simp only [mulVec, dotProduct, actL, of_apply, Fintype.sum_prod_type, unitVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The raw crossing on `η ⊗ v` is `U(v)` read back through the right action. -/
theorem lineCrossRaw_mulVec_unit (U : TwistIso a M M') (v : M.bim.ι → ℂ) :
    lineCrossRaw U *ᵥ (fun p : Fin F.k × M.bim.ι => unitVec F p.1 * v p.2) = (actR M')ᴴ *ᵥ (U.U *ᵥ v) := by
  rw [lineCrossRaw, ← Matrix.mulVec_mulVec, kronecker_mulVec_prod, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    actL_mulVec_unit]

/-- **The balanced class of `∑_j x b_j ⊗ b_j` is that of `x ⊗ η`** in the product of a bimodule and a line
(`∑ b_j² = 1`). -/
theorem balancedVec_actR_adj (M : BimCat F) (w : M.bim.ι → ℂ) :
    (bc M (lineObj F a)).Eᴴ *ᵥ ((actR M)ᴴ *ᵥ w) = balancedVec (N := lineObj F a) w (unitVec F) := by
  have hsplit : (actR M)ᴴ *ᵥ w = ∑ j, (M.bim.right (op (F.b j)) ⊗ₖ (1 : Matrix (Fin F.k) (Fin F.k) ℂ)) *ᵥ
      (fun p : M.bim.ι × Fin F.k => w p.1 * (Pi.single j (1 : ℂ) : Fin F.k → ℂ) p.2) := by
    ext ⟨m, i⟩
    rw [Finset.sum_apply]
    simp only [kronecker_mulVec_prod, Matrix.one_mulVec]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp only [Pi.single_eq_same, mul_one]
    rw [← right_b_adj M i]
    simp only [mulVec, dotProduct, conjTranspose_apply, actR, of_apply]
  have hj : ∀ j, (bc M (lineObj F a)).Eᴴ *ᵥ ((M.bim.right (op (F.b j)) ⊗ₖ (1 : Matrix (Fin F.k) (Fin F.k) ℂ)) *ᵥ
      (fun p : M.bim.ι × Fin F.k => w p.1 * (Pi.single j (1 : ℂ) : Fin F.k → ℂ) p.2)) =
      (bc M (lineObj F a)).Eᴴ *ᵥ
        (fun p : M.bim.ι × Fin F.k => w p.1 * (F.leftMat (F.b j) *ᵥ (Pi.single j (1 : ℂ) : Fin F.k → ℂ)) p.2) := by
    intro j
    rw [Matrix.mulVec_mulVec, (bc M (lineObj F a)).adj_balanced (F.b j), ← Matrix.mulVec_mulVec,
      kronecker_mulVec_prod, Matrix.one_mulVec]
  have hsum : ∑ j, F.leftMat (F.b j) *ᵥ (Pi.single j (1 : ℂ) : Fin F.k → ℂ) = unitVec F := by
    calc ∑ j, F.leftMat (F.b j) *ᵥ (Pi.single j (1 : ℂ) : Fin F.k → ℂ)
        = ∑ j, F.leftMat (F.b j) *ᵥ (F.leftMat (F.b j) *ᵥ unitVec F) := by simp only [leftMat_b_unitVec]
      _ = F.leftMat (∑ j, F.b j * F.b j) *ᵥ unitVec F := by
          simp only [Matrix.mulVec_mulVec, ← map_mul, map_sum, Matrix.sum_mulVec]
      _ = unitVec F := by rw [F.sum_sq, map_one, Matrix.one_mulVec]
  rw [hsplit, Matrix.mulVec_sum]
  simp only [hj]
  rw [← Matrix.mulVec_sum]
  unfold balancedVec
  congr 1
  ext p
  rw [Finset.sum_apply, ← hsum]
  simp only [Finset.sum_apply, Finset.mul_sum]

/-- **The crossing takes `η ⊗ v` to `U(v) ⊗ η`** (Lemma 13.27, rule 2). -/
theorem lineCross_unit (U : TwistIso a M M') (v : M.bim.ι → ℂ) :
    mat (lineCross U) *ᵥ balancedVec (M := lineObj F a) (unitVec F) v =
      balancedVec (N := lineObj F a) (U.U *ᵥ v) (unitVec F) := by
  change ((bc M' (lineObj F a)).Eᴴ * lineCrossRaw U * (bc (lineObj F a) M).E) *ᵥ
      ((bc (lineObj F a) M).Eᴴ *ᵥ fun p => unitVec F p.1 * v p.2) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc _ (bc (lineObj F a) M).E, (bc (lineObj F a) M).range,
    Matrix.mul_assoc ((bc M' (lineObj F a)).Eᴴ), lineCrossRaw_mul_balancing, ← Matrix.mulVec_mulVec,
    lineCrossRaw_mulVec_unit, balancedVec_actR_adj]

end Cross

/-! ### Coordinates of maps from lines -/

section Coord

open MonoidalCategory
open scoped Kronecker

variable {a a' : K ≃⋆ₐ[ℂ] K} {M N : BimCat F}

/-- **The coordinate matrix of a map from a line in a family of the reference**: the column at `i` is the value
`u(e i) = e i · u(η)`. -/
def lineCoord (u : lineObj F a ⟶ M) {ι' : Type*} (e : ι' → K) : Matrix M.bim.ι ι' ℂ :=
  Matrix.of fun m i => (M.bim.left (e i) *ᵥ (mat u *ᵥ unitVec F)) m

/-- In the orthonormal basis of the reference the coordinate matrix is the matrix of the map. -/
theorem lineCoord_b (u : lineObj F a ⟶ M) : lineCoord u F.b = mat u := by
  have h := congrArg mat (eq_lineMap u)
  rw [mat_lineMap] at h
  exact h.symm

/-- **The range projection of a map from a line in another orthonormal basis** of the reference: `u u† = U Uᴴ` for
the coordinate matrix `U` in a family `e` expanding every element in the trace form. -/
theorem mat_adj_comp_lineCoord (u : lineObj F a ⟶ M) {ι' : Type*} [Fintype ι'] (e : ι' → K)
    (span : ∀ x : K, ∑ i, F.τ (star (e i) * x) • e i = x) :
    mat (adj u ≫ u) = lineCoord u e * (lineCoord u e)ᴴ := by
  have hP : lineCoord u e = mat u * Matrix.of fun j i => F.τ (F.b j * e i) := by
    ext m i
    rw [← lineCoord_b u, Matrix.mul_apply]
    have h := congrFun (left_mulVec_expand M (e i) (mat u *ᵥ unitVec F)) m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simp only [lineCoord, Matrix.of_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hPP : (Matrix.of fun j i => F.τ (F.b j * e i)) * (Matrix.of fun j i => F.τ (F.b j * e i))ᴴ =
      (1 : Matrix (Fin F.k) (Fin F.k) ℂ) := by
    ext j j'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have e1 : ∀ i, star (F.τ (F.b j' * e i)) = F.τ (star (e i) * F.b j') := fun i => by
      rw [← F.trace_star, star_mul, F.sa]
    simp only [e1]
    rw [← F.orthonormal j j']
    conv_rhs => rw [← span (F.b j')]
    rw [Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
  rw [mat_comp, mat_adj, hP, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ (Matrix.of fun j i => F.τ (F.b j * e i))ᴴ, hPP, Matrix.one_mul]

/-- The trace of the right multiplication by an element of the reference is its trace (`∑ b_i² = 1`). -/
theorem trace_rightMat (c : K) : (F.rightMat (op c)).trace = F.τ c := by
  change ∑ i, F.τ (F.b i * (F.b i * c)) = F.τ c
  rw [← map_sum]
  congr 1
  simp only [← mul_assoc, ← Finset.sum_mul, F.sum_sq, one_mul]

/-- The product of a matrix with `M ⊗ 1` at an entry. -/
theorem mul_kronOne_apply {A B C W : Type*} [Fintype B] [Fintype W] [DecidableEq W] (N₀ : Matrix A (B × W) ℂ)
    (M₀ : Matrix B C ℂ) (l : A) (i : C) (j : W) :
    (N₀ * (M₀ ⊗ₖ (1 : Matrix W W ℂ))) l (i, j) = ∑ i', N₀ l (i', j) * M₀ i' i := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [Matrix.kroneckerMap_apply]
  · intro j' _ hj'
    simp [Matrix.kroneckerMap_apply, hj']
  · simp

/-- The product of a matrix with `1 ⊗ M` at an entry. -/
theorem mul_oneKron_apply {A B C W : Type*} [Fintype B] [Fintype W] [DecidableEq W] (N₀ : Matrix A (W × B) ℂ)
    (M₀ : Matrix B C ℂ) (l : A) (j : W) (i : C) :
    (N₀ * ((1 : Matrix W W ℂ) ⊗ₖ M₀)) l (j, i) = ∑ i', N₀ l (j, i') * M₀ i' i := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun i' _ => ?_
    simp [Matrix.kroneckerMap_apply]
  · intro j' _ hj'
    exact Finset.sum_eq_zero fun i' _ => by simp [Matrix.kroneckerMap_apply, hj']
  · simp

/-- The entry of the left multiplication matrix by `x` at `(i, j)` is `τ (b i * (x * b j))`. -/
theorem leftMat_apply (x : K) (i j : Fin F.k) : F.leftMat x i j = F.τ (F.b i * (x * F.b j)) := rfl

/-- The entry of the right multiplication matrix by `c` at `(i, j)` is `τ (b i * (b j * c))`. -/
theorem rightMat_apply (c : K) (i j : Fin F.k) : F.rightMat (op c) i j = F.τ (F.b i * (F.b j * c)) := rfl

variable (F) in
/-- **The raw join of two lines**: `x ⊗ y ↦ x a(y)`, in the orthonormal basis. -/
def lineJoinRaw (a : K ≃⋆ₐ[ℂ] K) : Matrix (Fin F.k) (Fin F.k × Fin F.k) ℂ :=
  Matrix.of fun l p => F.τ (F.b l * (F.b p.1 * a (F.b p.2)))

/-- The raw join is a coisometry (the special normalization). -/
theorem lineJoinRaw_mul_adj (a : K ≃⋆ₐ[ℂ] K) : lineJoinRaw F a * (lineJoinRaw F a)ᴴ = 1 := by
  ext l l'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, lineJoinRaw, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.one_apply]
  have hstar : ∀ i j, star (F.τ (F.b l' * (F.b i * a (F.b j)))) = F.τ (a (F.b j) * (F.b i * F.b l')) := by
    intro i j
    rw [← F.trace_star, star_mul, star_mul, ← map_star, F.sa, F.sa, F.sa, mul_assoc]
  have hj : ∀ j, ∑ i, F.τ (F.b l * (F.b i * a (F.b j))) * F.τ (a (F.b j) * (F.b i * F.b l')) =
      F.τ (a (F.b j) * (a (F.b j) * F.b l * F.b l')) := by
    intro j
    have h := F.sum_coord (a (F.b j) * F.b l) (F.sandwich (a (F.b j)) (F.b l'))
    simp only [RefFrobenius.sandwich_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [F.trace_comm (F.b l), mul_assoc]
  simp only [hstar]
  rw [Finset.sum_comm]
  simp only [hj]
  rw [← F.orthonormal l l', ← map_sum]
  congr 1
  calc ∑ j, a (F.b j) * (a (F.b j) * F.b l * F.b l') = (∑ j, a (F.b j * F.b j)) * F.b l * F.b l' := by
        simp only [map_mul, Finset.sum_mul, mul_assoc]
    _ = F.b l * F.b l' := by rw [← map_sum, F.sum_sq, map_one, one_mul]

/-- The raw join is balanced: `x a(c) ⊗ y` and `x ⊗ c y` have the same image. -/
theorem lineJoinRaw_balanced (a a' : K ≃⋆ₐ[ℂ] K) (c : K) :
    lineJoinRaw F a * ((lineObj F a).bim.right (op c) ⊗ₖ (1 : Matrix (Fin F.k) (Fin F.k) ℂ)) =
      lineJoinRaw F a * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ (lineObj F a').bim.left c) := by
  change lineJoinRaw F a * (F.rightMat (op (a c)) ⊗ₖ (1 : Matrix (Fin F.k) (Fin F.k) ℂ)) =
    lineJoinRaw F a * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ F.leftMat c)
  ext l ⟨i, j⟩
  rw [mul_kronOne_apply, mul_oneKron_apply]
  simp only [lineJoinRaw, Matrix.of_apply, leftMat_apply, rightMat_apply]
  have h1 := F.sum_coord (F.b i * a c) (F.sandwich (F.b l) (a (F.b j)))
  have h2 := F.sum_coord_aut a (c * F.b j) (F.b l * F.b i)
  simp only [RefFrobenius.sandwich_apply] at h1
  calc ∑ x, F.τ (F.b l * (F.b x * a (F.b j))) * F.τ (F.b x * (F.b i * a c))
      = F.τ (F.b l * (F.b i * a c * a (F.b j))) := by
        rw [← h1]; exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    _ = F.τ (F.b l * F.b i * a (c * F.b j)) := by rw [map_mul a c (F.b j)]; simp only [mul_assoc]
    _ = _ := by
        rw [← h2]; exact Finset.sum_congr rfl fun x _ => by rw [mul_comm, mul_assoc]

/-- The raw join carries the left action of the reference. -/
theorem lineJoinRaw_left (a : K ≃⋆ₐ[ℂ] K) (x : K) :
    lineJoinRaw F a * (F.leftMat x ⊗ₖ (1 : Matrix (Fin F.k) (Fin F.k) ℂ)) = F.leftMat x * lineJoinRaw F a := by
  ext l ⟨i, j⟩
  rw [mul_kronOne_apply, Matrix.mul_apply]
  simp only [lineJoinRaw, Matrix.of_apply, leftMat_apply]
  have h1 := F.sum_coord (x * F.b i) (F.sandwich (F.b l) (a (F.b j)))
  have h2 := F.sum_coord (F.b i * a (F.b j)) (F.sandwich (F.b l * x) 1)
  simp only [RefFrobenius.sandwich_apply, mul_one] at h1 h2
  calc ∑ y, F.τ (F.b l * (F.b y * a (F.b j))) * F.τ (F.b y * (x * F.b i))
      = F.τ (F.b l * (x * F.b i * a (F.b j))) := by
        rw [← h1]; exact Finset.sum_congr rfl fun y _ => mul_comm _ _
    _ = F.τ (F.b l * x * (F.b i * a (F.b j))) := by simp only [mul_assoc]
    _ = _ := by
        rw [← h2]; exact Finset.sum_congr rfl fun y _ => by rw [mul_comm, mul_assoc]

/-- The raw join carries the right action, twisted by `a ∘ a'` on the line of the composite. -/
theorem lineJoinRaw_right (a a' : K ≃⋆ₐ[ℂ] K) (c : K) :
    lineJoinRaw F a * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ (lineObj F a').bim.right (op c)) =
      (lineObj F (a'.trans a)).bim.right (op c) * lineJoinRaw F a := by
  change lineJoinRaw F a * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ F.rightMat (op (a' c))) =
    F.rightMat (op (a (a' c))) * lineJoinRaw F a
  ext l ⟨i, j⟩
  rw [mul_oneKron_apply, Matrix.mul_apply]
  simp only [lineJoinRaw, Matrix.of_apply, rightMat_apply]
  have h1 := F.sum_coord_aut a (F.b j * a' c) (F.b l * F.b i)
  have h2 := F.sum_coord (F.b i * a (F.b j)) (F.sandwich (F.b l) (a (a' c)))
  simp only [RefFrobenius.sandwich_apply] at h2
  calc ∑ y, F.τ (F.b l * (F.b i * a (F.b y))) * F.τ (F.b y * (F.b j * a' c))
      = F.τ (F.b l * F.b i * a (F.b j * a' c)) := by
        rw [← h1]; exact Finset.sum_congr rfl fun y _ => by rw [mul_comm, mul_assoc]
    _ = F.τ (F.b l * (F.b i * a (F.b j) * a (a' c))) := by rw [map_mul a (F.b j) (a' c)]; simp only [mul_assoc]
    _ = _ := by
        rw [← h2]; exact Finset.sum_congr rfl fun y _ => mul_comm _ _

/-- The raw join of the units is the unit. -/
theorem lineJoinRaw_unit (a : K ≃⋆ₐ[ℂ] K) :
    lineJoinRaw F a *ᵥ (fun p : Fin F.k × Fin F.k => unitVec F p.1 * unitVec F p.2) = unitVec F := by
  ext l
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, lineJoinRaw, Matrix.of_apply, unitVec]
  have hi : ∀ i, ∑ j, F.τ (F.b l * (F.b i * a (F.b j))) * (F.τ (F.b i) * F.τ (F.b j)) =
      F.τ (F.b i) * F.τ (F.b l * F.b i) := by
    intro i
    have h := F.sum_coord_aut a 1 (F.b l * F.b i)
    simp only [mul_one, map_one] at h
    rw [← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc]; ring
  simp only [hi]
  have h := F.sum_coord 1 (F.sandwich (F.b l) 1)
  simp only [RefFrobenius.sandwich_apply, mul_one] at h
  exact h

/-- The dimension of the reference is the trace of the balancing projection of two lines. -/
theorem lineJoinRaw_card (a a' : K ≃⋆ₐ[ℂ] K) :
    (Fintype.card (Fin F.k) : ℂ) = ((lineObj F a).bim.balancing (lineObj F a').bim F.toSeparability).trace := by
  have h := RefBimodule.trace_balancing_of_free (lineObj F a).bim (lineObj F a').bim F 1 fun x => by
    change (F.rightMat (op (a x))).trace = 1 * F.τ x
    rw [trace_rightMat, F.tau_map, one_mul]
  rw [one_mul] at h
  exact h.symm

/-- **The raw join restricted to the balanced range is an isometry onto it**: `Jᴴ J = Π`. -/
theorem lineJoinRaw_adj_mul (a a' : K ≃⋆ₐ[ℂ] K) :
    (lineJoinRaw F a)ᴴ * lineJoinRaw F a = (lineObj F a).bim.balancing (lineObj F a').bim F.toSeparability :=
  RefBimodule.coisometry_balancing (lineObj F a).bim (lineObj F a').bim F.toSeparability (lineJoinRaw F a)
    (lineJoinRaw_mul_adj a) (lineJoinRaw_balanced a a') (lineJoinRaw_card a a')

/-- The balancing projection fixes the adjoint raw line join. -/
theorem balancing_mul_lineJoinRaw_adj (a a' : K ≃⋆ₐ[ℂ] K) :
    (lineObj F a).bim.balancing (lineObj F a').bim F.toSeparability * (lineJoinRaw F a)ᴴ = (lineJoinRaw F a)ᴴ := by
  rw [← lineJoinRaw_adj_mul a a', Matrix.mul_assoc, lineJoinRaw_mul_adj, Matrix.mul_one]

/-- The adjoint raw line join intertwines the left multiplications. -/
theorem lineJoinRaw_adj_left (a : K ≃⋆ₐ[ℂ] K) (x : K) :
    (F.leftMat x ⊗ₖ (1 : Matrix (Fin F.k) (Fin F.k) ℂ)) * (lineJoinRaw F a)ᴴ = (lineJoinRaw F a)ᴴ * F.leftMat x := by
  have hs : F.leftMat (star x) = (F.leftMat x)ᴴ := F.regular.left_star x
  have h := congrArg conjTranspose (lineJoinRaw_left (F := F) a (star x))
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hs,
    conjTranspose_conjTranspose] at h
  exact h

/-- The adjoint raw line join intertwines the twisted right multiplications. -/
theorem lineJoinRaw_adj_right (a a' : K ≃⋆ₐ[ℂ] K) (c : K) :
    ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ F.rightMat (op (a' c))) * (lineJoinRaw F a)ᴴ =
      (lineJoinRaw F a)ᴴ * F.rightMat (op (a (a' c))) := by
  have hs : ∀ y : K, F.rightMat (op (star y)) = (F.rightMat (op y))ᴴ := fun y => F.regular.right_star y
  have h := congrArg conjTranspose (lineJoinRaw_right (F := F) a a' (star c))
  change (lineJoinRaw F a * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ F.rightMat (op (a' (star c)))))ᴴ =
    (F.rightMat (op (a (a' (star c)))) * lineJoinRaw F a)ᴴ at h
  rw [map_star a' c, map_star a (a' c), conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker,
    conjTranspose_one, hs, hs, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at h
  exact h

variable (F) in
/-- The matrix of the join of two lines: the adjoint of the raw join on the balanced range. -/
def lineJoinMat (a a' : K ≃⋆ₐ[ℂ] K) : Matrix (Fin (bc (lineObj F a) (lineObj F a')).d) (Fin F.k) ℂ :=
  (lineJoinRaw F a * (bc (lineObj F a) (lineObj F a')).E)ᴴ

/-- The line join matrix is the adjoint balanced embedding times the adjoint raw line join. -/
theorem lineJoinMat_eq (a a' : K ≃⋆ₐ[ℂ] K) :
    lineJoinMat F a a' = (bc (lineObj F a) (lineObj F a')).Eᴴ * (lineJoinRaw F a)ᴴ := by
  rw [lineJoinMat, conjTranspose_mul]

/-- The line join matrix intertwines the left actions. -/
theorem lineJoinMat_left (a a' : K ≃⋆ₐ[ℂ] K) (x : K) :
    lineJoinMat F a a' * F.leftMat x =
      (bc (lineObj F a) (lineObj F a')).Eᴴ * (F.leftMat x ⊗ₖ (1 : Matrix (Fin F.k) (Fin F.k) ℂ)) *
        (bc (lineObj F a) (lineObj F a')).E * lineJoinMat F a a' := by
  rw [lineJoinMat_eq]
  calc (bc (lineObj F a) (lineObj F a')).Eᴴ * (lineJoinRaw F a)ᴴ * F.leftMat x
      = (bc (lineObj F a) (lineObj F a')).Eᴴ * ((F.leftMat x ⊗ₖ (1 : Matrix (Fin F.k) (Fin F.k) ℂ)) *
          ((lineObj F a).bim.balancing (lineObj F a').bim F.toSeparability * (lineJoinRaw F a)ᴴ)) := by
        rw [balancing_mul_lineJoinRaw_adj, lineJoinRaw_adj_left, Matrix.mul_assoc]
    _ = _ := by rw [← (bc (lineObj F a) (lineObj F a')).range]; simp only [Matrix.mul_assoc]

/-- The line join matrix intertwines the twisted right actions. -/
theorem lineJoinMat_right (a a' : K ≃⋆ₐ[ℂ] K) (c : K) :
    lineJoinMat F a a' * F.rightMat (op (a (a' c))) =
      (bc (lineObj F a) (lineObj F a')).Eᴴ * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ F.rightMat (op (a' c))) *
        (bc (lineObj F a) (lineObj F a')).E * lineJoinMat F a a' := by
  rw [lineJoinMat_eq]
  calc (bc (lineObj F a) (lineObj F a')).Eᴴ * (lineJoinRaw F a)ᴴ * F.rightMat (op (a (a' c)))
      = (bc (lineObj F a) (lineObj F a')).Eᴴ * (((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ F.rightMat (op (a' c))) *
          ((lineObj F a).bim.balancing (lineObj F a').bim F.toSeparability * (lineJoinRaw F a)ᴴ)) := by
        rw [balancing_mul_lineJoinRaw_adj, lineJoinRaw_adj_right, Matrix.mul_assoc]
    _ = _ := by rw [← (bc (lineObj F a) (lineObj F a')).range]; simp only [Matrix.mul_assoc]

/-- The line join matrix sends the unit vector to the compressed tensor of unit vectors. -/
theorem lineJoinMat_unit (a a' : K ≃⋆ₐ[ℂ] K) :
    lineJoinMat F a a' *ᵥ unitVec F =
      (bc (lineObj F a) (lineObj F a')).Eᴴ *ᵥ (fun p : Fin F.k × Fin F.k => unitVec F p.1 * unitVec F p.2) := by
  have hT : (lineJoinRaw F a)ᴴ *ᵥ unitVec F = (lineObj F a).bim.balancing (lineObj F a').bim F.toSeparability *ᵥ
      (fun p : Fin F.k × Fin F.k => unitVec F p.1 * unitVec F p.2) := by
    conv_lhs => rw [← lineJoinRaw_unit (F := F) a]
    rw [Matrix.mulVec_mulVec, lineJoinRaw_adj_mul a a']
  rw [lineJoinMat_eq, ← Matrix.mulVec_mulVec, hT, Matrix.mulVec_mulVec,
    (bc (lineObj F a) (lineObj F a')).adj_balancing]

variable (F) in
/-- **The join of two lines as a map** `L_(a ∘ a') → L_a L_a'`: the adjoint of the raw join on the balanced range. -/
def lineJoinIso (a a' : K ≃⋆ₐ[ℂ] K) : lineObj F (a'.trans a) ⟶ lineObj F a ⊗ lineObj F a' :=
  ofMat (lineJoinMat F a a') (fun x => lineJoinMat_left a a' x) fun c => by
    obtain ⟨y, rfl⟩ : ∃ y, op y = c := ⟨unop c, op_unop c⟩
    exact lineJoinMat_right a a' y

variable (F) in
/-- **The unitary join of two lines** `L_(a ∘ a') → L_a L_a'` (Lemma 13.27: inverse to the unitary
`L_g L_h → L_{gh}` given by `x ⊗ y ↦ x α_g(y)`): the join of the identities. -/
def lineJoinUnit (a a' : K ≃⋆ₐ[ℂ] K) : lineObj F (a'.trans a) ⟶ lineObj F a ⊗ lineObj F a' :=
  lineJoin (𝟙 _) (𝟙 _)

/-- The unitary line join is the line join isomorphism. -/
theorem lineJoinUnit_eq (a a' : K ≃⋆ₐ[ℂ] K) : lineJoinUnit F a a' = lineJoinIso F a a' := by
  conv_rhs => rw [eq_lineMap (lineJoinIso F a a')]
  unfold lineJoinUnit lineJoin
  congr 1
  rw [balancedVec]
  simp only [mat_id, Matrix.one_mulVec]
  exact (lineJoinMat_unit a a').symm

/-- The matrix of the unitary line join is the line join matrix. -/
theorem mat_lineJoinUnit (a a' : K ≃⋆ₐ[ℂ] K) : mat (lineJoinUnit F a a') = lineJoinMat F a a' :=
  congrArg mat (lineJoinUnit_eq a a')

/-- **The join of two maps from lines is the unitary join of the lines followed by their product** (Theorem 43.9). -/
theorem lineJoin_eq (u : lineObj F a ⟶ M) (u' : lineObj F a' ⟶ N) :
    lineJoin u u' = lineJoinUnit F a a' ≫ (u ⊗ₘ u') := by
  have key : (bc M N).Eᴴ *ᵥ (fun p : M.bim.ι × N.bim.ι => (mat u *ᵥ unitVec F) p.1 * (mat u' *ᵥ unitVec F) p.2) =
      (tmat (mat u) (mat u') * lineJoinMat F a a') *ᵥ unitVec F := by
    rw [← Matrix.mulVec_mulVec, lineJoinMat_unit, tmat, Matrix.mulVec_mulVec,
      Matrix.mul_assoc _ (bc (lineObj F a) (lineObj F a')).E, (bc (lineObj F a) (lineObj F a')).range,
      Matrix.mul_assoc, ← RefBimodule.balancing_tensor_comm F.toSeparability u u', ← Matrix.mul_assoc,
      (bc M N).adj_balancing, ← Matrix.mulVec_mulVec, kronecker_mulVec_prod]
  conv_rhs => rw [eq_lineMap (lineJoinUnit F a a' ≫ (u ⊗ₘ u'))]
  unfold lineJoin
  congr 1
  rw [mat_comp, mat_lineJoinUnit, mat_tensorHom']
  exact key

end Coord

/-! ### Bends -/

section Bend

open MonoidalCategory

/-- **The bend of a map from a line at a carrier** (Theorem 43.9): the cup `c : 1 → P Q`, the passage `σ` of the line
through `P` (the unitary `W_g` of Lemma 13.27), then `u`. -/
def lineBend {a : K ≃⋆ₐ[ℂ] K} {M P Q : BimCat F} (c : 𝟙_ (BimCat F) ⟶ P ⊗ Q)
    (σ : SymPlGH.Evaluation.Odd.Structure.Passage bimMonoidalDagger (lineObj F a) P) (u : lineObj F a ⟶ M) :
    lineObj F a ⟶ P ⊗ (M ⊗ Q) :=
  (ρ_ _).inv ≫ (lineObj F a ◁ c) ≫ (α_ _ _ _).inv ≫ (σ.map ▷ Q) ≫ (α_ _ _ _).hom ≫ (P ◁ (u ▷ Q))

end Bend

end SymPlGH.Evaluation.Odd.Chains.BimCat
