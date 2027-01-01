module

public import SymPlGH.Evaluation.Odd.Record.RelativeTensor
public import SymPlGH.Paper.Section13StepsFamilyTree
public import SymPlGH.Paper.Section13NumberedWires

/-!
# Maps with a numbering adjoined (Lemma 13.26)

Over an algebra with a unit (`RegAlgebra`), associative, with passages `c_Y : N ⊗ Y → Y ⊗ N` that
satisfy the product and the unit law, let `T : N ⊗ Y → N ⊗ Y'` and `T' : N ⊗ X → N ⊗ X'` commute
with both actions (`IsBimod`). The relative tensor product of `w ∈ N ⊗ Y` and `v ∈ N ⊗ X` is
`relTensorP A c_Y w v ∈ N ⊗ Y ⊗ X`.

* `bimTensor`: `T ⊗_N T' = (T ⊗ 1)(c_Y^{-1} ⊗ 1)(1 ⊗ T')(c_Y ⊗ 1)`;
* `bimTensor_relTensorP`, `eq_bimTensor`: `(T ⊗_N T')(w ⊗_N v) = T(w) ⊗_N T'(v)`, and it is the
  only map with this property;
* `bimTensor_isBimod`: it commutes with both actions;
* `bimTensor_comp`, `bimTensor_one`, `bimTensor_interchange`, `bimTensor_adjoint`: the identities of
  composition, unit and adjoint;
* `isBimod_unit_iff`: the maps of `N` to itself that commute with both actions are the
  multiplications by central elements;
* `bimTensor_one_kron`: `1 ⊗ (f ⊗ f') = (1 ⊗ f) ⊗_N (1 ⊗ f')`.
* `bimoduleMaps`: Lemma 13.26 as one statement; `fam_bimoduleMaps`: for a family of label wires.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsBimoduleMaps

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (A : RegAlgebra Λ ℂ)
variable {Y Y' Y'' X X' X'' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  [Fintype Y''] [DecidableEq Y''] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  [Fintype X''] [DecidableEq X'']

/-- A map `N ⊗ Y → N ⊗ Y'` that commutes with the left action and with the right actions through the
passages. -/
def IsBimod (PY : RefPassage Λ Y ℂ) (PY' : RefPassage Λ Y' ℂ) (T : Matrix (Λ × Y') (Λ × Y) ℂ) :
    Prop :=
  (∀ x, T * (leftMulR A x ⊗ₖ (1 : Matrix Y Y ℂ)) = (leftMulR A x ⊗ₖ (1 : Matrix Y' Y' ℂ)) * T) ∧
    ∀ z, T * passRightAct A PY z = passRightAct A PY' z * T

/-- `T ⊗ 1_X`. -/
def onFirstT (T : Matrix (Λ × Y') (Λ × Y) ℂ) (X : Type) [DecidableEq X] :
    Matrix (Λ × (Y' × X)) (Λ × (Y × X)) ℂ :=
  Matrix.of fun p q => T (p.1, p.2.1) (q.1, q.2.1) * if p.2.2 = q.2.2 then 1 else 0

/-- `(c_Y^{-1} ⊗ 1)(1_Y ⊗ T')(c_Y ⊗ 1)`. -/
def whiskerL (PY : RefPassage Λ Y ℂ) (T' : Matrix (Λ × X') (Λ × X) ℂ) :
    Matrix (Λ × (Y × X')) (Λ × (Y × X)) ℂ :=
  passFirstInv PY X' * onSecond Y T' * passFirst PY X

/-- **The product `T ⊗_N T'`** of two maps with a numbering adjoined. -/
def bimTensor (PY : RefPassage Λ Y ℂ) (T : Matrix (Λ × Y') (Λ × Y) ℂ)
    (T' : Matrix (Λ × X') (Λ × X) ℂ) : Matrix (Λ × (Y' × X')) (Λ × (Y × X)) ℂ :=
  onFirstT T X' * whiskerL PY T'

theorem passFirstInv_mul_passFirst (P : RefPassage Λ Y ℂ) :
    passFirstInv P X * passFirst P X = 1 := by
  ext ⟨u, y, w⟩ ⟨u₁, y₁, w₁⟩
  have h := congrFun (congrFun P.cinv_c (u, y)) (u₁, y₁)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq] at h
  simp only [passFirst, passFirstInv, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  by_cases hw : w = w₁
  · subst hw
    simp only [and_true, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← h]
  · simp [hw]

theorem onFirstT_mulVec (T : Matrix (Λ × Y') (Λ × Y) ℂ) (u : Λ × (Y × X) → ℂ) (p : Λ) (y' : Y')
    (x : X) : (onFirstT T X *ᵥ u) (p, (y', x)) = (T *ᵥ fun q => u (q.1, (q.2, x))) (p, y') := by
  simp only [Matrix.mulVec, dotProduct, onFirstT, Matrix.of_apply, Fintype.sum_prod_type, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The relative tensor product as a sum over the second factor. -/
theorem relTensorP_slice (PY : RefPassage Λ Y ℂ) (v : Λ × Y → ℂ) (v' : Λ × X → ℂ) (x : X) :
    (fun q : Λ × Y => relTensorP A PY v v' (q.1, (q.2, x))) =
      ∑ t, v' (t, x) • (passRightAct A PY (Pi.single t 1) *ᵥ v) := by
  funext q
  simp only [relTensorP, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- `(T ⊗ 1)(w ⊗_N v) = T(w) ⊗_N v` for `T` commuting with the right actions. -/
theorem onFirstT_relTensorP (PY : RefPassage Λ Y ℂ) (PY' : RefPassage Λ Y' ℂ)
    (T : Matrix (Λ × Y') (Λ × Y) ℂ) (hR : ∀ z, T * passRightAct A PY z = passRightAct A PY' z * T)
    (v : Λ × Y → ℂ) (v' : Λ × X → ℂ) :
    onFirstT T X *ᵥ relTensorP A PY v v' = relTensorP A PY' (T *ᵥ v) v' := by
  funext ⟨p, y', x⟩
  rw [onFirstT_mulVec, relTensorP_slice, Matrix.mulVec_sum]
  have e := congrFun (relTensorP_slice A PY' (T *ᵥ v) v' x) (p, y')
  simp only at e
  rw [e]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hR]

/-- `(c^{-1} ⊗ 1)(1 ⊗ T')(c ⊗ 1)(w ⊗_N v) = w ⊗_N T'(v)` for `T'` commuting with the left action. -/
theorem whiskerL_relTensorP (PY : RefPassage Λ Y ℂ) (T' : Matrix (Λ × X') (Λ × X) ℂ)
    (hL : ∀ x, T' * (leftMulR A x ⊗ₖ (1 : Matrix X X ℂ)) = (leftMulR A x ⊗ₖ (1 : Matrix X' X' ℂ)) * T')
    (v : Λ × Y → ℂ) (v' : Λ × X → ℂ) :
    whiskerL PY T' *ᵥ relTensorP A PY v v' = relTensorP A PY v (T' *ᵥ v') := by
  rw [relTensorP_eq, relTensorP_eq, whiskerL, Matrix.mulVec_mulVec,
    show passFirstInv PY X' * onSecond Y T' * passFirst PY X * passFirstInv PY X =
      passFirstInv PY X' * onSecond Y T' * (passFirst PY X * passFirstInv PY X) by
      simp only [Matrix.mul_assoc],
    passFirst_mul_inv, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  congr 1
  funext q
  rw [onSecond_mulVec]
  simp only [relSplit]
  rw [show (fun r => ∑ s, (PY.c *ᵥ v) (q.1, s) *
      ((leftMulR A (Pi.single s 1) ⊗ₖ (1 : Matrix X X ℂ)) *ᵥ v') r) =
      ∑ s, (PY.c *ᵥ v) (q.1, s) • ((leftMulR A (Pi.single s 1) ⊗ₖ (1 : Matrix X X ℂ)) *ᵥ v') from by
    funext r; simp [Finset.sum_apply]]
  rw [Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hL, ← Matrix.mulVec_mulVec]
  rfl

/-- **`(T ⊗_N T')(w ⊗_N v) = T(w) ⊗_N T'(v)`.** -/
theorem bimTensor_relTensorP (PY : RefPassage Λ Y ℂ) (PY' : RefPassage Λ Y' ℂ)
    (PX : RefPassage Λ X ℂ) (PX' : RefPassage Λ X' ℂ)
    (T : Matrix (Λ × Y') (Λ × Y) ℂ) (T' : Matrix (Λ × X') (Λ × X) ℂ) (hT : IsBimod A PY PY' T)
    (hT' : IsBimod A PX PX' T') (v : Λ × Y → ℂ) (v' : Λ × X → ℂ) :
    bimTensor PY T T' *ᵥ relTensorP A PY v v' = relTensorP A PY' (T *ᵥ v) (T' *ᵥ v') := by
  rw [bimTensor, ← Matrix.mulVec_mulVec, whiskerL_relTensorP A PY T' hT'.1,
    onFirstT_relTensorP A PY PY' T hT.2]

variable (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)

include hmu in
/-- The relative tensor products span: a map on `N ⊗ Y ⊗ X` is determined by its values on them. -/
theorem ext_relTensorP {Z : Type} (PY : RefPassage Λ Y ℂ) (M M' : Matrix Z (Λ × (Y × X)) ℂ)
    (h : ∀ v v', M *ᵥ relTensorP A PY v v' = M' *ᵥ relTensorP A PY v v') : M = M' := by
  have key : ∀ (y : Y) (s : Λ) (x : X),
      relTensorP A PY (PY.cinv *ᵥ Pi.single (y, s) 1)
          (fun r : Λ × X => A.unit r.1 * if r.2 = x then 1 else 0) =
        passFirstInv PY X *ᵥ Pi.single (y, (s, x)) 1 := by
    intro y s x
    rw [relTensorP_eq]
    congr 1
    funext ⟨y₀, s₀, x₀⟩
    simp only [relSplit, Matrix.mulVec_mulVec, PY.c_cinv, Matrix.one_mulVec, kron_one_right_mulVec,
      leftMulR_single_apply]
    have hl : ∑ c, A.mul s₀ (s, c) * (A.unit c * if x₀ = x then 1 else 0) =
        if s₀ = s ∧ x₀ = x then 1 else 0 := by
      have := hmu s₀ s
      by_cases hx : x₀ = x
      · simp only [hx, if_true, mul_one, and_true]
        rw [← this]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      · simp [hx]
    have hl2 : ∀ s₁, ∑ c, A.mul s₁ (s, c) * A.unit c = if s₁ = s then 1 else 0 := by
      intro s₁
      rw [← hmu s₁ s]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [Pi.single_apply, Prod.mk.injEq]
    by_cases hy : y₀ = y
    · subst hy
      simp only [true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      by_cases hs : s₀ = s <;> by_cases hx : x₀ = x <;> simp [hs, hx, hl2]
    · simp [hy]
  have h2 : M * passFirstInv PY X = M' * passFirstInv PY X := by
    ext z ⟨y, s, x⟩
    have e := congrFun (h (PY.cinv *ᵥ Pi.single (y, s) 1)
      (fun r : Λ × X => A.unit r.1 * if r.2 = x then 1 else 0)) z
    rw [key, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at e
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using e
  calc M = M * (passFirstInv PY X * passFirst PY X) := by
        rw [passFirstInv_mul_passFirst, Matrix.mul_one]
    _ = M' * (passFirstInv PY X * passFirst PY X) := by rw [← Matrix.mul_assoc, h2, Matrix.mul_assoc]
    _ = M' := by rw [passFirstInv_mul_passFirst, Matrix.mul_one]

include hmu in
/-- **`T ⊗_N T'` is the only map with `(T ⊗_N T')(w ⊗_N v) = T(w) ⊗_N T'(v)`.** -/
theorem eq_bimTensor (PY : RefPassage Λ Y ℂ) (PY' : RefPassage Λ Y' ℂ)
    (PX : RefPassage Λ X ℂ) (PX' : RefPassage Λ X' ℂ)
    (T : Matrix (Λ × Y') (Λ × Y) ℂ) (T' : Matrix (Λ × X') (Λ × X) ℂ) (hT : IsBimod A PY PY' T)
    (hT' : IsBimod A PX PX' T') (S : Matrix (Λ × (Y' × X')) (Λ × (Y × X)) ℂ)
    (hS : ∀ v v', S *ᵥ relTensorP A PY v v' = relTensorP A PY' (T *ᵥ v) (T' *ᵥ v')) :
    S = bimTensor PY T T' :=
  ext_relTensorP A hmu PY S _ fun v v' => by
    rw [hS, bimTensor_relTensorP A PY PY' PX PX' T T' hT hT']

variable (hA : A.Assoc)

include hA in
/-- Left multiplication acts on the first factor of a relative tensor product. -/
theorem left_relTensorP (PY : RefPassage Λ Y ℂ) (hPY : PY.PassLeft A) (x : Λ → ℂ)
    (v : Λ × Y → ℂ) (v' : Λ × X → ℂ) :
    (leftMulR A x ⊗ₖ (1 : Matrix (Y × X) (Y × X) ℂ)) *ᵥ relTensorP A PY v v' =
      relTensorP A PY ((leftMulR A x ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ v) v' := by
  funext ⟨p, y, w⟩
  rw [kron_one_right_mulVec]
  simp only [relTensorP]
  have e : ∀ t, passRightAct A PY (Pi.single t 1) *ᵥ ((leftMulR A x ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ v) =
      (leftMulR A x ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ (passRightAct A PY (Pi.single t 1) *ᵥ v) := fun t => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, leftMul_comm_rightAct A hA PY hPY x]
  simp only [e, kron_one_right_mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

include hmu hA in
/-- **`T ⊗_N T'` commutes with both actions.** -/
theorem bimTensor_isBimod (PY : RefPassage Λ Y ℂ) (PY' : RefPassage Λ Y' ℂ)
    (PX : RefPassage Λ X ℂ) (PX' : RefPassage Λ X' ℂ) (hPY : PY.PassLeft A) (hPY' : PY'.PassLeft A)
    (hPX : PX.PassLeft A) (hPX' : PX'.PassLeft A)
    (T : Matrix (Λ × Y') (Λ × Y) ℂ) (T' : Matrix (Λ × X') (Λ × X) ℂ) (hT : IsBimod A PY PY' T)
    (hT' : IsBimod A PX PX' T') :
    IsBimod A (PY.cable PX) (PY'.cable PX') (bimTensor PY T T') := by
  refine ⟨fun x => ext_relTensorP A hmu PY _ _ fun v v' => ?_,
    fun z => ext_relTensorP A hmu PY _ _ fun v v' => ?_⟩
  · rw [← Matrix.mulVec_mulVec, left_relTensorP A hA PY hPY, bimTensor_relTensorP A PY PY' PX PX' T T' hT hT',
      ← Matrix.mulVec_mulVec, bimTensor_relTensorP A PY PY' PX PX' T T' hT hT', left_relTensorP A hA PY' hPY',
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hT.1]
  · rw [← Matrix.mulVec_mulVec, passRightAct_cable_relTensorP A hA PY PX hPX,
      bimTensor_relTensorP A PY PY' PX PX' T T' hT hT', ← Matrix.mulVec_mulVec,
      bimTensor_relTensorP A PY PY' PX PX' T T' hT hT', passRightAct_cable_relTensorP A hA PY' PX' hPX',
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hT'.2]

/-! ### The identities -/

theorem isBimod_one (PY : RefPassage Λ Y ℂ) : IsBimod A PY PY (1 : Matrix (Λ × Y) (Λ × Y) ℂ) :=
  ⟨fun _ => by rw [Matrix.one_mul, Matrix.mul_one], fun _ => by rw [Matrix.one_mul, Matrix.mul_one]⟩

theorem isBimod_mul (PY : RefPassage Λ Y ℂ) (PY' : RefPassage Λ Y' ℂ) (PY'' : RefPassage Λ Y'' ℂ)
    (S : Matrix (Λ × Y'') (Λ × Y') ℂ) (T : Matrix (Λ × Y') (Λ × Y) ℂ) (hS : IsBimod A PY' PY'' S)
    (hT : IsBimod A PY PY' T) : IsBimod A PY PY'' (S * T) :=
  ⟨fun x => by rw [Matrix.mul_assoc, hT.1, ← Matrix.mul_assoc, hS.1, Matrix.mul_assoc],
   fun z => by rw [Matrix.mul_assoc, hT.2, ← Matrix.mul_assoc, hS.2, Matrix.mul_assoc]⟩

include hmu in
/-- **Composition**: `(S T) ⊗_N (S' T') = (S ⊗_N S')(T ⊗_N T')`. -/
theorem bimTensor_comp (PY : RefPassage Λ Y ℂ) (PY' : RefPassage Λ Y' ℂ) (PY'' : RefPassage Λ Y'' ℂ)
    (PX : RefPassage Λ X ℂ) (PX' : RefPassage Λ X' ℂ) (PX'' : RefPassage Λ X'' ℂ)
    (S : Matrix (Λ × Y'') (Λ × Y') ℂ) (T : Matrix (Λ × Y') (Λ × Y) ℂ)
    (S' : Matrix (Λ × X'') (Λ × X') ℂ) (T' : Matrix (Λ × X') (Λ × X) ℂ)
    (hS : IsBimod A PY' PY'' S) (hT : IsBimod A PY PY' T) (hS' : IsBimod A PX' PX'' S')
    (hT' : IsBimod A PX PX' T') :
    bimTensor PY (S * T) (S' * T') = bimTensor PY' S S' * bimTensor PY T T' := by
  refine (eq_bimTensor A hmu PY PY'' PX PX'' (S * T) (S' * T') (isBimod_mul A PY PY' PY'' S T hS hT)
    (isBimod_mul A PX PX' PX'' S' T' hS' hT') _ fun v v' => ?_).symm
  rw [← Matrix.mulVec_mulVec, bimTensor_relTensorP A PY PY' PX PX' T T' hT hT',
    bimTensor_relTensorP A PY' PY'' PX' PX'' S S' hS hS', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

include hmu in
/-- **Unit**: `1 ⊗_N 1 = 1`. -/
theorem bimTensor_one (PY : RefPassage Λ Y ℂ) (PX : RefPassage Λ X ℂ) :
    bimTensor PY (1 : Matrix (Λ × Y) (Λ × Y) ℂ) (1 : Matrix (Λ × X) (Λ × X) ℂ) = 1 :=
  (eq_bimTensor A hmu PY PY PX PX 1 1 (isBimod_one A PY) (isBimod_one A PX) 1
    fun v v' => by simp only [Matrix.one_mulVec]).symm

include hmu in
/-- **Interchange**: `T ⊗_N T' = (c_{Y'}^{-1} ⊗ 1)(1 ⊗ T')(c_{Y'} ⊗ 1)(T ⊗ 1)`. -/
theorem bimTensor_interchange (PY : RefPassage Λ Y ℂ) (PY' : RefPassage Λ Y' ℂ)
    (PX : RefPassage Λ X ℂ) (PX' : RefPassage Λ X' ℂ)
    (T : Matrix (Λ × Y') (Λ × Y) ℂ) (T' : Matrix (Λ × X') (Λ × X) ℂ) (hT : IsBimod A PY PY' T)
    (hT' : IsBimod A PX PX' T') :
    bimTensor PY T T' = whiskerL PY' T' * onFirstT T X :=
  (eq_bimTensor A hmu PY PY' PX PX' T T' hT hT' _ fun v v' => by
    rw [← Matrix.mulVec_mulVec, onFirstT_relTensorP A PY PY' T hT.2,
      whiskerL_relTensorP A PY' T' hT'.1]).symm

theorem passFirst_conjTranspose (P : RefPassage Λ Y ℂ) (hu : P.cinv = P.cᴴ) :
    (passFirst P X)ᴴ = passFirstInv P X := by
  ext ⟨u, y, w⟩ ⟨y₁, s, w₁⟩
  simp only [passFirst, passFirstInv, Matrix.conjTranspose_apply, Matrix.of_apply, hu, star_mul',
    apply_ite star, star_one, star_zero, @eq_comm _ w₁ w]

theorem passFirstInv_conjTranspose (P : RefPassage Λ Y ℂ) (hu : P.cinv = P.cᴴ) :
    (passFirstInv P X)ᴴ = passFirst P X := by
  rw [← passFirst_conjTranspose P hu, Matrix.conjTranspose_conjTranspose]

theorem onSecond_conjTranspose {B C : Type} (S : Matrix (Λ × B) (Λ × C) ℂ) :
    (onSecond Y S)ᴴ = onSecond Y Sᴴ := by
  ext ⟨y, p⟩ ⟨y₁, q⟩
  simp only [onSecond, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_zero,
    @eq_comm _ y₁ y]

theorem onFirstT_conjTranspose (T : Matrix (Λ × Y') (Λ × Y) ℂ) :
    (onFirstT T X)ᴴ = onFirstT Tᴴ X := by
  ext ⟨p, y, x⟩ ⟨q, y', x'⟩
  simp only [onFirstT, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', apply_ite star,
    star_one, star_zero, @eq_comm _ x' x]

include hmu in
/-- **Adjoint**: for unitary passages, `(T ⊗_N T')^* = T^* ⊗_N T'^*` when the adjoints commute with
both actions as well. -/
theorem bimTensor_adjoint (PY : RefPassage Λ Y ℂ) (PY' : RefPassage Λ Y' ℂ)
    (PX : RefPassage Λ X ℂ) (PX' : RefPassage Λ X' ℂ) (huY : PY.cinv = PY.cᴴ)
    (T : Matrix (Λ × Y') (Λ × Y) ℂ) (T' : Matrix (Λ × X') (Λ × X) ℂ)
    (hTa : IsBimod A PY' PY Tᴴ) (hT'a : IsBimod A PX' PX T'ᴴ) :
    (bimTensor PY T T')ᴴ = bimTensor PY' Tᴴ T'ᴴ := by
  rw [bimTensor_interchange A hmu PY' PY PX' PX Tᴴ T'ᴴ hTa hT'a, bimTensor, whiskerL,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    passFirst_conjTranspose PY huY, passFirstInv_conjTranspose PY huY, onSecond_conjTranspose,
    onFirstT_conjTranspose, whiskerL]
  simp only [Matrix.mul_assoc]

/-- **The adjoint of a map commuting with both actions commutes with both actions**, when the
passages are unitary and the left and right multiplications are closed under the adjoint. -/
theorem isBimod_conjTranspose (PY : RefPassage Λ Y ℂ) (PY' : RefPassage Λ Y' ℂ)
    (huY : PY.cinv = PY.cᴴ) (huY' : PY'.cinv = PY'.cᴴ)
    (starL : ∀ x, ∃ x', (leftMulR A x')ᴴ = leftMulR A x)
    (starR : ∀ z, ∃ z', (rightMulR A z')ᴴ = rightMulR A z)
    (T : Matrix (Λ × Y') (Λ × Y) ℂ) (hT : IsBimod A PY PY' T) : IsBimod A PY' PY Tᴴ := by
  have rhoStar : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (P : RefPassage Λ Z ℂ), P.cinv = P.cᴴ →
      ∀ z', (passRightAct A P z')ᴴ = P.cinv * ((1 : Matrix Z Z ℂ) ⊗ₖ (rightMulR A z')ᴴ) * P.c := by
    intro Z _ _ P hu z'
    rw [passRightAct, hu, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    simp only [Matrix.mul_assoc]
  refine ⟨fun x => ?_, fun z => ?_⟩
  · obtain ⟨x', hx'⟩ := starL x
    have h := congrArg Matrix.conjTranspose (hT.1 x')
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_one, hx'] at h
    exact h.symm
  · obtain ⟨z', hz'⟩ := starR z
    have h := congrArg Matrix.conjTranspose (hT.2 z')
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, rhoStar PY huY z', rhoStar PY' huY' z',
      hz'] at h
    rw [passRightAct, passRightAct]
    exact h.symm

/-! ### Maps of `N` to itself -/

theorem passRightAct_trivial (z : Λ → ℂ) :
    passRightAct A (RefPassage.trivial Λ ℂ) z = rightMulR A z ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  ext ⟨a, _⟩ ⟨b, _⟩
  simp [passRightAct, RefPassage.trivial, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]

include hA in
theorem leftMulR_mul_rightMulR (x z : Λ → ℂ) :
    leftMulR A x * rightMulR A z = rightMulR A z * leftMulR A x :=
  (SymPlGH.Paper.NumberedWires.rightMulM_leftMulM_of_assoc A.mul hA x z).symm

theorem rightMulR_mulVec_eq (w c : Λ → ℂ) : rightMulR A w *ᵥ c = leftMulR A c *ᵥ w := by
  funext i
  simp only [Matrix.mulVec, dotProduct, rightMulR, leftMulR, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem eq_of_mulVec_single {M N : Matrix Λ Λ ℂ} (h : ∀ b, M *ᵥ Pi.single b 1 = N *ᵥ Pi.single b 1) :
    M = N := by
  ext a b
  have := congrFun (h b) a
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

include hmu hA in
/-- **The maps of `N` to itself that commute with both actions are the multiplications by the
elements of the centre.** -/
theorem isBimod_unit_iff (T : Matrix (Λ × Unit) (Λ × Unit) ℂ) :
    IsBimod A (RefPassage.trivial Λ ℂ) (RefPassage.trivial Λ ℂ) T ↔
      ∃ c : Λ → ℂ, leftMulR A c = rightMulR A c ∧ T = leftMulR A c ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  have Lu : ∀ x, leftMulR A x *ᵥ A.unit = x := by
    intro x; funext i
    simp only [Matrix.mulVec, dotProduct, leftMulR, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have := hmu i
    calc ∑ a, ∑ b, A.mul i (a, b) * x a * A.unit b = ∑ a, x a * ∑ b, A.unit b * A.mul i (a, b) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = x i := by simp [hmu]
  have Ru : ∀ z, rightMulR A z *ᵥ A.unit = z := by
    intro z; funext i
    simp only [Matrix.mulVec, dotProduct, rightMulR, Matrix.of_apply, Finset.sum_mul]
    calc ∑ a, ∑ b, A.mul i (a, b) * z b * A.unit a = ∑ b, z b * ∑ a, A.unit a * A.mul i (a, b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = z i := by simp [A.unit_mul]
  -- `T` as a matrix on `N`
  set M : Matrix Λ Λ ℂ := Matrix.of fun a b => T (a, ()) (b, ())
  have hT : T = M ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
    ext ⟨a, _⟩ ⟨b, _⟩; simp [M]
  constructor
  · rintro ⟨hl, hr⟩
    rw [hT] at hl hr
    have hl' : ∀ x, M * leftMulR A x = leftMulR A x * M := by
      intro x
      have := hl x
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul] at this
      ext a b; simpa using congrFun (congrFun this (a, ())) (b, ())
    have hr' : ∀ z, M * rightMulR A z = rightMulR A z * M := by
      intro z
      have := hr z
      rw [passRightAct_trivial, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul] at this
      ext a b; simpa using congrFun (congrFun this (a, ())) (b, ())
    set c := M *ᵥ A.unit
    have eqL : M = leftMulR A c := eq_of_mulVec_single fun b => by
      calc M *ᵥ Pi.single b 1 = M *ᵥ (rightMulR A (Pi.single b 1) *ᵥ A.unit) := by rw [Ru]
        _ = rightMulR A (Pi.single b 1) *ᵥ (M *ᵥ A.unit) := by
            rw [Matrix.mulVec_mulVec, hr', ← Matrix.mulVec_mulVec]
        _ = _ := rightMulR_mulVec_eq A _ _
    have eqR : M = rightMulR A c := eq_of_mulVec_single fun b => by
      calc M *ᵥ Pi.single b 1 = M *ᵥ (leftMulR A (Pi.single b 1) *ᵥ A.unit) := by rw [Lu]
        _ = leftMulR A (Pi.single b 1) *ᵥ (M *ᵥ A.unit) := by
            rw [Matrix.mulVec_mulVec, hl', ← Matrix.mulVec_mulVec]
        _ = _ := (rightMulR_mulVec_eq A _ _).symm
    exact ⟨c, eqL.symm.trans eqR, by rw [hT, eqL]⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun x => ?_, fun z => ?_⟩
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      congr 1
      conv_lhs => rw [hc]
      conv_rhs => rw [hc]
      exact (leftMulR_mul_rightMulR A hA x c).symm
    · rw [passRightAct_trivial, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        leftMulR_mul_rightMulR A hA]

/-! ### `1 ⊗ (f ⊗ f') = (1 ⊗ f) ⊗_N (1 ⊗ f')` -/

/-- **`1 ⊗ (f ⊗ f') = (1 ⊗ f) ⊗_N (1 ⊗ f')`**, for all maps `f : Y → Y'` and `f' : X → X'`. -/
theorem bimTensor_one_kron (PY : RefPassage Λ Y ℂ) (f : Matrix Y' Y ℂ) (f' : Matrix X' X ℂ) :
    bimTensor PY ((1 : Matrix Λ Λ ℂ) ⊗ₖ f) ((1 : Matrix Λ Λ ℂ) ⊗ₖ f') =
      (1 : Matrix Λ Λ ℂ) ⊗ₖ (f ⊗ₖ f') := by
  have hc : onSecond Y ((1 : Matrix Λ Λ ℂ) ⊗ₖ f') * passFirst PY X =
      passFirst PY X' * ((1 : Matrix Λ Λ ℂ) ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ f')) := by
    ext ⟨y, s, x'⟩ ⟨q, y₀, x⟩
    simp only [passFirst, onSecond, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const_zero, Finset.sum_ite_irrel]
    ring
  have hw : whiskerL PY ((1 : Matrix Λ Λ ℂ) ⊗ₖ f') =
      (1 : Matrix Λ Λ ℂ) ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ f') := by
    rw [whiskerL, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, passFirstInv_mul_passFirst, Matrix.one_mul]
  rw [bimTensor, hw]
  ext ⟨p, y', x'⟩ ⟨q, y, x⟩
  simp only [onFirstT, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const_zero, Finset.sum_ite_irrel]

/-! ### Associativity -/

/-- The relative tensor product with a fixed first factor, as a matrix. -/
def relMat (PY : RefPassage Λ Y ℂ) (v : Λ × Y → ℂ) (Q : Type) [DecidableEq Q] :
    Matrix (Λ × (Y × Q)) (Λ × Q) ℂ :=
  Matrix.of fun p r => (passRightAct A PY (Pi.single r.1 1) *ᵥ v) (p.1, p.2.1) *
    if p.2.2 = r.2 then 1 else 0

theorem relMat_mulVec {Q : Type} [Fintype Q] [DecidableEq Q] (PY : RefPassage Λ Y ℂ)
    (v : Λ × Y → ℂ) (w : Λ × Q → ℂ) : relMat A PY v Q *ᵥ w = relTensorP A PY v w := by
  funext ⟨p, y, q⟩
  simp only [relMat, relTensorP, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

include hmu in
/-- Iterated relative tensor products span `N ⊗ Y ⊗ X ⊗ W`. -/
theorem ext_relTensorP₂ {Z W : Type} [Fintype W] [DecidableEq W] (PY : RefPassage Λ Y ℂ)
    (PX : RefPassage Λ X ℂ) (M M' : Matrix Z (Λ × (Y × (X × W))) ℂ)
    (h : ∀ v v' v'', M *ᵥ relTensorP A PY v (relTensorP A PX v' v'') =
      M' *ᵥ relTensorP A PY v (relTensorP A PX v' v'')) : M = M' := by
  refine ext_relTensorP A hmu PY M M' fun v w => ?_
  have e : M * relMat A PY v (X × W) = M' * relMat A PY v (X × W) :=
    ext_relTensorP A hmu PX _ _ fun v' v'' => by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, relMat_mulVec, h]
  rw [← relMat_mulVec A PY v w, Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec]

/-- The reassociation of the indices `N × (Y × (X × W))` to `N × ((Y × X) × W)`. -/
abbrev reassoc (Y X W : Type) : Λ × (Y × (X × W)) ≃ Λ × ((Y × X) × W) :=
  Equiv.prodCongr (Equiv.refl Λ) (Equiv.prodAssoc Y X W).symm

include hmu hA in
/-- **Associativity**: `(T ⊗_N T') ⊗_N T'' = T ⊗_N (T' ⊗_N T'')` across the reassociation of the
indices. -/
theorem bimTensor_assoc (PY : RefPassage Λ Y ℂ) (PY' : RefPassage Λ Y' ℂ)
    (PX : RefPassage Λ X ℂ) (PX' : RefPassage Λ X' ℂ)
    (PW : RefPassage Λ X'' ℂ) (PW' : RefPassage Λ Y'' ℂ)
    (hPY : PY.PassLeft A) (hPY' : PY'.PassLeft A) (hPX : PX.PassLeft A) (hPX' : PX'.PassLeft A)
    (hPW : PW.PassLeft A) (hPW' : PW'.PassLeft A)
    (T : Matrix (Λ × Y') (Λ × Y) ℂ) (T' : Matrix (Λ × X') (Λ × X) ℂ)
    (T'' : Matrix (Λ × Y'') (Λ × X'') ℂ) (hT : IsBimod A PY PY' T) (hT' : IsBimod A PX PX' T')
    (hT'' : IsBimod A PW PW' T'') :
    (bimTensor (PY.cable PX) (bimTensor PY T T') T'').submatrix (reassoc Y' X' Y'')
        (reassoc Y X X'') =
      bimTensor PY T (bimTensor PX T' T'') := by
  have h12 := bimTensor_isBimod A hmu hA PY PY' PX PX' hPY hPY' hPX hPX' T T' hT hT'
  have h23 := bimTensor_isBimod A hmu hA PX PX' PW PW' hPX hPX' hPW hPW' T' T'' hT' hT''
  refine ext_relTensorP₂ A hmu PY PX _ _ fun v v' v'' => ?_
  have a1 : (relTensorP A PY v (relTensorP A PX v' v'')) ∘ (reassoc Y X X'').symm =
      relTensorP A (PY.cable PX) (relTensorP A PY v v') v'' := by
    funext ⟨p, ⟨y, x⟩, w⟩
    exact (relTensorP_assoc A hA PY PX hPX v v' v'' p y x w).symm
  rw [Matrix.submatrix_mulVec_equiv, a1,
    bimTensor_relTensorP A (PY.cable PX) (PY'.cable PX') PW PW' _ _ h12 hT'',
    bimTensor_relTensorP A PY PY' PX PX' T T' hT hT',
    bimTensor_relTensorP A PY PY' (PX.cable PW) (PX'.cable PW') T _ hT h23,
    bimTensor_relTensorP A PX PX' PW PW' T' T'' hT' hT'']
  funext ⟨p, y, x, w⟩
  exact relTensorP_assoc A hA PY' PX' hPX' (T *ᵥ v) (T' *ᵥ v') (T'' *ᵥ v'') p y x w

/-! ### Adjoints of multiplications -/

include hmu in
theorem leftMulR_mulVec_unit (x : Λ → ℂ) : leftMulR A x *ᵥ A.unit = x := by
  funext i
  simp only [Matrix.mulVec, dotProduct, leftMulR, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ a, ∑ b, A.mul i (a, b) * x a * A.unit b = ∑ a, x a * ∑ b, A.unit b * A.mul i (a, b) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = x i := by simp [hmu]

/-- A map that commutes with the right product is a left multiplication. -/
theorem eq_leftMulR_of_intertwines (T : Matrix Λ Λ ℂ)
    (h : T * A.mul = A.mul * (T ⊗ₖ (1 : Matrix Λ Λ ℂ))) : T = leftMulR A (T *ᵥ A.unit) := by
  ext i b
  have l : ∑ a, A.unit a * (T * A.mul) i (a, b) = T i b := by
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ j, ∑ a, A.unit a * (T i j * A.mul j (a, b))
        = ∑ j, T i j * ∑ a, A.unit a * A.mul j (a, b) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = T i b := by simp [A.unit_mul]
  have r : ∑ a, A.unit a * (A.mul * (T ⊗ₖ (1 : Matrix Λ Λ ℂ))) i (a, b) =
      leftMulR A (T *ᵥ A.unit) i b := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, leftMulR, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← l, ← r, h]

include hA in
/-- Left multiplications commute with the right product. -/
theorem leftMulR_intertwines (x : Λ → ℂ) :
    leftMulR A x * A.mul = A.mul * (leftMulR A x ⊗ₖ (1 : Matrix Λ Λ ℂ)) := by
  ext i ⟨a, b⟩
  have L : (leftMulR A x * A.mul) i (a, b) = ∑ c, x c * ∑ j, A.mul i (c, j) * A.mul j (a, b) := by
    simp only [Matrix.mul_apply, leftMulR, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have R : (A.mul * (leftMulR A x ⊗ₖ (1 : Matrix Λ Λ ℂ))) i (a, b) =
      ∑ c, x c * ∑ t, A.mul i (t, b) * A.mul t (c, a) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, leftMulR, Matrix.of_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [L, R]
  exact Finset.sum_congr rfl fun c _ => by rw [hA i c a b]

include hmu in
/-- A map that commutes with all left multiplications is a right multiplication. -/
theorem eq_rightMulR_of_comm (T : Matrix Λ Λ ℂ) (hT : ∀ x, T * leftMulR A x = leftMulR A x * T) :
    T = rightMulR A (T *ᵥ A.unit) :=
  eq_of_mulVec_single fun b => by
    calc T *ᵥ Pi.single b 1 = T *ᵥ (leftMulR A (Pi.single b 1) *ᵥ A.unit) := by
          rw [leftMulR_mulVec_unit A hmu]
      _ = leftMulR A (Pi.single b 1) *ᵥ (T *ᵥ A.unit) := by
          rw [Matrix.mulVec_mulVec, hT, ← Matrix.mulVec_mulVec]
      _ = _ := (rightMulR_mulVec_eq A _ _).symm

include hmu hA in
/-- If the left multiplications are closed under the adjoint, so are the right ones. -/
theorem starR_of_starL (starL : ∀ x, ∃ x', (leftMulR A x')ᴴ = leftMulR A x) :
    ∀ z, ∃ z', (rightMulR A z')ᴴ = rightMulR A z := by
  intro z
  have hc : ∀ x, (rightMulR A z)ᴴ * leftMulR A x = leftMulR A x * (rightMulR A z)ᴴ := by
    intro x
    obtain ⟨x', hx'⟩ := starL x
    rw [← hx', ← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, leftMulR_mul_rightMulR A hA]
  refine ⟨(rightMulR A z)ᴴ *ᵥ A.unit, ?_⟩
  rw [← eq_rightMulR_of_comm A hmu _ hc, Matrix.conjTranspose_conjTranspose]

/-! ### Lemma 13.26 -/

include hmu hA in
/-- **Lemma 13.26 (maps with a numbering adjoined).** Let the passages be unitary and satisfy the
product law, and let the left multiplications be closed under the adjoint. For maps `T`, `T'` that
commute with both actions:
(a) there is one map `T ⊗_N T'` with `(T ⊗_N T')(w ⊗_N v) = T(w) ⊗_N T'(v)`;
(b) it commutes with both actions;
(c) the identities of matrices hold: `(S T) ⊗_N (S' T') = (S ⊗_N S')(T ⊗_N T')`, `1 ⊗_N 1 = 1`,
`(T ⊗_N T') ⊗_N T'' = T ⊗_N (T' ⊗_N T'')`, and `(T ⊗_N T')^* = T^* ⊗_N T'^*`, the adjoints of maps
commuting with both actions commuting with both actions;
(d) the maps of `N` to itself that commute with both actions are the multiplications by the elements
of the centre;
(e) `1 ⊗ (f ⊗ f') = (1 ⊗ f) ⊗_N (1 ⊗ f')`. -/
theorem bimoduleMaps_core (PY : RefPassage Λ Y ℂ) (PY' : RefPassage Λ Y' ℂ) (PY'' : RefPassage Λ Y'' ℂ)
    (PX : RefPassage Λ X ℂ) (PX' : RefPassage Λ X' ℂ) (PX'' : RefPassage Λ X'' ℂ)
    (hPY : PY.PassLeft A) (hPY' : PY'.PassLeft A) (hPY'' : PY''.PassLeft A)
    (hPX : PX.PassLeft A) (hPX' : PX'.PassLeft A) (hPX'' : PX''.PassLeft A)
    (huY : PY.cinv = PY.cᴴ) (huY' : PY'.cinv = PY'.cᴴ) (huX : PX.cinv = PX.cᴴ)
    (huX' : PX'.cinv = PX'.cᴴ)
    (starL : ∀ x, ∃ x', (leftMulR A x')ᴴ = leftMulR A x)
    (T : Matrix (Λ × Y') (Λ × Y) ℂ) (T' : Matrix (Λ × X') (Λ × X) ℂ)
    (hT : IsBimod A PY PY' T) (hT' : IsBimod A PX PX' T') :
    -- (a)
    (∃! S : Matrix (Λ × (Y' × X')) (Λ × (Y × X)) ℂ,
      ∀ v v', S *ᵥ relTensorP A PY v v' = relTensorP A PY' (T *ᵥ v) (T' *ᵥ v')) ∧
    -- (b)
    IsBimod A (PY.cable PX) (PY'.cable PX') (bimTensor PY T T') ∧
    -- (c)
    (∀ (S : Matrix (Λ × Y'') (Λ × Y') ℂ) (S' : Matrix (Λ × X'') (Λ × X') ℂ),
      IsBimod A PY' PY'' S → IsBimod A PX' PX'' S' →
        bimTensor PY (S * T) (S' * T') = bimTensor PY' S S' * bimTensor PY T T') ∧
    bimTensor PY (1 : Matrix (Λ × Y) (Λ × Y) ℂ) (1 : Matrix (Λ × X) (Λ × X) ℂ) = 1 ∧
    (∀ (T'' : Matrix (Λ × Y'') (Λ × X'') ℂ), IsBimod A PX'' PY'' T'' →
      (bimTensor (PY.cable PX) (bimTensor PY T T') T'').submatrix (reassoc Y' X' Y'')
          (reassoc Y X X'') = bimTensor PY T (bimTensor PX T' T'')) ∧
    IsBimod A PY' PY Tᴴ ∧ IsBimod A PX' PX T'ᴴ ∧
    (bimTensor PY T T')ᴴ = bimTensor PY' Tᴴ T'ᴴ ∧
    -- (d)
    (∀ T₀ : Matrix (Λ × Unit) (Λ × Unit) ℂ,
      IsBimod A (RefPassage.trivial Λ ℂ) (RefPassage.trivial Λ ℂ) T₀ ↔
        ∃ c : Λ → ℂ, leftMulR A c = rightMulR A c ∧ T₀ = leftMulR A c ⊗ₖ (1 : Matrix Unit Unit ℂ)) ∧
    -- (e)
    (∀ (f : Matrix Y' Y ℂ) (f' : Matrix X' X ℂ),
      bimTensor PY ((1 : Matrix Λ Λ ℂ) ⊗ₖ f) ((1 : Matrix Λ Λ ℂ) ⊗ₖ f') =
        (1 : Matrix Λ Λ ℂ) ⊗ₖ (f ⊗ₖ f')) := by
  have starR := starR_of_starL A hmu hA starL
  have hTa := isBimod_conjTranspose A PY PY' huY huY' starL starR T hT
  have hT'a := isBimod_conjTranspose A PX PX' huX huX' starL starR T' hT'
  refine ⟨⟨bimTensor PY T T', bimTensor_relTensorP A PY PY' PX PX' T T' hT hT',
      fun S hS => eq_bimTensor A hmu PY PY' PX PX' T T' hT hT' S hS⟩,
    bimTensor_isBimod A hmu hA PY PY' PX PX' hPY hPY' hPX hPX' T T' hT hT',
    fun S S' hS hS' => bimTensor_comp A hmu PY PY' PY'' PX PX' PX'' S T S' T' hS hT hS' hT',
    bimTensor_one A hmu PY PX,
    fun T'' hT'' => bimTensor_assoc A hmu hA PY PY' PX PX' PX'' PY'' hPY hPY' hPX hPX' hPX'' hPY''
      T T' T'' hT hT' hT'',
    hTa, hT'a, bimTensor_adjoint A hmu PY PY' PX PX' huY T T' hTa hT'a,
    isBimod_unit_iff A hmu hA, bimTensor_one_kron PY⟩


/-! ### For a family of label wires -/

section Family

open SymPlGH.Paper.StepsFamilyTree SymPlGH.Evaluation.Frames

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- The left multiplications of the algebra of numberings of a family are closed under the adjoint. -/
theorem fam_starL : ∀ x, ∃ x', (leftMulR (famRegAlg R) x')ᴴ = leftMulR (famRegAlg R) x := by
  intro x
  have hx : leftMulR (famRegAlg R) x ∈
      SymPlGH.Evaluation.Odd.Fine.regularAlg (F.compMulOf sort R.ι) R.specialDaggerFrobenius :=
    leftMulR_intertwines (famRegAlg R) (famRegAlg_assoc R) x
  have hs : (leftMulR (famRegAlg R) x)ᴴ * (famRegAlg R).mul =
      (famRegAlg R).mul * ((leftMulR (famRegAlg R) x)ᴴ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) :=
    star_mem hx
  refine ⟨(leftMulR (famRegAlg R) x)ᴴ *ᵥ (famRegAlg R).unit, ?_⟩
  rw [← eq_leftMulR_of_intertwines (famRegAlg R) _ hs, Matrix.conjTranspose_conjTranspose]

theorem fam_passLeft {Z : Type} [Fintype Z] [DecidableEq Z] (P : F.Carrier Z) :
    (famRefPass R P).PassLeft (famRegAlg R) :=
  passLeft_of_passMul (famRegAlg R) (famRefPass R P) (famRefPass_productLaw R P)

/-- **Lemma 13.26 for a family of label wires** (Lemma 13.28(f)): maps with a numbering of the family
adjoined, between carriers of the family, have the product `⊗_N` with clauses (a)–(e) of
`bimoduleMaps`. -/
theorem fam_bimoduleMaps (P : F.Carrier Y) (P' : F.Carrier Y') (P'' : F.Carrier Y'')
    (Q : F.Carrier X) (Q' : F.Carrier X') (Q'' : F.Carrier X'')
    (T : Matrix (Fin k × Y') (Fin k × Y) ℂ) (T' : Matrix (Fin k × X') (Fin k × X) ℂ)
    (hT : IsBimod (famRegAlg R) (famRefPass R P) (famRefPass R P') T)
    (hT' : IsBimod (famRegAlg R) (famRefPass R Q) (famRefPass R Q') T') :
    -- (a)
    (∃! S : Matrix (Fin k × (Y' × X')) (Fin k × (Y × X)) ℂ,
      ∀ v v', S *ᵥ relTensorP (famRegAlg R) (famRefPass R P) v v' = relTensorP (famRegAlg R) (famRefPass R P') (T *ᵥ v) (T' *ᵥ v')) ∧
    -- (b)
    IsBimod (famRegAlg R) ((famRefPass R P).cable (famRefPass R Q)) ((famRefPass R P').cable (famRefPass R Q')) (bimTensor (famRefPass R P) T T') ∧
    -- (c)
    (∀ (S : Matrix (Fin k × Y'') (Fin k × Y') ℂ) (S' : Matrix (Fin k × X'') (Fin k × X') ℂ),
      IsBimod (famRegAlg R) (famRefPass R P') (famRefPass R P'') S → IsBimod (famRegAlg R) (famRefPass R Q') (famRefPass R Q'') S' →
        bimTensor (famRefPass R P) (S * T) (S' * T') = bimTensor (famRefPass R P') S S' * bimTensor (famRefPass R P) T T') ∧
    bimTensor (famRefPass R P) (1 : Matrix (Fin k × Y) (Fin k × Y) ℂ) (1 : Matrix (Fin k × X) (Fin k × X) ℂ) = 1 ∧
    (∀ (T'' : Matrix (Fin k × Y'') (Fin k × X'') ℂ), IsBimod (famRegAlg R) (famRefPass R Q'') (famRefPass R P'') T'' →
      (bimTensor ((famRefPass R P).cable (famRefPass R Q)) (bimTensor (famRefPass R P) T T') T'').submatrix (reassoc Y' X' Y'')
          (reassoc Y X X'') = bimTensor (famRefPass R P) T (bimTensor (famRefPass R Q) T' T'')) ∧
    IsBimod (famRegAlg R) (famRefPass R P') (famRefPass R P) Tᴴ ∧ IsBimod (famRegAlg R) (famRefPass R Q') (famRefPass R Q) T'ᴴ ∧
    (bimTensor (famRefPass R P) T T')ᴴ = bimTensor (famRefPass R P') Tᴴ T'ᴴ ∧
    -- (d)
    (∀ T₀ : Matrix (Fin k × Unit) (Fin k × Unit) ℂ,
      IsBimod (famRegAlg R) (RefPassage.trivial (Fin k) ℂ) (RefPassage.trivial (Fin k) ℂ) T₀ ↔
        ∃ c : Fin k → ℂ, leftMulR (famRegAlg R) c = rightMulR (famRegAlg R) c ∧ T₀ = leftMulR (famRegAlg R) c ⊗ₖ (1 : Matrix Unit Unit ℂ)) ∧
    -- (e)
    (∀ (f : Matrix Y' Y ℂ) (f' : Matrix X' X ℂ),
      bimTensor (famRefPass R P) ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f') =
        (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (f ⊗ₖ f')) :=
  bimoduleMaps_core (famRegAlg R) (famRegAlg_mul_unit R) (famRegAlg_assoc R) _ _ _ _ _ _
    (fam_passLeft R P) (fam_passLeft R P') (fam_passLeft R P'') (fam_passLeft R Q)
    (fam_passLeft R Q') (fam_passLeft R Q'') rfl rfl rfl rfl (fam_starL R) T T' hT hT'

end Family

end SymPlGH.Paper.StepsBimoduleMaps
