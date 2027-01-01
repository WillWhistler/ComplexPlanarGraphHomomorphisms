module

public import SymPlGH.Paper.Section15StepsComponents

/-!
# Lemma 15.28(v): the two actions and the components of the unit

For a wire `Y` that the list wire passes (`ListPass`, Lemma 13.19(a,b)), the algebra of numberings
`N` acts on `N ⊗ Y` from the left by its product (`lact`) and from the right through the passage
(`ract`). The right action is `r(w) = P^{-1} (1 ⊗ ρ_w) P` (`ract_eq`); it is multiplicative and
unital, and it commutes with the left action.

Let a family of wires `X_ω` be given, each passed by the list wire. Two simple summands `α`, `β` of
`N` are *joined* if, for one of the wires `X`, the part of `N ⊗ X` on which the unit of `α` acts as
the identity from the left and that of `β` from the right is not zero (`JoinedSummands`). A *component of the
unit* is the sum of the units of the summands of one connected class (`componentUnit`).

* `components`: **the components are central projections of `N` with the sum `1`, orthogonal to each
  other; they are the minimal projections among the central elements `z` with `l(z) = r(z)` on every
  `N ⊗ X`; and every such `z` is a scalar on each component.**
* `component_passes`: a component passes each of the wires: `P (l(o)) P^{-1} = 1 ⊗ l(o)`, that is
  `l(o) = r(o)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumberedAlgebra
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {K : Type} [Fintype K] [DecidableEq K] (A : NumAlg K)
  {ι : Type} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] {W : NumWires A ι X J}

/-! ### The two actions on `N ⊗ Y` -/

section Actions

variable {σ : ι → ι} {eX : ∀ i, X i ≃ X (σ i)} {eJ : ∀ i, J i → J (σ i)}
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The passage carries the right action to the right multiplication**: `P r(w) = (1 ⊗ ρ_w) P`. -/
theorem pn_ract (L : ListPass A W σ eX eJ Y) {w : K → ℂ} (hw : A.InNum w) :
    L.Pn * A.ract L.Pn w = ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w) * L.Pn := by
  have co : ∀ y₁ s' y b, ∑ s, ∑ y₂, L.Pn (y₁, s') (s, y₂) * star (L.Pn (y, b) (s, y₂)) =
      if y₁ = y then A.O s' b else 0 := by
    intro y₁ s' y b
    have h := congrFun (congrFun L.coiso (y₁, s')) (y, b)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply] at h
    rw [h]; split_ifs <;> simp
  have hw' : ∀ s', ∑ b, A.O s' b * w b = w s' := fun s' => congrFun hw s'
  ext ⟨y', v⟩ ⟨k, y⟩
  simp only [Matrix.mul_apply, NumAlg.ract, rightActM, Matrix.of_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, rightMulM, ite_mul, one_mul, zero_mul]
  have hco : ∀ y₁ s', ∑ b, (∑ s, ∑ y₂, L.Pn (y₁, s') (s, y₂) * star (L.Pn (y, b) (s, y₂))) * w b =
      if y₁ = y then w s' else 0 := by
    intro y₁ s'
    simp only [co]
    split_ifs <;> simp [hw']
  conv_rhs => rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc _ = ∑ y₂, ∑ s, ∑ b, (∑ t, L.Pn (y', v) (t, y₂) * A.m t (k, s)) * star (L.Pn (y, b) (s, y₂)) * w b := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun p => (p.2.1, p.2.2.1, p.2.2.2, p.1), fun p => (p.2.2.2, p.1, p.2.1, p.2.2.1),
          fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ y₂, ∑ s, ∑ b, (∑ y₁, ∑ s', ∑ t', L.Pn (y₁, s') (s, y₂) * L.Pn (y', t') (k, y₁) * A.m v (t', s')) *
          star (L.Pn (y, b) (s, y₂)) * w b := by simp only [L.mul]
    _ = ∑ y₁, ∑ s', ∑ t', L.Pn (y', t') (k, y₁) * A.m v (t', s') *
          ∑ b, (∑ s, ∑ y₂, L.Pn (y₁, s') (s, y₂) * star (L.Pn (y, b) (s, y₂))) * w b := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun p => (p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, p.2.2.1, p.2.1, p.1),
          fun p => (p.2.2.2.2.2, p.2.2.2.2.1, p.2.2.2.1, p.1, p.2.1, p.2.2.1),
          fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ s', ∑ t', L.Pn (y', t') (k, y) * A.m v (t', s') * w s' := by
        simp only [hco, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t' _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring

/-- The right action takes values in `N ⊗ Y`. -/
theorem O_ract (Pn : Matrix (Y × K) (K × Y) ℂ) (w : K → ℂ) :
    (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) * A.ract Pn w = A.ract Pn w := by
  ext ⟨k, y⟩ ⟨k₂, y₂⟩
  simp only [Matrix.mul_apply, NumAlg.ract, rightActM, Matrix.of_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [show (∑ x, A.O k x * ∑ s, A.m x (k₂, s) * ∑ b, Pnᴴ (s, y) (y₂, b) * w b) =
      ∑ s, (∑ x, A.O k x * A.m x (k₂, s)) * ∑ b, Pnᴴ (s, y) (y₂, b) * w b from by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring]
  simp only [A.out_apply]

/-- **The right action through the passage**: `r(w) = P^{-1} (1 ⊗ ρ_w) P`. -/
theorem ract_eq (L : ListPass A W σ eX eJ Y) {w : K → ℂ} (hw : A.InNum w) :
    A.ract L.Pn w = L.Pnᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w) * L.Pn := by
  rw [← O_ract A L.Pn w, ← L.iso, Matrix.mul_assoc, pn_ract A L hw, Matrix.mul_assoc]

/-- **The right action is multiplicative**: `r(w) r(w') = r(w' w)`. -/
theorem ract_mul (L : ListPass A W σ eX eJ Y) {w w' : K → ℂ} (hw : A.InNum w) (hw' : A.InNum w') :
    A.ract L.Pn w * A.ract L.Pn w' = A.ract L.Pn (A.mul w' w) := by
  rw [ract_eq A L hw, ract_eq A L hw', ract_eq A L (mul_inN A w' w)]
  have e : L.Pn * L.Pnᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ A.O := L.coiso
  calc L.Pnᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w) * L.Pn *
        (L.Pnᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w') * L.Pn)
      = L.Pnᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w) * (L.Pn * L.Pnᴴ) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM A.m w') * L.Pn := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [e, Matrix.mul_assoc (L.Pnᴴ), ← Matrix.mul_kronecker_mul, Matrix.mul_assoc (L.Pnᴴ),
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, A.rightMulM_O, A.rightMulM_mul]

theorem rightMulM_numOne : rightMulM A.m (numOne A) = A.O := by
  rw [← A.rmul_unit]
  ext k b
  simp only [rightMulM, Matrix.of_apply, numOne, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← A.right_apply k b a, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The unit acts as the identity from the right**: `r(1_N) = 1` on `N ⊗ Y`. -/
theorem ract_numOne (L : ListPass A W σ eX eJ Y) :
    A.ract L.Pn (numOne A) = A.O ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [ract_eq A L (numOne_inN A), rightMulM_numOne, Matrix.mul_assoc, L.proj, L.iso]

theorem ract_add (Pn : Matrix (Y × K) (K × Y) ℂ) (w w' : K → ℂ) :
    A.ract Pn (w + w') = A.ract Pn w + A.ract Pn w' := by
  ext p q
  simp only [NumAlg.ract, rightActM, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem ract_smul (Pn : Matrix (Y × K) (K × Y) ℂ) (c : ℂ) (w : K → ℂ) :
    A.ract Pn (c • w) = c • A.ract Pn w := by
  ext p q
  simp only [NumAlg.ract, rightActM, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem ract_zero (Pn : Matrix (Y × K) (K × Y) ℂ) : A.ract Pn (0 : K → ℂ) = 0 := by
  ext p q
  simp [NumAlg.ract, rightActM]

theorem ract_sum (Pn : Matrix (Y × K) (K × Y) ℂ) {κ : Type} (s : Finset κ) (f : κ → K → ℂ) :
    A.ract Pn (∑ i ∈ s, f i) = ∑ i ∈ s, A.ract Pn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ract_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ract_add, ih]

theorem numLact_mul (x y : K → ℂ) :
    A.lact (Y := Y) (A.mul x y) = A.lact x * A.lact y := by
  rw [NumAlg.lact, NumAlg.lact, NumAlg.lact, numLmul_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem numLact_numOne : A.lact (Y := Y) (numOne A) = A.O ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [NumAlg.lact, leftMulM_numOne]

theorem numLact_O (x : K → ℂ) : A.lact (Y := Y) x * (A.O ⊗ₖ (1 : Matrix Y Y ℂ)) = A.lact x := by
  rw [NumAlg.lact, ← Matrix.mul_kronecker_mul, Matrix.one_mul, A.leftMulM_O]

theorem numLact_add (x y : K → ℂ) : A.lact (Y := Y) (x + y) = A.lact x + A.lact y := by
  rw [NumAlg.lact, NumAlg.lact, NumAlg.lact, numLeftMulM_add, Matrix.add_kronecker]

theorem numLact_smul (c : ℂ) (x : K → ℂ) : A.lact (Y := Y) (c • x) = c • A.lact x := by
  rw [NumAlg.lact, NumAlg.lact, numLeftMulM_smul, Matrix.smul_kronecker]

theorem numLact_zero : A.lact (Y := Y) (0 : K → ℂ) = 0 := by
  rw [NumAlg.lact, numLeftMulM_zero, Matrix.zero_kronecker]

theorem numLact_sum {κ : Type} (s : Finset κ) (f : κ → K → ℂ) :
    A.lact (Y := Y) (∑ i ∈ s, f i) = ∑ i ∈ s, A.lact (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [numLact_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, numLact_add, ih]

/-- Two maps of `N` that vanish off `N` agree if they agree on `N`. -/
theorem eq_of_mulVec_inN {M M' : Matrix K K ℂ} (hM : M * A.O = M) (hM' : M' * A.O = M')
    (h : ∀ x, A.InNum x → M *ᵥ x = M' *ᵥ x) : M = M' := by
  rw [← hM, ← hM']
  ext k b
  have e := congrFun (h _ (A.inN_col b)) k
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply] using e

/-- For a central element, the right multiplication is the left multiplication. -/
theorem rightMulM_eq_leftMulM {z : K → ℂ} (hz : A.IsCentralNum z) : rightMulM A.m z = leftMulM A.m z := by
  refine eq_of_mulVec_inN A (A.rightMulM_O z) (A.leftMulM_O z) fun x hx => ?_
  rw [← mul_eq_mulVec, hz.2 x hx]
  funext k
  simp only [Matrix.mulVec, dotProduct, rightMulM, Matrix.of_apply, NumAlg.mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun _ _ => by ring

/-- For a central element `z`, `l(z) = r(z)` exactly when the passage carries `l(z)` across:
`P (L(z) ⊗ 1) = (1 ⊗ L(z)) P`. -/
theorem balanced_iff_passes (L : ListPass A W σ eX eJ Y) {z : K → ℂ} (hz : A.IsCentralNum z) :
    A.lact z = A.ract L.Pn z ↔
      L.Pn * (leftMulM A.m z ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ leftMulM A.m z) * L.Pn := by
  rw [ract_eq A L hz.1, rightMulM_eq_leftMulM A hz, NumAlg.lact]
  constructor
  · intro h
    rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, L.coiso, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      A.O_leftMulM]
  · intro h
    rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, L.iso, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      A.O_leftMulM]

end Actions

/-! ### Bilinearity of the product and coefficients on the summands -/

theorem mul_sum_left {κ : Type} (s : Finset κ) (f : κ → K → ℂ) (y : K → ℂ) :
    A.mul (∑ i ∈ s, f i) y = ∑ i ∈ s, A.mul (f i) y := by
  simp only [mul_eq_mulVec, numLeftMulM_sum, Matrix.sum_mulVec]

theorem mul_sum_right {κ : Type} (s : Finset κ) (x : K → ℂ) (f : κ → K → ℂ) :
    A.mul x (∑ i ∈ s, f i) = ∑ i ∈ s, A.mul x (f i) := by
  simp only [mul_eq_mulVec, Matrix.mulVec_sum]

theorem mul_smul_left (c : ℂ) (x y : K → ℂ) : A.mul (c • x) y = c • A.mul x y := by
  rw [mul_eq_mulVec, mul_eq_mulVec, numLeftMulM_smul]
  funext k
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem mul_smul_right (c : ℂ) (x y : K → ℂ) : A.mul x (c • y) = c • A.mul x y := by
  simp only [mul_eq_mulVec, Matrix.mulVec_smul]

namespace Summands

variable {A} (S : Summands A)

/-- The product of two combinations of the units of the summands. -/
theorem mul_combo (c d : S.ι → ℂ) :
    A.mul (∑ l, c l • S.q l) (∑ l, d l • S.q l) = ∑ l, (c l * d l) • S.q l := by
  simp only [mul_sum_left, mul_sum_right, mul_smul_left, mul_smul_right, S.orth, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun l _ => by rw [smul_smul, mul_comm]

theorem mul_combo_q (c : S.ι → ℂ) (l : S.ι) : A.mul (∑ l', c l' • S.q l') (S.q l) = c l • S.q l := by
  simp only [mul_sum_left, mul_smul_left, S.orth, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

theorem smul_q_cancel {a b : ℂ} {l : S.ι} (h : a • S.q l = b • S.q l) : a = b := by
  have : (a - b) • S.q l = 0 := by rw [sub_smul, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right (S.ne l))

/-- The coefficients of a combination of the units are determined by it. -/
theorem coeff_unique {c d : S.ι → ℂ} (h : ∑ l, c l • S.q l = ∑ l, d l • S.q l) : c = d := by
  funext l
  refine S.smul_q_cancel (l := l) ?_
  rw [← S.mul_combo_q c l, ← S.mul_combo_q d l, h]

theorem combo_central (c : S.ι → ℂ) : A.IsCentralNum (∑ l, c l • S.q l) :=
  central_sum A _ fun l _ => central_smul A _ (S.central l)

/-- The coefficients of a central element equal to its square are `0` or `1`. -/
theorem coeff_idem {c : S.ι → ℂ} (h : A.mul (∑ l, c l • S.q l) (∑ l, c l • S.q l) = ∑ l, c l • S.q l)
    (l : S.ι) : c l * c l = c l := by
  rw [S.mul_combo] at h
  exact congrFun (S.coeff_unique h) l

end Summands

/-! ### The components of the unit -/

section Components

open Classical

variable {ω : Type} {Yw : ω → Type} [∀ w, Fintype (Yw w)] [∀ w, DecidableEq (Yw w)]
  {σw : ω → ι → ι} {eXw : ∀ w i, X i ≃ X (σw w i)} {eJw : ∀ w i, J i → J (σw w i)}
  (Lw : ∀ w, ListPass A W (σw w) (eXw w) (eJw w) (Yw w)) (S : Summands A)

/-- A central element with `l(z) = r(z)` on `N ⊗ X` for every wire `X` of the family. -/
def Balanced (z : K → ℂ) : Prop :=
  A.IsCentralNum z ∧ ∀ w, A.lact (Y := Yw w) z = A.ract (Lw w).Pn z

/-- A central projection of `N`: central, equal to its square, with a self-adjoint left
multiplication. -/
def IsCentralProjNum (p : K → ℂ) : Prop :=
  A.IsCentralNum p ∧ A.mul p p = p ∧ (leftMulM A.m p)ᴴ = leftMulM A.m p

/-- The part of `N ⊗ X` on which the unit of the summand `l` acts as the identity from the left and
that of `l'` from the right, as the projection `l(1_l) r(1_{l'})`. -/
def joinedPart (w : ω) (l l' : S.ι) : Matrix (K × Yw w) (K × Yw w) ℂ :=
  A.lact (S.q l) * A.ract (Lw w).Pn (S.q l')

/-- **Two summands are joined** if for one of the wires the part of `N ⊗ X` between them is not
zero. -/
def JoinedSummands (l l' : S.ι) : Prop := ∃ w, joinedPart A Lw S w l l' ≠ 0

/-- **The component of the unit** containing the summand `l`: the sum of the units of the summands
of its connected class. -/
def componentUnit (l : S.ι) : K → ℂ :=
  ∑ l' ∈ Finset.univ.filter (fun l' => Relation.EqvGen (JoinedSummands A Lw S) l l'), S.q l'

/-- **A component of the unit.** -/
def IsComponent (o : K → ℂ) : Prop := ∃ l, o = componentUnit A Lw S l

/-- A minimal projection among the central elements `z` with `l(z) = r(z)`. -/
def IsMinimalBalanced (p : K → ℂ) : Prop :=
  IsCentralProjNum A p ∧ Balanced A Lw p ∧ p ≠ 0 ∧
    ∀ p', IsCentralProjNum A p' → Balanced A Lw p' → A.mul p' p = p' → p' = 0 ∨ p' = p

theorem joinedPart_mul (w : ω) (l l' k k' : S.ι) :
    joinedPart A Lw S w l l' * joinedPart A Lw S w k k' =
      if l = k ∧ l' = k' then joinedPart A Lw S w l l' else 0 := by
  unfold joinedPart
  calc A.lact (S.q l) * A.ract (Lw w).Pn (S.q l') * (A.lact (S.q k) * A.ract (Lw w).Pn (S.q k'))
      = A.lact (S.q l) * (A.ract (Lw w).Pn (S.q l') * A.lact (S.q k)) * A.ract (Lw w).Pn (S.q k') := by
        simp only [Matrix.mul_assoc]
    _ = A.lact (S.q l) * A.lact (S.q k) * (A.ract (Lw w).Pn (S.q l') * A.ract (Lw w).Pn (S.q k')) := by
        rw [← A.lact_ract]; simp only [Matrix.mul_assoc]
    _ = A.lact (A.mul (S.q l) (S.q k)) * A.ract (Lw w).Pn (A.mul (S.q k') (S.q l')) := by
        rw [numLact_mul, ract_mul A (Lw w) (S.central l').1 (S.central k').1]
    _ = _ := by
        rw [S.orth, S.orth]
        by_cases h1 : l = k
        · by_cases h2 : k' = l'
          · subst h1; subst h2; simp
          · rw [ite_eq_right h2, ract_zero, Matrix.mul_zero, ite_eq_right (fun h => h2 h.2.symm)]
        · rw [ite_eq_right h1, numLact_zero, Matrix.zero_mul, ite_eq_right (fun h => h1 h.1)]

theorem lact_q_eq (w : ω) (l : S.ι) : A.lact (S.q l) = ∑ l', joinedPart A Lw S w l l' := by
  unfold joinedPart
  rw [← Matrix.mul_sum, ← ract_sum, S.sum, ract_numOne A (Lw w), numLact_O]

theorem ract_q_eq (w : ω) (l' : S.ι) : A.ract (Lw w).Pn (S.q l') = ∑ l, joinedPart A Lw S w l l' := by
  unfold joinedPart
  rw [← Matrix.sum_mul, ← numLact_sum, S.sum, numLact_numOne, O_ract]

theorem lact_sub_ract (w : ω) (c : S.ι → ℂ) :
    A.lact (∑ l, c l • S.q l) - A.ract (Lw w).Pn (∑ l, c l • S.q l) =
      ∑ l, ∑ l', (c l - c l') • joinedPart A Lw S w l l' := by
  rw [numLact_sum, ract_sum]
  simp only [numLact_smul, ract_smul, lact_q_eq A Lw S w, ract_q_eq A Lw S w, Finset.smul_sum]
  rw [Finset.sum_comm (f := fun l' l => c l' • joinedPart A Lw S w l l'), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l' _ => (sub_smul _ _ _).symm

/-- `l(z) = r(z)` on `N ⊗ X` exactly when the coefficients of `z` agree on every pair of summands with
a nonzero part between them. -/
theorem lact_eq_ract_iff (w : ω) (c : S.ι → ℂ) :
    A.lact (∑ l, c l • S.q l) = A.ract (Lw w).Pn (∑ l, c l • S.q l) ↔
      ∀ l l', joinedPart A Lw S w l l' ≠ 0 → c l = c l' := by
  constructor
  · intro h l l' hE
    have e := congrArg (fun M => M * joinedPart A Lw S w l l') (sub_eq_zero.mpr h)
    simp only [Matrix.zero_mul] at e
    rw [lact_sub_ract, Finset.sum_mul] at e
    simp only [Finset.sum_mul, Matrix.smul_mul, joinedPart_mul] at e
    rw [Finset.sum_eq_single l (fun k _ hk => Finset.sum_eq_zero fun k' _ => by
      rw [ite_eq_right (fun h => hk h.1), smul_zero]) (by simp)] at e
    rw [Finset.sum_eq_single l' (fun k' _ hk' => by rw [ite_eq_right (fun h => hk' h.2), smul_zero]) (by simp)] at e
    rw [ite_eq_left ⟨rfl, rfl⟩] at e
    exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_right hE)
  · intro h
    rw [← sub_eq_zero, lact_sub_ract]
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun l' _ => ?_
    by_cases hE : joinedPart A Lw S w l l' = 0
    · rw [hE, smul_zero]
    · rw [h l l' hE, sub_self, zero_smul]

theorem balanced_iff_coeff (c : S.ι → ℂ) :
    Balanced A Lw (∑ l, c l • S.q l) ↔ ∀ l l', JoinedSummands A Lw S l l' → c l = c l' := by
  constructor
  · rintro ⟨-, h⟩ l l' ⟨w, hw⟩
    exact (lact_eq_ract_iff A Lw S w c).1 (h w) l l' hw
  · intro h
    exact ⟨S.combo_central c, fun w => (lact_eq_ract_iff A Lw S w c).2 fun l l' hE => h l l' ⟨w, hE⟩⟩

theorem eqvGen_coeff {c : S.ι → ℂ} (h : ∀ l l', JoinedSummands A Lw S l l' → c l = c l') {l l' : S.ι}
    (hg : Relation.EqvGen (JoinedSummands A Lw S) l l') : c l = c l' := by
  induction hg with
  | rel a b hab => exact h a b hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- The indicator of the class of `l`. -/
def classInd (l : S.ι) : S.ι → ℂ := fun x => if Relation.EqvGen (JoinedSummands A Lw S) l x then 1 else 0

theorem componentUnit_eq (l : S.ι) : componentUnit A Lw S l = ∑ x, classInd A Lw S l x • S.q x := by
  unfold componentUnit classInd
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

theorem classInd_idem (l x : S.ι) : classInd A Lw S l x * classInd A Lw S l x = classInd A Lw S l x := by
  unfold classInd; split_ifs <;> simp

theorem classInd_joined (l : S.ι) : ∀ x y, JoinedSummands A Lw S x y → classInd A Lw S l x = classInd A Lw S l y := by
  intro x y hxy
  unfold classInd
  have : Relation.EqvGen (JoinedSummands A Lw S) l x ↔ Relation.EqvGen (JoinedSummands A Lw S) l y :=
    ⟨fun h => h.trans _ _ _ (Relation.EqvGen.rel _ _ hxy),
      fun h => h.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hxy))⟩
  simp only [this]

theorem classInd_eq {l l' : S.ι} (h : Relation.EqvGen (JoinedSummands A Lw S) l l') :
    classInd A Lw S l = classInd A Lw S l' := by
  funext x
  unfold classInd
  have : Relation.EqvGen (JoinedSummands A Lw S) l x ↔ Relation.EqvGen (JoinedSummands A Lw S) l' x :=
    ⟨fun h' => (Relation.EqvGen.symm _ _ h).trans _ _ _ h', fun h' => h.trans _ _ _ h'⟩
  simp only [this]

theorem classInd_self (l : S.ι) : classInd A Lw S l l = 1 := by
  unfold classInd; rw [ite_eq_left (Relation.EqvGen.refl _)]

theorem componentUnit_centralProj (l : S.ι) : IsCentralProjNum A (componentUnit A Lw S l) := by
  rw [componentUnit_eq]
  refine ⟨S.combo_central _, ?_, ?_⟩
  · rw [S.mul_combo]
    exact Finset.sum_congr rfl fun x _ => by rw [classInd_idem]
  · rw [numLeftMulM_sum, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [numLeftMulM_smul, Matrix.conjTranspose_smul, S.herm]
    congr 1
    unfold classInd; split_ifs <;> simp

theorem componentUnit_ne (l : S.ι) : componentUnit A Lw S l ≠ 0 := by
  intro h
  have e := S.mul_combo_q (classInd A Lw S l) l
  rw [← componentUnit_eq, h, classInd_self, one_smul] at e
  apply S.ne l
  rw [← e, mul_eq_mulVec, numLeftMulM_zero, Matrix.zero_mulVec]

theorem componentUnit_balanced (l : S.ι) : Balanced A Lw (componentUnit A Lw S l) := by
  rw [componentUnit_eq, balanced_iff_coeff]
  exact classInd_joined A Lw S l

/-- Two summands lie in one class exactly when they give the same component. -/
theorem componentUnit_eq_iff (l x : S.ι) :
    componentUnit A Lw S x = componentUnit A Lw S l ↔ Relation.EqvGen (JoinedSummands A Lw S) l x := by
  constructor
  · intro h
    have e1 := S.mul_combo_q (classInd A Lw S x) x
    have e2 := S.mul_combo_q (classInd A Lw S l) x
    rw [← componentUnit_eq, classInd_self, one_smul] at e1
    rw [← componentUnit_eq, ← h, e1] at e2
    have c := S.smul_q_cancel (a := 1) (b := classInd A Lw S l x) (by rw [one_smul]; exact e2)
    unfold classInd at c
    by_contra hn
    rw [ite_eq_right hn] at c
    exact one_ne_zero c
  · intro h
    rw [componentUnit_eq, componentUnit_eq, classInd_eq A Lw S h]

theorem componentUnit_orth {l l' : S.ι} (h : componentUnit A Lw S l ≠ componentUnit A Lw S l') :
    A.mul (componentUnit A Lw S l) (componentUnit A Lw S l') = 0 := by
  rw [componentUnit_eq, componentUnit_eq, S.mul_combo]
  refine Finset.sum_eq_zero fun x _ => ?_
  unfold classInd
  by_cases h1 : Relation.EqvGen (JoinedSummands A Lw S) l x
  · by_cases h2 : Relation.EqvGen (JoinedSummands A Lw S) l' x
    · exfalso
      apply h
      exact (componentUnit_eq_iff A Lw S l' l).2 (h2.trans _ _ _ (Relation.EqvGen.symm _ _ h1))
    · simp [h2]
  · simp [h1]

theorem componentUnit_sum :
    ∑ o ∈ Finset.univ.image (componentUnit A Lw S), o = numOne A := by
  rw [Finset.sum_image' (fun l => S.q l), S.sum]
  intro l _
  unfold componentUnit
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (componentUnit_eq_iff A Lw S l x).symm

/-- A central projection is a combination of the units of the summands with coefficients `0` or
`1`. -/
theorem centralProj_coeff {p : K → ℂ} (hp : IsCentralProjNum A p) :
    ∃ c : S.ι → ℂ, p = ∑ l, c l • S.q l ∧ ∀ l, c l * c l = c l := by
  obtain ⟨c, hc⟩ := S.span p hp.1
  refine ⟨c, hc, fun l => S.coeff_idem ?_ l⟩
  rw [← hc]; exact hp.2.1

theorem coeff01 {a : ℂ} (h : a * a = a) : a = 0 ∨ a = 1 := by
  have : a * (a - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
  rcases mul_eq_zero.mp this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

theorem component_minimal (l : S.ι) : IsMinimalBalanced A Lw (componentUnit A Lw S l) := by
  refine ⟨componentUnit_centralProj A Lw S l, componentUnit_balanced A Lw S l, componentUnit_ne A Lw S l,
    fun p' hp' hb hle => ?_⟩
  obtain ⟨c, rfl, hc⟩ := centralProj_coeff A S hp'
  have hj := (balanced_iff_coeff A Lw S c).1 hb
  rw [componentUnit_eq, S.mul_combo] at hle
  have hle' := S.coeff_unique hle
  -- `c` vanishes off the class of `l` and is constant on it
  rcases coeff01 (hc l) with h0 | h1
  · left
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : Relation.EqvGen (JoinedSummands A Lw S) l x
    · rw [← eqvGen_coeff A Lw S hj hx, h0, zero_smul]
    · have := congrFun hle' x
      simp only [classInd, ite_eq_right hx, mul_zero] at this
      rw [← this, zero_smul]
  · right
    rw [componentUnit_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    by_cases hx : Relation.EqvGen (JoinedSummands A Lw S) l x
    · rw [← eqvGen_coeff A Lw S hj hx, h1]; simp [classInd, hx]
    · have := congrFun hle' x
      simp only [classInd, ite_eq_right hx, mul_zero] at this
      rw [← this]; simp [classInd, hx]

theorem minimal_component {p : K → ℂ} (hp : IsMinimalBalanced A Lw p) : IsComponent A Lw S p := by
  obtain ⟨hcp, hb, hne, hmin⟩ := hp
  obtain ⟨c, rfl, hc⟩ := centralProj_coeff A S hcp
  have hj := (balanced_iff_coeff A Lw S c).1 hb
  obtain ⟨l, hl⟩ : ∃ l, c l ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finset.sum_eq_zero fun l _ => by rw [hall l, zero_smul])
  have h1 : c l = 1 := (coeff01 (hc l)).resolve_left hl
  have hle : A.mul (componentUnit A Lw S l) (∑ x, c x • S.q x) = componentUnit A Lw S l := by
    rw [componentUnit_eq, S.mul_combo]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    by_cases hx : Relation.EqvGen (JoinedSummands A Lw S) l x
    · rw [← eqvGen_coeff A Lw S hj hx, h1, mul_one]
    · simp [classInd, hx]
  rcases hmin _ (componentUnit_centralProj A Lw S l) (componentUnit_balanced A Lw S l) hle with h0 | heq
  · exact absurd h0 (componentUnit_ne A Lw S l)
  · exact ⟨l, heq.symm⟩

/-- **A balanced central element is a scalar on each component.** -/
theorem balanced_scalar {z : K → ℂ} (hz : Balanced A Lw z) (l : S.ι) :
    ∃ a : ℂ, A.mul z (componentUnit A Lw S l) = a • componentUnit A Lw S l := by
  obtain ⟨c, rfl⟩ := S.span z hz.1
  have hj := (balanced_iff_coeff A Lw S c).1 hz
  refine ⟨c l, ?_⟩
  rw [componentUnit_eq, S.mul_combo, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_smul]
  congr 1
  by_cases hx : Relation.EqvGen (JoinedSummands A Lw S) l x
  · rw [show classInd A Lw S l x = 1 from ite_eq_left hx, mul_one, mul_one, eqvGen_coeff A Lw S hj hx]
  · simp [classInd, hx]

/-- **Lemma 15.28(v), the components of the unit**: the components are central projections of `N`
(central, equal to their squares, with self-adjoint left multiplications, nonzero), two different
components are orthogonal, and the components have the sum `1_N`; they are exactly the minimal
projections among the central elements `z` with `l(z) = r(z)` on `N ⊗ X` for every wire `X` of the
family; and every such `z` is a scalar on each component. -/
theorem components :
    (∀ o, IsComponent A Lw S o → IsCentralProjNum A o ∧ o ≠ 0) ∧
    (∀ o o', IsComponent A Lw S o → IsComponent A Lw S o' → o ≠ o' → A.mul o o' = 0) ∧
    ∑ o ∈ Finset.univ.image (componentUnit A Lw S), o = numOne A ∧
    (∀ o, IsComponent A Lw S o ↔ IsMinimalBalanced A Lw o) ∧
    (∀ z o, Balanced A Lw z → IsComponent A Lw S o → ∃ a : ℂ, A.mul z o = a • o) := by
  refine ⟨?_, ?_, componentUnit_sum A Lw S, fun o => ⟨?_, minimal_component A Lw S⟩, ?_⟩
  · rintro o ⟨l, rfl⟩
    exact ⟨componentUnit_centralProj A Lw S l, componentUnit_ne A Lw S l⟩
  · rintro o o' ⟨l, rfl⟩ ⟨l', rfl⟩ h
    exact componentUnit_orth A Lw S h
  · rintro ⟨l, rfl⟩
    exact component_minimal A Lw S l
  · rintro z o hz ⟨l, rfl⟩
    exact balanced_scalar A Lw S hz l

/-- **A component passes each wire of the family**: `P (L(o) ⊗ 1) = (1 ⊗ L(o)) P`. -/
theorem component_passes {o : K → ℂ} (ho : IsComponent A Lw S o) (w : ω) :
    (Lw w).Pn * (leftMulM A.m o ⊗ₖ (1 : Matrix (Yw w) (Yw w) ℂ)) =
      ((1 : Matrix (Yw w) (Yw w) ℂ) ⊗ₖ leftMulM A.m o) * (Lw w).Pn := by
  obtain ⟨l, rfl⟩ := ho
  have hb := componentUnit_balanced A Lw S l
  exact (balanced_iff_passes A (Lw w) hb.1).1 (hb.2 w)

end Components

end SymPlGH.Paper.Section15Steps
