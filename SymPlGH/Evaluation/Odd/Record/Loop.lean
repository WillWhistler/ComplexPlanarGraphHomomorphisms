module

public import SymPlGH.Evaluation.Odd.Record.Consistency

/-!
# The loop of the tensor rule

Lemma 13.25 (the tensor rule: the second branch is moved past `F(Y)` by `χ_Y`, then the two completions are applied in
parallel), Lemma 13.27 (the cables intertwine it).

For a word `Y` with passage `c_Y` and a map `Z : F(W) → F(W')` the *loop*
`c_Y^{-1}(I_Y ⊗ Z)c_Y : F(Y W) → F(Y W')` carries the line of `R` past `Y`, applies `Z`, and
carries it back. This is the tensor rule with the identity on the left factor.

* `SlotComm`: the passage commutes with the slot action `α_g`.
* `loopMap`, `loopMap_apply`.
* `twisted_loopMap`: the loop of a map twisted by `h` is twisted by `h` (product law, slot actions
  commuting with the passage).
* `rightLin_loopMap`: the loop of a right-linear map is right-linear.
* `loopMap_star` (the core loop identity): for `θ ∈ F(Y)` and `ψ ∈ F(W)` with
  `θ ⋆ ψ = Σ_σ r_Y(σ)θ ⊗ ψ(σ, ·)`, the loop of a twisted right-linear `Z` sends `θ ⋆ ψ` to
  `(α_h θ) ⋆ Z ψ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

section Comm

variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- **The passage commutes with a matrix `M` on `R`**: `c_Y (M ⊗ I) = (I ⊗ M) c_Y`. -/
def SlotComm (P : RefPassage R.Reg Y L.K) (M : Matrix R.Reg R.Reg L.K) : Prop :=
  P.c * (M ⊗ₖ (1 : Matrix Y Y L.K)) = ((1 : Matrix Y Y L.K) ⊗ₖ M) * P.c

/-- Every matrix commutes with the slots of the trivial passage. -/
theorem slotComm_trivial (M : Matrix R.Reg R.Reg L.K) :
    R.SlotComm (RefPassage.trivial R.Reg L.K) M := by
  ext ⟨_, v⟩ ⟨u, _⟩
  rw [mul_kron_one_apply', one_kron_mul_apply]
  simp [RefPassage.trivial]

/-- A matrix commuting with the slots of two passages commutes with the slots of their cable. -/
theorem slotComm_cable (P : RefPassage R.Reg Y L.K) (P' : RefPassage R.Reg Y' L.K)
    (M : Matrix R.Reg R.Reg L.K) (hP : R.SlotComm P M) (hP' : R.SlotComm P' M) :
    R.SlotComm (P.cable P') M := by
  ext ⟨⟨y, y'⟩, v⟩ ⟨u, ⟨z, z'⟩⟩
  rw [mul_kron_one_apply', one_kron_mul_apply]
  simp only [RefPassage.cable_c_apply]
  have e1 : ∀ t, ∑ u', P.c (y, t) (u', z) * M u' u = ∑ t', M t t' * P.c (y, t') (u, z) := by
    intro t
    have h := congrFun (congrFun hP (y, t)) (u, z)
    rw [mul_kron_one_apply', one_kron_mul_apply] at h
    exact h
  have e2 : ∀ t', ∑ t, P'.c (y', v) (t, z') * M t t' = ∑ t, M v t * P'.c (y', t) (t', z') := by
    intro t'
    have h := congrFun (congrFun hP' (y', v)) (t', z')
    rw [mul_kron_one_apply', one_kron_mul_apply] at h
    exact h
  calc ∑ u', (∑ t, P.c (y, t) (u', z) * P'.c (y', v) (t, z')) * M u' u
        = ∑ t, (∑ u', P.c (y, t) (u', z) * M u' u) * P'.c (y', v) (t, z') := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t', P.c (y, t') (u, z) * ∑ t, P'.c (y', v) (t, z') * M t t' := by
          simp only [e1, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t, M v t * ∑ t', P.c (y, t') (u, z) * P'.c (y', t) (t', z') := by
          simp only [e2, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The passage of a letter intertwines the slot actions** (Lemma 13.27). -/
theorem slotComm_letter (laws : R.Laws) (a : Fin R.letters) (g : R.Perms) :
    R.SlotComm (R.refPassage laws a) (R.slotAction g) := by
  ext ⟨y', v⟩ ⟨u, y⟩
  rw [mul_kron_one_apply', one_kron_mul_apply]
  exact laws.passage_slotAction a g y' v u y

/-- Every slot action commutes with the slots of the passage of a word. -/
theorem slotComm_word (laws : R.Laws) (g : R.Perms) :
    ∀ w : List (Fin R.letters), R.SlotComm (wordPassage (R.refPassage laws) w) (R.slotAction g)
  | [] => R.slotComm_trivial _
  | a :: w => R.slotComm_cable _ _ _ (R.slotComm_letter laws a g) (slotComm_word laws g w)

/-- The inverse passage commutes with `M` when the passage does. -/
theorem slotComm_cinv (P : RefPassage R.Reg Y L.K) {M : Matrix R.Reg R.Reg L.K}
    (hP : R.SlotComm P M) :
    P.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ M) = (M ⊗ₖ (1 : Matrix Y Y L.K)) * P.cinv := by
  calc P.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ M)
        = P.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ M) * (P.c * P.cinv) := by rw [P.c_cinv, Matrix.mul_one]
    _ = P.cinv * (((1 : Matrix Y Y L.K) ⊗ₖ M) * P.c) * P.cinv := by simp only [Matrix.mul_assoc]
    _ = P.cinv * (P.c * (M ⊗ₖ (1 : Matrix Y Y L.K))) * P.cinv := by rw [SlotComm] at hP; rw [hP]
    _ = (M ⊗ₖ (1 : Matrix Y Y L.K)) * P.cinv := by
          rw [← Matrix.mul_assoc, P.cinv_c, Matrix.one_mul]

/-- The slot actions are invertible. -/
theorem slotAction_mul_inv (laws : R.Laws) (g : R.Perms) :
    R.slotAction g * R.slotAction g⁻¹ = 1 := by
  rw [← laws.slotAction_mul, mul_inv_cancel, laws.slotAction_one]

/-- The slot action of `g⁻¹` times that of `g` is the identity. -/
theorem slotAction_inv_mul (laws : R.Laws) (g : R.Perms) :
    R.slotAction g⁻¹ * R.slotAction g = 1 := by
  rw [← laws.slotAction_mul, inv_mul_cancel, laws.slotAction_one]

/-- The inverse passage of a word commutes with the slot action of `g` on the reference. -/
theorem slotComm_word_cinv (laws : R.Laws) (g : R.Perms) (w : List (Fin R.letters)) :
    (wordPassage (R.refPassage laws) w).cinv *
        ((1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K) ⊗ₖ R.slotAction g) =
      (R.slotAction g ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) *
        (wordPassage (R.refPassage laws) w).cinv :=
  R.slotComm_cinv _ (R.slotComm_word laws g w)

end Comm

section LoopMap

variable {Y W W' : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
  [Fintype W'] [DecidableEq W']

/-- **The loop** `c_Y^{-1}(I_Y ⊗ Z)c_Y : F(Y W) → F(Y W')`. -/
def loopMap (P : RefPassage R.Reg Y L.K) (Z : Matrix (R.Reg × W') (R.Reg × W) L.K) :
    Matrix (R.Reg × (Y × W')) (R.Reg × (Y × W)) L.K :=
  passFirstInv P W' * onSecond Y Z * passFirst P W

/-- Entry `((r, (y', w')), (b, (y, w)))` of the loop map of `P` and `Z` is `∑ y₁, ∑ s, ∑ s', P.cinv
    (r, y') (y₁, s) * Z (s, w') (s', w) * P.c (y₁, s') (b, y)`. -/
theorem loopMap_apply (P : RefPassage R.Reg Y L.K) (Z : Matrix (R.Reg × W') (R.Reg × W) L.K)
    (r : R.Reg) (y' : Y) (w' : W') (b : R.Reg) (y : Y) (w : W) :
    R.loopMap P Z (r, (y', w')) (b, (y, w)) =
      ∑ y₁, ∑ s, ∑ s', P.cinv (r, y') (y₁, s) * Z (s, w') (s', w) * P.c (y₁, s') (b, y) := by
  simp only [loopMap, passFirstInv, onSecond, passFirst, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- `c_Y r_Y(z) = (I ⊗ R_z) c_Y`. -/
theorem c_mul_passRightAct (A : RegAlgebra R.Reg L.K) (P : RefPassage R.Reg Y L.K) (z : R.Reg → L.K) :
    P.c * passRightAct A P z = ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR A z) * P.c := by
  unfold passRightAct
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, P.c_cinv, Matrix.one_mul]

/-- The product `θ ⋆ ψ = Σ_σ r_Y(σ)θ ⊗ ψ(σ, ·)` as a map of `ψ`: `F(W) → F(Y W)`. -/
def catMat (A : RegAlgebra R.Reg L.K) (P : RefPassage R.Reg Y L.K) (θ : R.Reg × Y → L.K) (W : Type)
    [DecidableEq W] : Matrix (R.Reg × (Y × W)) (R.Reg × W) L.K :=
  Matrix.of fun p q => (passRightAct A P (Pi.single q.1 1) *ᵥ θ) (p.1, p.2.1) *
    if p.2.2 = q.2 then 1 else 0

/-- The middle stage of the loop: `c_Y` applied to `θ ⋆ ψ`. -/
def catMid (P : RefPassage R.Reg Y L.K) (θ : R.Reg × Y → L.K) (W : Type) [DecidableEq W] :
    Matrix (Y × (R.Reg × W)) (R.Reg × W) L.K :=
  Matrix.of fun p q => (∑ l, (P.c *ᵥ θ) (p.1, l) * R.mul p.2.1 (l, q.1)) *
    if p.2.2 = q.2 then 1 else 0

/-- Passing the first strand of the concatenation matrix gives the middle concatenation matrix. -/
theorem passFirst_catMat (laws : R.Laws) (P : RefPassage R.Reg Y L.K) (θ : R.Reg × Y → L.K) :
    passFirst P W * R.catMat (R.regAlgebra laws) P θ W = R.catMid P θ W := by
  ext ⟨y', v, w⟩ ⟨σ, w₂⟩
  have h2 : (P.c *ᵥ (passRightAct (R.regAlgebra laws) P (Pi.single σ 1) *ᵥ θ)) (y', v) =
      ∑ l, (P.c *ᵥ θ) (y', l) * R.mul v (l, σ) := by
    rw [Matrix.mulVec_mulVec, R.c_mul_passRightAct (R.regAlgebra laws) P, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, rightMulR, regAlgebra, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [passFirst, catMat, catMid, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply]
  rw [← h2]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A map twisted by `h` acting on the second factor moves past the middle concatenation, acting on the vector by the
slot action of `h`. -/
theorem onSecond_catMid (laws : R.Laws) (P : RefPassage R.Reg Y L.K) (θ : R.Reg × Y → L.K)
    {S : Matrix (R.Reg × W') (R.Reg × W) L.K} {h : R.Perms} (hS : R.Twisted laws h S)
    (hP : R.SlotComm P (R.slotAction h)) :
    onSecond Y S * R.catMid P θ W =
      R.catMid P ((R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ θ) W' * S := by
  ext ⟨y', v', w'⟩ ⟨σ, w⟩
  have hc : P.c *ᵥ ((R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ θ) =
      ((1 : Matrix Y Y L.K) ⊗ₖ R.slotAction h) *ᵥ (P.c *ᵥ θ) := by
    rw [Matrix.mulVec_mulVec, hP, ← Matrix.mulVec_mulVec]
  have hc' : ∀ a, (P.c *ᵥ ((R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ θ)) (y', a) =
      ∑ l, R.slotAction h a l * (P.c *ᵥ θ) (y', l) := by
    intro a
    rw [hc]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have htw : ∀ l, ∑ v, S (v', w') (v, w) * R.mul v (l, σ) =
      ∑ s', (∑ a, R.mul v' (a, s') * R.slotAction h a l) * S (s', w') (σ, w) := by
    intro l
    have h1 := congrFun (congrFun (hS (Pi.single l 1)) (v', w')) (σ, w)
    rw [mul_kron_one_apply', kron_one_mul_apply''] at h1
    simp only [leftMulR_single] at h1
    refine Eq.trans h1 (Finset.sum_congr rfl fun s' _ => ?_)
    simp only [leftMulR, regAlgebra, Matrix.of_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [onSecond, catMid, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
    ite_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [hc']
  calc ∑ v, S (v', w') (v, w) * ∑ l, (P.c *ᵥ θ) (y', l) * R.mul v (l, σ)
        = ∑ l, (P.c *ᵥ θ) (y', l) * ∑ v, S (v', w') (v, w) * R.mul v (l, σ) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ l, (P.c *ᵥ θ) (y', l) * ∑ s', (∑ a, R.mul v' (a, s') * R.slotAction h a l) *
          S (s', w') (σ, w) := by simp only [htw]
    _ = ∑ s', (∑ a, (∑ l, R.slotAction h a l * (P.c *ᵥ θ) (y', l)) * R.mul v' (a, s')) *
          S (s', w') (σ, w) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s' _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Passing the first strand back on the middle concatenation matrix gives the concatenation matrix. -/
theorem passFirstInv_catMid (laws : R.Laws) (P : RefPassage R.Reg Y L.K) (θ : R.Reg × Y → L.K) :
    passFirstInv P W * R.catMid P θ W = R.catMat (R.regAlgebra laws) P θ W := by
  ext ⟨r, y, w⟩ ⟨s, w₂⟩
  have h2 : (passRightAct (R.regAlgebra laws) P (Pi.single s 1) *ᵥ θ) (r, y) =
      ∑ y', ∑ v, P.cinv (r, y) (y', v) * ∑ l, (P.c *ᵥ θ) (y', l) * R.mul v (l, s) := by
    unfold passRightAct
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, rightMulR, regAlgebra, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [passFirstInv, catMat, catMid, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
    h2, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The core loop identity** (Lemma 13.25): the loop of a map twisted by `h` sends `θ ⋆ ψ` to
`(α_h θ) ⋆ Z ψ`. -/
theorem loopMap_catMat (laws : R.Laws) (P : RefPassage R.Reg Y L.K) (θ : R.Reg × Y → L.K)
    {Z : Matrix (R.Reg × W') (R.Reg × W) L.K} {h : R.Perms} (hZ : R.Twisted laws h Z)
    (hP : R.SlotComm P (R.slotAction h)) :
    R.loopMap P Z * R.catMat (R.regAlgebra laws) P θ W =
      R.catMat (R.regAlgebra laws) P ((R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ θ) W' * Z := by
  rw [loopMap, Matrix.mul_assoc, R.passFirst_catMat laws, Matrix.mul_assoc,
    R.onSecond_catMid laws P θ hZ hP, ← Matrix.mul_assoc, R.passFirstInv_catMid laws]

/-- The right action is linear in the acting element. -/
theorem passRightAct_sum (A : RegAlgebra R.Reg L.K) (P : RefPassage R.Reg Y L.K)
    (u : R.Reg → L.K) : ∑ σ, u σ • passRightAct A P (Pi.single σ 1) = passRightAct A P u := by
  have hR : ∑ σ, u σ • rightMulR A (Pi.single σ 1) = rightMulR A u := by
    ext i a
    simp only [Matrix.sum_apply, Matrix.smul_apply, rightMulR, Matrix.of_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  unfold passRightAct
  rw [← hR, kronecker_sum', Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- The right action of the unit is the identity. -/
theorem passRightAct_unit (laws : R.Laws) (P : RefPassage R.Reg Y L.K) :
    passRightAct (R.regAlgebra laws) P R.unit = 1 := by
  have h : rightMulR (R.regAlgebra laws) R.unit = 1 := by
    ext i a
    simp only [rightMulR, regAlgebra, Matrix.of_apply, Matrix.one_apply]
    rw [← laws.mul_unit i a]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  unfold passRightAct
  rw [h, Matrix.one_kronecker_one, Matrix.mul_one, P.cinv_c]

/-- Entries of `(N ⊗ I) φ`. -/
theorem kron_one_mulVec_apply {P P' : Type} [Fintype P'] (N : Matrix P P' L.K)
    (φ : P' × Y → L.K) (p : P) (y : Y) :
    ((N ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ φ) (p, y) = ∑ p', N p p' * φ (p', y) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- `θ ⋆ (1 ⊗ e_w) = θ ⊗ e_w`. -/
theorem catMat_mulVec_unit (laws : R.Laws) (P : RefPassage R.Reg Y L.K) (θ : R.Reg × Y → L.K)
    (w : W) :
    R.catMat (R.regAlgebra laws) P θ W *ᵥ (fun q => R.unit q.1 * if q.2 = w then 1 else 0) =
      fun p => θ (p.1, p.2.1) * if p.2.2 = w then 1 else 0 := by
  funext ⟨r, y, w'⟩
  have key : (∑ σ, R.unit σ • passRightAct (R.regAlgebra laws) P (Pi.single σ 1)) *ᵥ θ = θ := by
    rw [R.passRightAct_sum, R.passRightAct_unit laws, Matrix.one_mulVec]
  have key' := congrFun key (r, y)
  rw [Matrix.sum_mulVec] at key'
  simp only [Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at key'
  rw [Matrix.mulVec, dotProduct]
  simp only [catMat, Matrix.of_apply, Fintype.sum_prod_type]
  have inner : ∀ σ, ∑ w'' : W, (passRightAct (R.regAlgebra laws) P (Pi.single σ 1) *ᵥ θ) (r, y) *
      (if w' = w'' then 1 else 0) * (R.unit σ * if w'' = w then 1 else 0) =
      R.unit σ * (passRightAct (R.regAlgebra laws) P (Pi.single σ 1) *ᵥ θ) (r, y) *
        (if w' = w then 1 else 0) := by
    intro σ
    rw [Finset.sum_eq_single w']
    · simp only [ite_true, mul_one]; ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [Finset.sum_congr rfl fun σ _ => inner σ, ← Finset.sum_mul, key']

/-- Left multiplication passes into the first factor of `θ ⋆ ψ`. -/
theorem leftMul_catMat (laws : R.Laws) (P : RefPassage R.Reg Y L.K)
    (hP : P.PassLeft (R.regAlgebra laws)) (θ : R.Reg × Y → L.K) (x : R.Reg → L.K) :
    (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (Y × W) (Y × W) L.K)) *
        R.catMat (R.regAlgebra laws) P θ W =
      R.catMat (R.regAlgebra laws) P
        ((leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ θ) W := by
  ext ⟨r, y, w⟩ ⟨σ, w₂⟩
  have hc := leftMul_comm_rightAct (R.regAlgebra laws) (R.regAlgebra_assoc laws) P hP x
    (Pi.single σ 1)
  have h : passRightAct (R.regAlgebra laws) P (Pi.single σ 1) *ᵥ
      ((leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ θ) =
      (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ
        (passRightAct (R.regAlgebra laws) P (Pi.single σ 1) *ᵥ θ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc]
  rw [kron_one_mul_apply'']
  simp only [catMat, Matrix.of_apply]
  rw [h, kron_one_mulVec_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `(α_h ⊗ I)(L_x ⊗ I) = (L_{α_h x} ⊗ I)(α_h ⊗ I)`. -/
theorem slotAction_leftMul_kron (laws : R.Laws) (h : R.Perms) (x : R.Reg → L.K) :
    (R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)) *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Y Y L.K)) =
      (leftMulR (R.regAlgebra laws) (R.slotAction h *ᵥ x) ⊗ₖ (1 : Matrix Y Y L.K)) *
        (R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, R.slotAction_leftMul laws]

/-- **The loop of a twisted map is twisted** by the same label. -/
theorem twisted_loopMap (laws : R.Laws) (P : RefPassage R.Reg Y L.K)
    (hP : P.PassLeft (R.regAlgebra laws)) (hS : ∀ g, R.SlotComm P (R.slotAction g))
    {Z : Matrix (R.Reg × W') (R.Reg × W) L.K} {h : R.Perms} (hZ : R.Twisted laws h Z) :
    R.Twisted laws h (R.loopMap P Z) := by
  intro x
  have hθ : ∀ θ : R.Reg × Y → L.K,
      R.loopMap P Z * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (Y × W) (Y × W) L.K)) *
          R.catMat (R.regAlgebra laws) P θ W =
        (leftMulR (R.regAlgebra laws) (R.slotAction h *ᵥ x) ⊗ₖ
            (1 : Matrix (Y × W') (Y × W') L.K)) *
          R.loopMap P Z * R.catMat (R.regAlgebra laws) P θ W := by
    intro θ
    rw [Matrix.mul_assoc, R.leftMul_catMat laws P hP, R.loopMap_catMat laws P _ hZ (hS h),
      Matrix.mul_assoc, R.loopMap_catMat laws P _ hZ (hS h), ← Matrix.mul_assoc,
      R.leftMul_catMat laws P hP, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      R.slotAction_leftMul_kron laws]
  ext ⟨r, y', w'⟩ ⟨b, y, w⟩
  have hcol := congrArg (fun M => (M *ᵥ (fun q => R.unit q.1 * if q.2 = w then 1 else 0)) (r, (y', w')))
    (hθ (Pi.single (b, y) 1))
  simp only [← Matrix.mulVec_mulVec, R.catMat_mulVec_unit laws] at hcol
  have e : (fun p : R.Reg × (Y × W) => (Pi.single (b, y) 1 : R.Reg × Y → L.K) (p.1, p.2.1) *
      if p.2.2 = w then 1 else 0) = Pi.single (b, (y, w)) 1 := by
    funext ⟨b', y'', w''⟩
    simp only [Pi.single_apply, Prod.mk.injEq]
    by_cases h1 : b' = b <;> by_cases h2 : y'' = y <;> by_cases h3 : w'' = w <;> simp [h1, h2, h3]
  rw [e, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hcol
  exact hcol

end LoopMap

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
