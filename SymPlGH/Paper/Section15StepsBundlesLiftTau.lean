module

public import SymPlGH.Paper.Section15StepsBundlesLongLeft
public import SymPlGH.Paper.Section15StepsBundlesLongLift
public import SymPlGH.Paper.Section15StepsBundlesLaws

/-!
# Section 15.11, Lemma 15.56: the further lists act on the lift from the left through a passage

Lemma 15.56, proof (i) and (v): an element `ρ` of the list algebra `ℛ` of the further lists acts from the left on a
wire `W ⊗ ℛ` *through a passage* `Ψ : ℛ ⊗ W → W ⊗ ℛ`: it is carried through `W` by `Ψ` and then multiplied with the
factor `ℛ` (`passLeftAct`). On `𝒩' ⊗ Y`, carried by `Γ`, the left action of `1 ⊗ ρ` is the action through the
passage `Φ_Y` of `ℛ` through `𝒩 ⊗ Y` (`longOut_adjLeft_tailVec`).

* `passLeftAct`: `ρ ↦ (1 ⊗ m)(Ψ ⊗ 1)(ρ ⊗ ·)`;
* `passLeftAct_unit`: the passage is read off from the action on `W ⊗ 1`;
* `passLeftAct_compress`: compression by an isometry whose range projection commutes with the passage;
* `longOut_adjLeft_tailVec`: `Γ l(1 ⊗ ρ) = (action through Φ_Y) Γ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {W L R : Type} [Fintype W] [DecidableEq W] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- **The left action of `ℛ` on `W ⊗ ℛ` through a passage** `Ψ : ℛ ⊗ W → W ⊗ ℛ`: the element `ρ` is carried through
`W` by `Ψ`, then multiplied with the factor `ℛ` from the left. -/
def passLeftAct (m : Matrix R (R × R) ℂ) (Ψ : Matrix (W × R) (R × W) ℂ) (ρ : R → ℂ) : Matrix (W × R) (W × R) ℂ :=
  Matrix.of fun p q => ∑ a, ∑ b, m p.2 (b, q.2) * Ψ (p.1, b) (a, q.1) * ρ a

theorem sum_mul_single_tau (f : R → ℂ) (a' : R) : ∑ a, f a * (Pi.single a' (1 : ℂ) : R → ℂ) a = f a' := by
  simp [Pi.single_apply]

/-- The entries of the action of `δ_a` through `Ψ`. -/
theorem passLeftAct_single_apply (m : Matrix R (R × R) ℂ) (Ψ : Matrix (W × R) (R × W) ℂ) (a : R) (p q : W × R) :
    passLeftAct m Ψ (Pi.single a 1) p q = ∑ b, m p.2 (b, q.2) * Ψ (p.1, b) (a, q.1) := by
  simp only [passLeftAct, of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => sum_mul_single_tau _ a

/-- **The passage is read off from the action on `W ⊗ 1`**: for a product with a unit on the right,
`∑_{r'} (action of δ_a)((w, b), (w', r')) = Ψ((w, b), (a, w'))`. -/
theorem passLeftAct_unit (m : Matrix R (R × R) ℂ) (hu : ∀ z x : R, ∑ y, m z (x, y) = if z = x then 1 else 0)
    (Ψ : Matrix (W × R) (R × W) ℂ) (a : R) (w w' : W) (b : R) :
    ∑ r', passLeftAct m Ψ (Pi.single a 1) (w, b) (w', r') = Ψ (w, b) (a, w') := by
  simp only [passLeftAct_single_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hu, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The action through `Ψ` is linear in `ρ`: it is `∑_a ρ(a)` times the action of `δ_a`. -/
theorem passLeftAct_expand (m : Matrix R (R × R) ℂ) (Ψ : Matrix (W × R) (R × W) ℂ) (ρ : R → ℂ) :
    passLeftAct m Ψ ρ = ∑ a, ρ a • passLeftAct m Ψ (Pi.single a 1) := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, passLeftAct_single_apply]
  simp only [passLeftAct, of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **Commutation of the passage with a projection, from the commutation of the actions**: if the action of every
`ρ` through `Ψ` commutes with `Q ⊗ 1`, then `(Q ⊗ 1) Ψ = Ψ (1 ⊗ Q)`. -/
theorem passLeftAct_comm_of (m : Matrix R (R × R) ℂ) (hu : ∀ z x : R, ∑ y, m z (x, y) = if z = x then 1 else 0)
    (Ψ : Matrix (W × R) (R × W) ℂ) (Q : Matrix W W ℂ)
    (h : ∀ ρ, (Q ⊗ₖ (1 : Matrix R R ℂ)) * passLeftAct m Ψ ρ = passLeftAct m Ψ ρ * (Q ⊗ₖ (1 : Matrix R R ℂ))) :
    (Q ⊗ₖ (1 : Matrix R R ℂ)) * Ψ = Ψ * ((1 : Matrix R R ℂ) ⊗ₖ Q) := by
  ext ⟨w, b⟩ ⟨a, w'⟩
  have e := h (Pi.single a 1)
  have e2 : ∑ r', ((Q ⊗ₖ (1 : Matrix R R ℂ)) * passLeftAct m Ψ (Pi.single a 1)) (w, b) (w', r') =
      ∑ r', (passLeftAct m Ψ (Pi.single a 1) * (Q ⊗ₖ (1 : Matrix R R ℂ))) (w, b) (w', r') := by rw [e]
  have l1 : ∀ r', ((Q ⊗ₖ (1 : Matrix R R ℂ)) * passLeftAct m Ψ (Pi.single a 1)) (w, b) (w', r') =
      ∑ w₁, Q w w₁ * passLeftAct m Ψ (Pi.single a 1) (w₁, b) (w', r') := by
    intro r'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have l2 : ∀ r', (passLeftAct m Ψ (Pi.single a 1) * (Q ⊗ₖ (1 : Matrix R R ℂ))) (w, b) (w', r') =
      ∑ w₁, passLeftAct m Ψ (Pi.single a 1) (w, b) (w₁, r') * Q w₁ w' := by
    intro r'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  simp only [l1, l2] at e2
  rw [Finset.sum_comm, Finset.sum_comm (f := fun r' w₁ => passLeftAct m Ψ (Pi.single a 1) (w, b) (w₁, r') * Q w₁ w')]
    at e2
  simp only [← Finset.mul_sum, ← Finset.sum_mul, passLeftAct_unit m hu] at e2
  have r1 : ((Q ⊗ₖ (1 : Matrix R R ℂ)) * Ψ) (w, b) (a, w') = ∑ x, Q w x * Ψ (x, b) (a, w') := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have r2 : (Ψ * ((1 : Matrix R R ℂ) ⊗ₖ Q)) (w, b) (a, w') = ∑ x, Ψ (w, b) (a, x) * Q x w' := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single a]
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp
    · intro a' ha'
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [Matrix.one_apply, ha']
  rw [r1, r2, e2]

/-- Four sums reordered. -/
theorem tauSum4a {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ p : A × B × C × D, f p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ d, ∑ b, ∑ a, f a b c d = ∑ p : C × D × B × A, f p.2.2.2 p.2.2.1 p.1 p.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.1, p.2.2.2, p.2.1, p.1)
      invFun := fun p => (p.2.2.2, p.2.2.1, p.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl


/-- **The compression of the action through a passage**: the action through `Ψ`, compressed by `i ⊗ 1`, is the
action through the compression `τ = (i^* ⊗ 1) Ψ (1 ⊗ i)`. -/
theorem passLeftAct_compress (m : Matrix R (R × R) ℂ) (Ψ : Matrix (W × R) (R × W) ℂ) (i : Matrix W L ℂ) (ρ : R → ℂ) :
    (i ⊗ₖ (1 : Matrix R R ℂ))ᴴ * passLeftAct m Ψ ρ * (i ⊗ₖ (1 : Matrix R R ℂ)) =
      passLeftAct m ((iᴴ ⊗ₖ (1 : Matrix R R ℂ)) * Ψ * ((1 : Matrix R R ℂ) ⊗ₖ i)) ρ := by
  ext ⟨l, r⟩ ⟨l', r'⟩
  simp only [passLeftAct, of_apply, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kroneckerMap_apply,
    Matrix.one_apply, apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine (tauSum4a _).trans ?_
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- **The compression of a passage** by an isometry `i : L → W`: `τ = (i^* ⊗ 1) Ψ (1 ⊗ i) : ℛ ⊗ L → L ⊗ ℛ`. -/
def compressThrough (Ψ : Matrix (W × R) (R × W) ℂ) (i : Matrix W L ℂ) : Matrix (L × R) (R × L) ℂ :=
  (iᴴ ⊗ₖ (1 : Matrix R R ℂ)) * Ψ * ((1 : Matrix R R ℂ) ⊗ₖ i)

theorem compressThrough_apply (Ψ : Matrix (W × R) (R × W) ℂ) (i : Matrix W L ℂ) (l l' : L) (b a : R) :
    compressThrough Ψ i (l, b) (a, l') = ∑ w, ∑ w', star (i w l) * Ψ (w, b) (a, w') * i w' l' := by
  simp only [compressThrough, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **The compression of a unitary passage that commutes with the range projection is unitary.** -/
theorem compressThrough_unitary (Ψ : Matrix (W × R) (R × W) ℂ) (i : Matrix W L ℂ) (hi : iᴴ * i = 1)
    (hc : ((i * iᴴ) ⊗ₖ (1 : Matrix R R ℂ)) * Ψ = Ψ * ((1 : Matrix R R ℂ) ⊗ₖ (i * iᴴ)))
    (hu : Ψ * Ψᴴ = 1 ∧ Ψᴴ * Ψ = 1) :
    compressThrough Ψ i * (compressThrough Ψ i)ᴴ = 1 ∧ (compressThrough Ψ i)ᴴ * compressThrough Ψ i = 1 := by
  have hcs : Ψᴴ * ((i * iᴴ) ⊗ₖ (1 : Matrix R R ℂ)) = ((1 : Matrix R R ℂ) ⊗ₖ (i * iᴴ)) * Ψᴴ := by
    have := congrArg conjTranspose hc
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose] using this
  constructor
  · calc compressThrough Ψ i * (compressThrough Ψ i)ᴴ
        = (iᴴ ⊗ₖ (1 : Matrix R R ℂ)) * (Ψ * ((1 : Matrix R R ℂ) ⊗ₖ (i * iᴴ)) * Ψᴴ) * (i ⊗ₖ (1 : Matrix R R ℂ)) := by
          simp only [compressThrough, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
            conjTranspose_conjTranspose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc ((1 : Matrix R R ℂ) ⊗ₖ i), ← mul_kronecker_mul, Matrix.one_mul]
      _ = (iᴴ ⊗ₖ (1 : Matrix R R ℂ)) * ((i * iᴴ) ⊗ₖ (1 : Matrix R R ℂ)) * (i ⊗ₖ (1 : Matrix R R ℂ)) := by
          rw [← hc, Matrix.mul_assoc _ Ψ, hu.1, Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by
          rw [← mul_kronecker_mul, ← mul_kronecker_mul]
          simp only [Matrix.mul_one, Matrix.one_mul]
          rw [show iᴴ * (i * iᴴ) * i = 1 by rw [← Matrix.mul_assoc, hi, Matrix.one_mul, hi], one_kronecker_one]
  · calc (compressThrough Ψ i)ᴴ * compressThrough Ψ i
        = ((1 : Matrix R R ℂ) ⊗ₖ iᴴ) * (Ψᴴ * ((i * iᴴ) ⊗ₖ (1 : Matrix R R ℂ)) * Ψ) * ((1 : Matrix R R ℂ) ⊗ₖ i) := by
          simp only [compressThrough, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
            conjTranspose_conjTranspose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (i ⊗ₖ (1 : Matrix R R ℂ)), ← mul_kronecker_mul, Matrix.one_mul]
      _ = ((1 : Matrix R R ℂ) ⊗ₖ iᴴ) * ((1 : Matrix R R ℂ) ⊗ₖ (i * iᴴ)) * ((1 : Matrix R R ℂ) ⊗ₖ i) := by
          rw [hcs, Matrix.mul_assoc _ Ψᴴ, hu.2, Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by
          rw [← mul_kronecker_mul, ← mul_kronecker_mul]
          simp only [Matrix.mul_one, Matrix.one_mul]
          rw [show iᴴ * (i * iᴴ) * i = 1 by rw [← Matrix.mul_assoc, hi, Matrix.one_mul, hi], one_kronecker_one]

/-- The first condition of (13.passage), the unit of `ℛ` carried across, in entries. -/
theorem matrixPassNatural_unit_iff (P : Matrix (W × R) (R × W) ℂ) (u : Matrix R Unit ℂ) :
    MatrixPassNatural unitCarrierPassage P u ↔
      ∀ (w : W) (r : R) (w' : W), ∑ a, P (w, r) (a, w') * u a () = if w = w' then u r () else 0 := by
  unfold MatrixPassNatural
  constructor
  · intro h w r w'
    have e := congrFun (congrFun h (w, r)) ((), w')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, unitCarrierPassage,
      submatrix_apply, Fintype.univ_unit, Finset.sum_singleton, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    rw [e]
  · intro h
    ext ⟨w, r⟩ ⟨_, w'⟩
    have e := h w r w'
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, unitCarrierPassage,
      submatrix_apply, Fintype.univ_unit, Finset.sum_singleton, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [e]

/-- **The compression carries the unit across** if the passage does. -/
theorem compressThrough_unit (Ψ : Matrix (W × R) (R × W) ℂ) (i : Matrix W L ℂ) (hi : iᴴ * i = 1)
    (u : Matrix R Unit ℂ) (h : MatrixPassNatural unitCarrierPassage Ψ u) :
    MatrixPassNatural unitCarrierPassage (compressThrough Ψ i) u := by
  rw [matrixPassNatural_unit_iff] at h ⊢
  intro l r l'
  have hi' := congrFun (congrFun hi l) l'
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at hi'
  simp only [compressThrough_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ w, ∑ a, ∑ w', star (i w l) * Ψ (w, r) (a, w') * i w' l' * u a ()
      = ∑ w, ∑ w', star (i w l) * (∑ a, Ψ (w, r) (a, w') * u a ()) * i w' l' := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ w, star (i w l) * i w l' * u r () := by
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [h, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        ring
    _ = _ := by
        rw [← Finset.sum_mul, hi']
        split_ifs <;> simp

/-- The second condition of (13.passage) for the product `m` of `ℛ`, in entries:
`∑_a P((w, r), (a, w')) m(a, (r₁, r₂)) = ∑_{c₁, c₂, w₂} m(r, (c₁, c₂)) P((w, c₁), (r₁, w₂)) P((w₂, c₂), (r₂, w'))`. -/
theorem matrixPassNatural_mul_iff (P : Matrix (W × R) (R × W) ℂ) (m : Matrix R (R × R) ℂ) :
    MatrixPassNatural (successiveCablePassage P P) P m ↔
      ∀ (w w' : W) (r r₁ r₂ : R), ∑ a, P (w, r) (a, w') * m a (r₁, r₂) =
        ∑ c₁, ∑ c₂, ∑ w₂, m r (c₁, c₂) * P (w, c₁) (r₁, w₂) * P (w₂, c₂) (r₂, w') := by
  unfold MatrixPassNatural
  have key : ∀ (w w' : W) (r r₁ r₂ : R),
      (P * (m ⊗ₖ (1 : Matrix W W ℂ))) (w, r) ((r₁, r₂), w') = ∑ a, P (w, r) (a, w') * m a (r₁, r₂) ∧
      (((1 : Matrix W W ℂ) ⊗ₖ m) * successiveCablePassage P P) (w, r) ((r₁, r₂), w') =
        ∑ c₁, ∑ c₂, ∑ w₂, m r (c₁, c₂) * P (w, c₁) (r₁, w₂) * P (w₂, c₂) (r₂, w') := by
    intro w w' r r₁ r₂
    constructor
    · simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        successiveCablePassage, passageBlock, Finset.mul_sum]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        ring
  constructor
  · intro h w w' r r₁ r₂
    have e := congrFun (congrFun h (w, r)) ((r₁, r₂), w')
    rw [(key w w' r r₁ r₂).1, (key w w' r r₁ r₂).2] at e
    exact e
  · intro h
    ext ⟨w, r⟩ ⟨⟨r₁, r₂⟩, w'⟩
    rw [(key w w' r r₁ r₂).1, (key w w' r r₁ r₂).2]
    exact h w w' r r₁ r₂

/-- The blocks of the compression are the compressed blocks. -/
theorem passageBlock_compressThrough (Ψ : Matrix (W × R) (R × W) ℂ) (i : Matrix W L ℂ) (c a : R) :
    passageBlock (compressThrough Ψ i) c a = iᴴ * passageBlock Ψ c a * i := by
  ext l l'
  simp only [passageBlock, compressThrough_apply, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The second condition of (13.passage) for the product `m`, on the blocks of the passage. -/
theorem matrixPassNatural_mul_iff_block (P : Matrix (W × R) (R × W) ℂ) (m : Matrix R (R × R) ℂ) :
    MatrixPassNatural (successiveCablePassage P P) P m ↔
      ∀ (r r₁ r₂ : R), ∑ a, m a (r₁, r₂) • passageBlock P r a =
        ∑ c₁, ∑ c₂, m r (c₁, c₂) • (passageBlock P c₁ r₁ * passageBlock P c₂ r₂) := by
  rw [matrixPassNatural_mul_iff]
  constructor
  · intro h r r₁ r₂
    ext w w'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, passageBlock, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun a _ => mul_comm _ _, h w w' r r₁ r₂]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · intro h w w' r r₁ r₂
    have e := congrFun (congrFun (h r r₁ r₂) w) w'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, passageBlock, Matrix.mul_apply, Finset.mul_sum] at e
    rw [Finset.sum_congr rfl fun a _ => mul_comm _ _, e]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The compression satisfies the second condition of (13.passage)** if the passage does and commutes with the
range projection. -/
theorem compressThrough_mul (Ψ : Matrix (W × R) (R × W) ℂ) (i : Matrix W L ℂ) (hi : iᴴ * i = 1)
    (hc : ((i * iᴴ) ⊗ₖ (1 : Matrix R R ℂ)) * Ψ = Ψ * ((1 : Matrix R R ℂ) ⊗ₖ (i * iᴴ)))
    (m : Matrix R (R × R) ℂ) (h : MatrixPassNatural (successiveCablePassage Ψ Ψ) Ψ m) :
    MatrixPassNatural (successiveCablePassage (compressThrough Ψ i) (compressThrough Ψ i)) (compressThrough Ψ i) m := by
  rw [matrixPassNatural_mul_iff_block] at h ⊢
  have hb : ∀ c a : R, (i * iᴴ) * passageBlock Ψ c a = passageBlock Ψ c a * (i * iᴴ) := by
    intro c a
    ext w w'
    have e := congrFun (congrFun hc (w, c)) (a, w')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at e
    simp only [passageBlock, Matrix.mul_apply]
    exact e
  intro r r₁ r₂
  simp only [passageBlock_compressThrough]
  have mid : ∀ c₁ c₂ : R, iᴴ * passageBlock Ψ c₁ r₁ * i * (iᴴ * passageBlock Ψ c₂ r₂ * i) =
      iᴴ * (passageBlock Ψ c₁ r₁ * passageBlock Ψ c₂ r₂) * i := by
    intro c₁ c₂
    calc iᴴ * passageBlock Ψ c₁ r₁ * i * (iᴴ * passageBlock Ψ c₂ r₂ * i)
        = iᴴ * (passageBlock Ψ c₁ r₁ * (i * iᴴ)) * passageBlock Ψ c₂ r₂ * i := by
          simp only [Matrix.mul_assoc]
      _ = iᴴ * (i * iᴴ) * passageBlock Ψ c₁ r₁ * passageBlock Ψ c₂ r₂ * i := by
          rw [← hb]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← Matrix.mul_assoc iᴴ i, hi, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  simp only [mid]
  calc ∑ a, m a (r₁, r₂) • (iᴴ * passageBlock Ψ r a * i) = iᴴ * (∑ a, m a (r₁, r₂) • passageBlock Ψ r a) * i := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = iᴴ * (∑ c₁, ∑ c₂, m r (c₁, c₂) • (passageBlock Ψ c₁ r₁ * passageBlock Ψ c₂ r₂)) * i := by rw [h r r₁ r₂]
    _ = _ := by simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

end Generic

/-- Six sums, the second last. -/
theorem tauSum6a {A B C D F G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G]
    (f : A → B → C → D → F → G → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ a, ∑ c, ∑ d, ∑ e, ∑ g, ∑ b, f a b c d e g := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ p : A × B × C × D × F × G, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ a, ∑ c, ∑ d, ∑ e, ∑ g, ∑ b, f a b c d e g = ∑ p : A × C × D × F × G × B, f p.1 p.2.2.2.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, p.2.1)
      invFun := fun p => (p.1, p.2.2.2.2.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Eight sums, the first and third last. -/
theorem tauSum8a {A B C D F G I L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I] [Fintype L]
    (f : A → B → C → D → F → G → I → L → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, f a b c d e g i l = ∑ b, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, ∑ a, ∑ c, f a b c d e g i l := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, f a b c d e g i l = ∑ p : A × B × C × D × F × G × I × L, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ b, ∑ d, ∑ e, ∑ g, ∑ i, ∑ l, ∑ a, ∑ c, f a b c d e g i l = ∑ p : B × D × F × G × I × L × A × C, f p.2.2.2.2.2.2.1 p.1 p.2.2.2.2.2.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.1, p.2.2.1)
      invFun := fun p => (p.2.2.2.2.2.2.1, p.1, p.2.2.2.2.2.2.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Four sums, the first last. -/
theorem tauSum4b {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ p : A × B × C × D, f p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ b, ∑ c, ∑ d, ∑ a, f a b c d = ∑ p : B × C × D × A, f p.2.2.2 p.1 p.2.1 p.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.1, p.2.2.1, p.2.2.2, p.1)
      invFun := fun p => (p.2.2.2, p.1, p.2.1, p.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl


/-- Six sums, the second and the last exchanged. -/
theorem tauSum6b {A B C D F G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G]
    (f : A → B → C → D → F → G → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ a, ∑ g, ∑ c, ∑ d, ∑ e, ∑ b, f a b c d e g := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g = ∑ p : A × B × C × D × F × G, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ a, ∑ g, ∑ c, ∑ d, ∑ e, ∑ b, f a b c d e g = ∑ p : A × G × C × D × F × B, f p.1 p.2.2.2.2.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.1, p.2.2.2.2.2, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.1)
      invFun := fun p => (p.1, p.2.2.2.2.2, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl


section Scalar

variable {H N R : Type} [Fintype H] [DecidableEq H] [Fintype N] [DecidableEq N] [Fintype R] [DecidableEq R]

/-- **The left action of `ℛ` carried by the embedding, in entries** (proof of Lemma 15.56, (v)): the product of `ℛ`
acting after the passage through `H`, against the embedding which splits the further list and carries one factor
back through `N`, equals the embedding followed by the action through the passage through `H ⊗ N`; by the Frobenius
law, the product law of `Φ_N` read leftwards and its unitarity. -/
theorem embed_passLeft_scalar (ΦH : Matrix (H × R) (R × H) ℂ) (ΦN : Matrix (N × R) (R × N) ℂ)
    (m : Matrix R (R × R) ℂ)
    (hF : ∀ x' y' x y : R, ∑ b, m x' (x, b) * star (m y (b, y')) = ∑ c, star (m c (x', y')) * m c (x, y))
    (hL : LeftProductLaw ΦN m) (hN : ΦNᴴ * ΦN = 1) (ρ : R → ℂ) (h h' : H) (r₁ r₂ r : R) (n n' : N) :
    ∑ r₀, (∑ a, ∑ b, m r₁ (b, r₀) * ΦH (h, b) (a, h') * ρ a) * (∑ z, star (ΦN (n', z) (r₀, n)) * star (m r (z, r₂))) =
      ∑ n₀, ∑ r₀, (∑ z, star (ΦN (n₀, z) (r₁, n)) * star (m r₀ (z, r₂))) *
        (∑ a, ∑ b, m r₀ (b, r) * (∑ v, ΦH (h, v) (a, h') * ΦN (n₀, b) (v, n')) * ρ a) := by
  have hNe : ∀ (a₁ v : R) (n₄ : N), ∑ n₀, ∑ b, star (ΦN (n₀, b) (a₁, n₄)) * ΦN (n₀, b) (v, n') =
      if a₁ = v ∧ n₄ = n' then 1 else 0 := by
    intro a₁ v n₄
    have e := congrFun (congrFun hN (a₁, n₄)) (v, n')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] at e
    exact e
  symm
  calc ∑ n₀, ∑ r₀, (∑ z, star (ΦN (n₀, z) (r₁, n)) * star (m r₀ (z, r₂))) *
        (∑ a, ∑ b, m r₀ (b, r) * (∑ v, ΦH (h, v) (a, h') * ΦN (n₀, b) (v, n')) * ρ a)
      = ∑ n₀, ∑ r₀, ∑ a, ∑ b, ∑ v, ∑ z, star (ΦN (n₀, z) (r₁, n)) * (star (m r₀ (z, r₂)) * m r₀ (b, r)) *
          (ΦH (h, v) (a, h') * ΦN (n₀, b) (v, n') * ρ a) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ n₀, ∑ z, ∑ a, ∑ b, ∑ v, star (ΦN (n₀, z) (r₁, n)) * (∑ r₀, star (m r₀ (z, r₂)) * m r₀ (b, r)) *
          (ΦH (h, v) (a, h') * ΦN (n₀, b) (v, n') * ρ a) := by
        rw [tauSum6b]
        simp only [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ n₀, ∑ z, ∑ a, ∑ b, ∑ v, star (ΦN (n₀, z) (r₁, n)) * (∑ b', m z (b, b') * star (m r (b', r₂))) *
          (ΦH (h, v) (a, h') * ΦN (n₀, b) (v, n') * ρ a) := by
        simp only [hF]
    _ = ∑ n₀, ∑ a, ∑ b, ∑ v, ∑ b', ∑ z, star (ΦN (n₀, z) (r₁, n)) * m z (b, b') *
          (star (m r (b', r₂)) * ΦH (h, v) (a, h') * ΦN (n₀, b) (v, n') * ρ a) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [tauSum6a]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ n₀, ∑ a, ∑ b, ∑ v, ∑ b', (∑ a₁, ∑ b₂, ∑ n₄, m r₁ (a₁, b₂) * star (ΦN (n₀, b) (a₁, n₄)) *
          star (ΦN (n₄, b') (b₂, n))) * (star (m r (b', r₂)) * ΦH (h, v) (a, h') * ΦN (n₀, b) (v, n') * ρ a) := by
        refine Finset.sum_congr rfl fun n₀ _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun b' _ => ?_
        rw [← hL r₁ n n₀ b b', Finset.sum_mul]
    _ = ∑ a, ∑ v, ∑ b', ∑ a₁, ∑ b₂, ∑ n₄, (∑ n₀, ∑ b, star (ΦN (n₀, b) (a₁, n₄)) * ΦN (n₀, b) (v, n')) *
          (m r₁ (a₁, b₂) * star (ΦN (n₄, b') (b₂, n)) * star (m r (b', r₂)) * ΦH (h, v) (a, h') * ρ a) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [tauSum8a]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, ∑ v, ∑ b', ∑ b₂, m r₁ (v, b₂) * star (ΦN (n', b') (b₂, n)) * star (m r (b', r₂)) *
          ΦH (h, v) (a, h') * ρ a := by
        simp only [hNe, ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = _ := by
        symm
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [tauSum4a]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

end Scalar

section EmbedLeft

variable (F : CodeFamily Bool) {P : ℕ} (t : Fin P → Bool)
  {Xo Hh Mm Hh' Mm' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Hh] [DecidableEq Hh] [Fintype Mm] [DecidableEq Mm]
  [Fintype Hh'] [DecidableEq Hh'] [Fintype Mm'] [DecidableEq Mm']

/-- **The passage of the further lists through `X ⊗ H ⊗ M`** (proof of Lemma 15.56, (v)): `ℛ` passes `H` (by `Φ_H`)
and then `X ⊗ M` (by `Φ_N`), in the coordinates `X ⊗ (H ⊗ M)` of the space of the lift. -/
def besidePass (ΦH : Matrix (Hh × F.Tup t) (F.Tup t × Hh) ℂ) (ΦN : Matrix ((Xo × Mm) × F.Tup t) (F.Tup t × (Xo × Mm)) ℂ) :
    Matrix ((Xo × (Hh × Mm)) × F.Tup t) (F.Tup t × (Xo × (Hh × Mm))) ℂ :=
  Matrix.of fun p q => ∑ v, ΦH (p.1.2.1, v) (q.1, q.2.2.1) * ΦN ((p.1.1, p.1.2.2), p.2) (v, (q.2.1, q.2.2.2))

/-- The entries of the embedding before `Γ`: the further list splits by the coproduct and its first factor passes
back through `X ⊗ M`. -/
theorem longEmbed_core_apply (qXM : Matrix (F.Tup t × (Xo × Mm)) ((Xo × Mm) × F.Tup t) ℂ) (x x' : Xo) (h h' : Hh)
    (mm m' : Mm) (r₁ r₂ r : F.Tup t) :
    (((1 : Matrix Hh Hh ℂ) ⊗ₖ (qXM ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))).submatrix
        (longEmbedEquivOut Xo Hh Mm (F.Tup t)) (longEmbedEquivIn Xo Hh Mm (F.Tup t)) *
      ((1 : Matrix (Xo × (Hh × Mm)) (Xo × (Hh × Mm)) ℂ) ⊗ₖ (F.frameMul t)ᴴ)) (x, ((h, r₁), (mm, r₂)))
        ((x', (h', m')), r) =
      if h = h' then ∑ z, qXM (r₁, (x, mm)) ((x', m'), z) * star (F.frameMul t r (z, r₂)) else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [submatrix_apply, kroneckerMap_apply, Matrix.one_apply, longEmbedEquivOut, longEmbedEquivIn, Equiv.coe_fn_mk,
    conjTranspose_apply, Fintype.sum_prod_type, Prod.mk.injEq]
  simp only [ite_and, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The embedding carries the left action of `ℛ` through `Φ_H` to the action through the passage through
`X ⊗ H ⊗ M`** (proof of Lemma 15.56, (v)): if `Γ_H` carries the left action `L_H` of `1 ⊗ ρ` on `H'` to the action
through `Φ_H`, and `Φ_N` (the passage of `ℛ` through `X ⊗ M`, whose inverse `q_{XM} = Φ_N^*` enters the embedding) is
unitary with the product law read leftwards, then
`(1 ⊗ L_H ⊗ 1) J = J (action of ρ through the passage of ℛ through X ⊗ H ⊗ M)`. -/
theorem longEmbed_passLeft (ΦN : Matrix ((Xo × Mm) × F.Tup t) (F.Tup t × (Xo × Mm)) ℂ)
    (Γh : Matrix (Hh × F.Tup t) Hh' ℂ) (Γm : Matrix (Mm × F.Tup t) Mm' ℂ) (Lh : Matrix Hh' Hh' ℂ)
    (ΦH : Matrix (Hh × F.Tup t) (F.Tup t × Hh) ℂ) (ρ : F.Tup t → ℂ)
    (hh : Γh * Lh = passLeftAct (F.frameMul t) ΦH ρ * Γh) (hhu : Γhᴴ * Γh = 1) (hhu' : Γh * Γhᴴ = 1)
    (hL : LeftProductLaw ΦN (F.frameMul t)) (hN : ΦNᴴ * ΦN = 1) :
    ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Lh ⊗ₖ (1 : Matrix Mm' Mm' ℂ))) * longEmbed F t ΦNᴴ Γh Γm =
      longEmbed F t ΦNᴴ Γh Γm * passLeftAct (F.frameMul t) (besidePass F t ΦH ΦN) ρ := by
  have hh' : Lh * Γhᴴ = Γhᴴ * passLeftAct (F.frameMul t) ΦH ρ := by
    calc Lh * Γhᴴ = Γhᴴ * (Γh * Lh) * Γhᴴ := by rw [← Matrix.mul_assoc, hhu, Matrix.one_mul]
      _ = Γhᴴ * passLeftAct (F.frameMul t) ΦH ρ := by
          rw [hh, Matrix.mul_assoc, Matrix.mul_assoc, hhu', Matrix.mul_one]
  set A := (1 : Matrix Xo Xo ℂ) ⊗ₖ (Γhᴴ ⊗ₖ Γmᴴ) with hAdef
  set B := ((1 : Matrix Hh Hh ℂ) ⊗ₖ (ΦNᴴ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))).submatrix
      (longEmbedEquivOut Xo Hh Mm (F.Tup t)) (longEmbedEquivIn Xo Hh Mm (F.Tup t)) with hBdef
  set C := (1 : Matrix (Xo × (Hh × Mm)) (Xo × (Hh × Mm)) ℂ) ⊗ₖ (F.frameMul t)ᴴ with hCdef
  set Y := (1 : Matrix Xo Xo ℂ) ⊗ₖ (passLeftAct (F.frameMul t) ΦH ρ ⊗ₖ (1 : Matrix (Mm × F.Tup t) (Mm × F.Tup t) ℂ)) with hYdef
  have hA : ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Lh ⊗ₖ (1 : Matrix Mm' Mm' ℂ))) * A = A * Y := by
    rw [hAdef, hYdef]
    simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hh']
  have core : Y * (B * C) = B * C * passLeftAct (F.frameMul t) (besidePass F t ΦH ΦN) ρ := by
    ext ⟨x, ⟨h, r₁⟩, ⟨mm, r₂⟩⟩ ⟨⟨x', h', m'⟩, r⟩
    have e := embed_passLeft_scalar ΦH ΦN (F.frameMul t) (frameMul_frobeniusLaw_all F t) hL hN ρ h h' r₁ r₂ r
      (x, mm) (x', m')
    rw [Fintype.sum_prod_type] at e
    have lhs : (Y * (B * C)) (x, ((h, r₁), (mm, r₂))) ((x', (h', m')), r) =
        ∑ r₀, (∑ a, ∑ b, F.frameMul t r₁ (b, r₀) * ΦH (h, b) (a, h') * ρ a) *
          (∑ z, star (ΦN ((x', m'), z) (r₀, (x, mm))) * star (F.frameMul t r (z, r₂))) := by
      rw [Matrix.mul_apply]
      simp only [Fintype.sum_prod_type, hBdef, hCdef, longEmbed_core_apply, hYdef, kroneckerMap_apply, Matrix.one_apply,
        conjTranspose_apply]
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.injEq, ite_and]
      simp only [passLeftAct, of_apply, mul_one]
    have rhs : (B * C * passLeftAct (F.frameMul t) (besidePass F t ΦH ΦN) ρ) (x, ((h, r₁), (mm, r₂)))
        ((x', (h', m')), r) =
        ∑ x₀, ∑ m₀, ∑ r₀, (∑ z, star (ΦN ((x₀, m₀), z) (r₁, (x, mm))) * star (F.frameMul t r₀ (z, r₂))) *
          (∑ a, ∑ b, F.frameMul t r₀ (b, r) * (∑ v, ΦH (h, v) (a, h') * ΦN ((x₀, m₀), b) (v, (x', m'))) * ρ a) := by
      rw [Matrix.mul_apply]
      simp only [Fintype.sum_prod_type, hBdef, hCdef, longEmbed_core_apply, conjTranspose_apply]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_ite_irrel, Finset.sum_const_zero]
      simp only [passLeftAct, besidePass, of_apply]
    rw [lhs, rhs, e]
  unfold longEmbed
  rw [← hAdef, ← hBdef, ← hCdef]
  calc ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Lh ⊗ₖ (1 : Matrix Mm' Mm' ℂ))) * (A * B * C)
      = ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Lh ⊗ₖ (1 : Matrix Mm' Mm' ℂ))) * A * (B * C) := by
        simp only [Matrix.mul_assoc]
    _ = A * (Y * (B * C)) := by rw [hA, Matrix.mul_assoc]
    _ = _ := by rw [core]; simp only [Matrix.mul_assoc]

end EmbedLeft

/-- Five sums reordered. -/
theorem tauSum5a {A B C D F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F]
    (f : A → B → C → D → F → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ c, ∑ d, ∑ a, ∑ e, ∑ b, f a b c d e := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ p : A × B × C × D × F, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ d, ∑ a, ∑ e, ∑ b, f a b c d e = ∑ p : C × D × A × F × B, f p.2.2.1 p.2.2.2.2 p.1 p.2.1 p.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.1, p.2.2.2.1, p.1, p.2.2.2.2, p.2.1)
      invFun := fun p => (p.2.2.1, p.2.2.2.2, p.1, p.2.1, p.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Three sums, the first last. -/
theorem tauSum3a {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  have h1 : ∑ a, ∑ b, ∑ c, f a b c = ∑ p : A × B × C, f p.1 p.2.1 p.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ b, ∑ c, ∑ a, f a b c = ∑ p : B × C × A, f p.2.2 p.1 p.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.1, p.2.2, p.1)
      invFun := fun p => (p.2.2, p.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl


section TailLeft

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The entries of the left action of `1 ⊗ ρ` on `𝒩' ⊗ Y` at joins: `ρ` crosses the lists of `𝒩` and is multiplied
with the further list. -/
theorem adjLeft_tailVec_join_apply (ρ : F.Tup t → ℂ) (z₁ x : F.Tup s) (zt xt : F.Tup t) (y₁ y₂ : Y) :
    adjLeft (Y := Y) F (CodeFamily.appendSort t s) (tailVec F s t ρ) (F.tupJoin t s z₁ zt, y₁) (F.tupJoin t s x xt, y₂) =
      (if y₁ = y₂ then 1 else 0) * ∑ bt, ∑ A, F.tailCross t s z₁ x A bt * F.frameMul t zt (A, xt) * ρ bt := by
  simp only [adjLeft, listLeft, leftMulM, kroneckerMap_apply, of_apply, Matrix.one_apply]
  rw [mul_comm]
  congr 1
  rw [F.sum_tupJoin t s]
  simp only [tailVec, F.tupSplit_tupJoin, F.frameMul_appendSort t s]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun bt _ => ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ w, ∑ a₁, ∑ A, F.frameMul s z₁ (a₁, w) * F.tailCross t s w x A bt * F.frameMul t zt (A, xt) * ρ bt
      = ∑ w, (∑ a₁, F.frameMul s z₁ (a₁, w)) * ∑ A, F.tailCross t s w x A bt * F.frameMul t zt (A, xt) * ρ bt := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun A _ => by ring
    _ = _ := by
        simp only [F.frame_unit_mul s z₁, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The left action of `1 ⊗ ρ` carried by `Γ`** (proof of Lemma 15.56, (i)): on `(𝒩 ⊗ Y) ⊗ ℛ` the element `ρ` of
`ℛ` acts through the passage `Φ_Y` of `ℛ` through `𝒩 ⊗ Y` (first the lists, by `ρ`, then `Y`), followed by the
product of `ℛ`. -/
theorem longOut_adjLeft_tailVec (Pc : F.Carrier Y) (ρ : F.Tup t → ℂ) :
    longOut F s t Pc * adjLeft (Y := Y) F (CodeFamily.appendSort t s) (tailVec F s t ρ) =
      passLeftAct (F.frameMul t)
        (successiveCarrierPassage (listRhoPass F s (longTailCarrier F t)) (F.framePassage Pc t)) ρ *
        longOut F s t Pc := by
  ext ⟨⟨z, y⟩, r⟩ ⟨w', y₂⟩
  rw [← F.tupJoin_tupSplit t s w']
  generalize (F.tupSplit t s w').1 = x
  generalize (F.tupSplit t s w').2 = xt
  have hΦ : ∀ (b a : F.Tup t) (y₀ : Y),
      successiveCarrierPassage (listRhoPass F s (longTailCarrier F t)) (F.framePassage Pc t) ((z, y), b) (a, (x, y₀)) =
        ∑ v, F.tailCross t s z x v a * cableBlocks (fun i => Pc.pass (t i)) b v y y₀ := by
    intro b a y₀
    rw [successiveCarrierPassage_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    change star (cableBlocks (fun i => (longTailCarrier F t).pass (s i)) x z a v) = _
    rw [F.star_cableBlocks_of_cross (longTailCarrier F t) t (Equiv.refl _) (longTailCarrier_cross F t) s]
    rfl
  have lhs : (longOut F s t Pc * adjLeft (Y := Y) F (CodeFamily.appendSort t s) (tailVec F s t ρ)) ((z, y), r)
      (F.tupJoin t s x xt, y₂) = ∑ zt, cableBlocks (fun i => Pc.pass (t i)) r zt y y₂ *
        ∑ bt, ∑ A, F.tailCross t s z x A bt * F.frameMul t zt (A, xt) * ρ bt := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, F.sum_tupJoin t s]
    simp only [longOut_apply, adjLeft_tailVec_join_apply]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have rhs : (passLeftAct (F.frameMul t)
        (successiveCarrierPassage (listRhoPass F s (longTailCarrier F t)) (F.framePassage Pc t)) ρ *
        longOut F s t Pc) ((z, y), r) (F.tupJoin t s x xt, y₂) =
      ∑ y₀, ∑ r₀, ∑ a, ∑ b, ∑ v, F.frameMul t r (b, r₀) * F.tailCross t s z x v a *
        cableBlocks (fun i => Pc.pass (t i)) b v y y₀ * ρ a * cableBlocks (fun i => Pc.pass (t i)) r₀ xt y₀ y₂ := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [longOut_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    simp only [passLeftAct, of_apply, hΦ, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [lhs, rhs]
  calc ∑ zt, cableBlocks (fun i => Pc.pass (t i)) r zt y y₂ *
        ∑ bt, ∑ A, F.tailCross t s z x A bt * F.frameMul t zt (A, xt) * ρ bt
      = ∑ bt, ∑ A, F.tailCross t s z x A bt * ρ bt *
          ∑ zt, cableBlocks (fun i => Pc.pass (t i)) r zt y y₂ * F.frameMul t zt (A, xt) := by
        simp only [Finset.mul_sum]
        rw [tauSum3a]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          ring
    _ = ∑ bt, ∑ A, F.tailCross t s z x A bt * ρ bt *
          ∑ x₂, ∑ σ, ∑ α, cableBlocks (fun i => Pc.pass (t i)) σ xt x₂ y₂ *
            cableBlocks (fun i => Pc.pass (t i)) α A y x₂ * F.frameMul t r (α, σ) := by
        simp only [long_productLaw F t Pc r]
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [tauSum5a]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end TailLeft

end SymPlGH.Paper.Section15Steps
