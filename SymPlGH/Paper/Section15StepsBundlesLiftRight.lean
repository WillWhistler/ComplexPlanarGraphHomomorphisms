module

public import SymPlGH.Paper.Section15StepsBundlesLiftTauAction

/-!
# Section 15.11, Lemma 15.56: the list algebra acts on the lift over the longer lists from the right

An element `η` of `𝒩` acts on a wire `W ⊗ ℛ` with a right action `r` of `𝒩` on `W` *through the further lists*: it
is carried leftwards past the factor `ℛ` (the crossing of the further lists with the lists) and then acts on `W`
(`passRightAct`). On the lift over `𝒩' = 𝒩 ⊗ ℛ` (proof of Lemma 15.56, (i)), `η ⊗ 1` acts from the right through the
further lists by the right action of the lift over `𝒩`.

* `passRightAct`: `(w ⊗ r) · η = ∑ w · η_j ⊗ r_j`, the crossing `r ⊗ η ↦ ∑ η_j ⊗ r_j`;
* `embed_passRight_scalar`, `longEmbed_passRight`: `J` carries the right action on `M'` to the action through the
  further lists.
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

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)
  {W : Type} [Fintype W] [DecidableEq W]

/-- **The right action of `𝒩` on `W ⊗ ℛ` through the further lists**: `η` crosses the factor `ℛ` leftwards (the
basis element `y` of `η` and the further list `xt` cross to `w` and `zt`), then acts on `W` by `r`. -/
def passRightAct (rW : (F.Tup s → ℂ) → Matrix W W ℂ) (η : F.Tup s → ℂ) :
    Matrix (W × F.Tup t) (W × F.Tup t) ℂ :=
  Matrix.of fun p q => ∑ w, ∑ y, F.tailCross t s w y p.2 q.2 * η y * rW (Pi.single w 1) p.1 q.1

/-- **The compression of the action through the further lists** by `i ⊗ 1` is the action through the further lists of
the compressed action. -/
theorem passRightAct_compress {L : Type} [Fintype L] [DecidableEq L] (rW : (F.Tup s → ℂ) → Matrix W W ℂ)
    (i : Matrix W L ℂ) (η : F.Tup s → ℂ) :
    (i ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))ᴴ * passRightAct F s t rW η * (i ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) =
      passRightAct F s t (fun e => iᴴ * rW e * i) η := by
  ext ⟨l, r⟩ ⟨l', r'⟩
  simp only [passRightAct, of_apply, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kroneckerMap_apply,
    Matrix.one_apply, apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [tauSum4a]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

end Generic

/-- Five sums, the second and the last exchanged. -/
theorem rtSum5a {A B C D F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F]
    (f : A → B → C → D → F → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ a, ∑ e, ∑ c, ∑ d, ∑ b, f a b c d e := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ p : A × B × C × D × F, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ a, ∑ e, ∑ c, ∑ d, ∑ b, f a b c d e = ∑ p : A × F × C × D × B, f p.1 p.2.2.2.2 p.2.2.1 p.2.2.2.1 p.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.1, p.2.2.2.2, p.2.2.1, p.2.2.2.1, p.2.1)
      invFun := fun p => (p.1, p.2.2.2.2, p.2.2.1, p.2.2.2.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Seven sums, the first three last. -/
theorem rtSum7a {A B C D F G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I]
    (f : A → B → C → D → F → G → I → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, f a b c d e g i = ∑ d, ∑ e, ∑ g, ∑ i, ∑ a, ∑ b, ∑ c, f a b c d e g i := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, f a b c d e g i = ∑ p : A × B × C × D × F × G × I, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ d, ∑ e, ∑ g, ∑ i, ∑ a, ∑ b, ∑ c, f a b c d e g i = ∑ p : D × F × G × I × A × B × C, f p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2, p.1, p.2.1, p.2.2.1)
      invFun := fun p => (p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2, p.1, p.2.1, p.2.2.1, p.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Five sums reordered. -/
theorem rtSum5b {A B C D F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F]
    (f : A → B → C → D → F → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ e, ∑ c, ∑ b, ∑ d, ∑ a, f a b c d e := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ p : A × B × C × D × F, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ e, ∑ c, ∑ b, ∑ d, ∑ a, f a b c d e = ∑ p : F × C × B × D × A, f p.2.2.2.2 p.2.2.1 p.2.1 p.2.2.2.1 p.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.2, p.2.2.1, p.2.1, p.2.2.2.1, p.1)
      invFun := fun p => (p.2.2.2.2, p.2.2.1, p.2.1, p.2.2.2.1, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl


section TailRight

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The right action of `η` on `𝒩 ⊗ (Y ⊗ ℛ)` is its action through the further lists** on `(𝒩 ⊗ Y) ⊗ ℛ`. -/
theorem adjRight_tensor_tail_through (Pc : F.Carrier Y) (η : F.Tup s → ℂ) :
    (adjRight F s (Pc.tensor (longTailCarrier F t)) η).submatrix (Equiv.prodAssoc (F.Tup s) Y (F.Tup t))
        (Equiv.prodAssoc (F.Tup s) Y (F.Tup t)) =
      passRightAct F s t (adjRight F s Pc) η := by
  ext ⟨⟨z, y⟩, A⟩ ⟨⟨x, y'⟩, C⟩
  have e : ∀ s0 : F.Tup s, ∑ b, star (F.framePassage (Pc.tensor (longTailCarrier F t)) s ((y', C), b) (s0, (y, A))) *
      η b = ∑ h, star (cableBlocks (fun i => Pc.pass (s i)) h s0 y' y) * ∑ b, F.tailCross t s h b A C * η b := by
    intro s0
    change ∑ b, star (cableBlocks (fun i => (Pc.tensor (longTailCarrier F t)).pass (s i)) b s0 (y', C) (y, A)) *
      η b = _
    simp only [F.cableBlocks_tensor Pc (longTailCarrier F t) s, star_sum, star_mul', Finset.sum_mul]
    rw [Finset.sum_comm]
    have hq : ∀ h b : F.Tup s, star (cableBlocks (fun i => (longTailCarrier F t).pass (s i)) b h C A) =
        F.tailCross t s h b A C := fun h b =>
      F.star_cableBlocks_of_cross (longTailCarrier F t) t (Equiv.refl _) (longTailCarrier_cross F t) s b h C A
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hq]
    ring
  have e2 : ∀ (w s0 : F.Tup s), ∑ b, star (F.framePassage Pc s (y', b) (s0, y)) * (Pi.single w (1 : ℂ) : F.Tup s → ℂ) b =
      star (cableBlocks (fun i => Pc.pass (s i)) w s0 y' y) := by
    intro w s0
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  simp only [adjRight, rightActM, submatrix_apply, Equiv.prodAssoc_apply, of_apply, conjTranspose_apply,
    passRightAct]
  simp only [e, e2]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun s0 _ => by ring

/-- **The right action of `η ⊗ 1` on `𝒩' ⊗ Y`, carried by `Γ`, is the action of `η` through the further lists**
(proof of Lemma 15.56, (i)). -/
theorem longOut_adjRight_through (Pc : F.Carrier Y) (η : F.Tup s → ℂ) :
    longOut F s t Pc * adjRight F (CodeFamily.appendSort t s) Pc (F.appendedConst t s η) =
      passRightAct F s t (adjRight F s Pc) η * longOut F s t Pc := by
  have hc := adjRight_carrierHom s ((longTailCarrier F t).tensor Pc) (Pc.tensor (longTailCarrier F t))
    (F.framePassage Pc t) (SymPlGH.Paper.Section15.framePassage_hom F t Pc) η
  rw [adjRight_appendedConst, longOut, submatrix_mul_equiv, hc, ← adjRight_tensor_tail_through F s t Pc η,
    submatrix_mul_equiv]

end TailRight

/-- Three sums, the last first. -/
theorem natSum3b {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  have h1 : ∑ a, ∑ b, ∑ c, f a b c = ∑ p : A × B × C, f p.1 p.2.1 p.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ a, ∑ b, f a b c = ∑ p : C × A × B, f p.2.1 p.2.2 p.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2, p.1, p.2.1)
      invFun := fun p => (p.2.1, p.2.2, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl


section Natural

variable {W R : Type} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]

/-- **A passage is natural for every operator that commutes with the actions through it** and acts on `W ⊗ 1` as
`S_W ⊗ 1`: then `S Φ = Φ (1 ⊗ S_W)`. -/
theorem passLeftAct_natural (m : Matrix R (R × R) ℂ) (hu : ∀ z x : R, ∑ y, m z (x, y) = if z = x then 1 else 0)
    (Φ : Matrix (W × R) (R × W) ℂ) (S : Matrix (W × R) (W × R) ℂ) (Sw : Matrix W W ℂ)
    (hS : ∀ (w₂ : W) (b₂ : R) (w' : W), ∑ r', S (w₂, b₂) (w', r') = Sw w₂ w')
    (hc : ∀ ρ, passLeftAct m Φ ρ * S = S * passLeftAct m Φ ρ) :
    S * Φ = Φ * ((1 : Matrix R R ℂ) ⊗ₖ Sw) := by
  ext ⟨w, b⟩ ⟨a, w'⟩
  have hΦ : ∀ (w₂ : W) (b₂ : R) (a' : R) (w₃ : W), Φ (w₂, b₂) (a', w₃) =
      ∑ r', passLeftAct m Φ (Pi.single a' 1) (w₂, b₂) (w₃, r') :=
    fun w₂ b₂ a' w₃ => (passLeftAct_unit m hu Φ a' w₂ w₃ b₂).symm
  have e := congrArg (fun A => ∑ r', A (w, b) (w', r')) (hc (Pi.single a 1))
  simp only [Matrix.mul_apply, Fintype.sum_prod_type] at e
  calc (S * Φ) (w, b) (a, w') = ∑ w₂, ∑ b₂, S (w, b) (w₂, b₂) * Φ (w₂, b₂) (a, w') := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
    _ = ∑ r', ∑ w₂, ∑ b₂, S (w, b) (w₂, b₂) * passLeftAct m Φ (Pi.single a 1) (w₂, b₂) (w', r') := by
        simp only [hΦ, Finset.mul_sum]
        rw [natSum3b]
    _ = ∑ r', ∑ w₂, ∑ b₂, passLeftAct m Φ (Pi.single a 1) (w, b) (w₂, b₂) * S (w₂, b₂) (w', r') := e.symm
    _ = ∑ w₂, ∑ b₂, passLeftAct m Φ (Pi.single a 1) (w, b) (w₂, b₂) * Sw w₂ w' := by
        rw [tauSum3a]
        refine Finset.sum_congr rfl fun w₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
        rw [← Finset.mul_sum, hS]
    _ = ∑ w₂, Φ (w, b) (a, w₂) * Sw w₂ w' := by
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        rw [hΦ w b a w₂, Finset.sum_mul]
    _ = (Φ * ((1 : Matrix R R ℂ) ⊗ₖ Sw)) (w, b) (a, w') := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single a]
        · refine Finset.sum_congr rfl fun w₂ _ => ?_
          rw [kroneckerMap_apply, one_apply_eq, one_mul]
        · intro a' ha'
          refine Finset.sum_eq_zero fun w₂ _ => ?_
          rw [kroneckerMap_apply, one_apply_ne ha', zero_mul, mul_zero]

end Natural

section Scalar

variable {Xo Mm R G : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Mm] [DecidableEq Mm] [Fintype R] [DecidableEq R]
  [Fintype G] [DecidableEq G]

/-- **The right action carried by the embedding, in entries** (proof of Lemma 15.56, (i), (v)): from the crossing of
the further lists with the lists respecting the coproduct of `ℛ`, and the passage `q_{XM}` being a map of right
modules through the further lists. -/
theorem embed_passRight_scalar (T : G → G → R → R → ℂ) (rM : G → Matrix Mm Mm ℂ)
    (qXM : Matrix (R × (Xo × Mm)) ((Xo × Mm) × R) ℂ) (m : Matrix R (R × R) ℂ) (η : G → ℂ)
    (x x' : Xo) (mm m' : Mm) (r₁ r₂ r : R)
    (hP1 : ∀ (w y : G) (z r₂' : R), ∑ r₀, T w y r₀ r * star (m r₀ (z, r₂')) =
      ∑ z', ∑ r₂'', ∑ w', star (m r (z', r₂'')) * T w' y r₂' r₂'' * T w w' z z')
    (hNatE : ∀ (w' : G) (z' : R), ∑ m₀, ∑ z, qXM (r₁, (x, mm)) ((x', m₀), z) * (∑ w, T w w' z z' * rM w m₀ m') =
      ∑ mm₀, rM w' mm mm₀ * qXM (r₁, (x, mm₀)) ((x', m'), z')) :
    ∑ mm₀, ∑ r₂₀, (∑ w, ∑ y, T w y r₂ r₂₀ * η y * rM w mm mm₀) *
        (∑ z, qXM (r₁, (x, mm₀)) ((x', m'), z) * star (m r (z, r₂₀))) =
      ∑ m₀, ∑ r₀, (∑ z, qXM (r₁, (x, mm)) ((x', m₀), z) * star (m r₀ (z, r₂))) *
        (∑ w, ∑ y, T w y r₀ r * η y * rM w m₀ m') := by
  symm
  calc ∑ m₀, ∑ r₀, (∑ z, qXM (r₁, (x, mm)) ((x', m₀), z) * star (m r₀ (z, r₂))) *
        (∑ w, ∑ y, T w y r₀ r * η y * rM w m₀ m')
      = ∑ m₀, ∑ r₀, ∑ w, ∑ y, ∑ z, qXM (r₁, (x, mm)) ((x', m₀), z) *
          (T w y r₀ r * star (m r₀ (z, r₂))) * (η y * rM w m₀ m') := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ m₀, ∑ z, ∑ w, ∑ y, qXM (r₁, (x, mm)) ((x', m₀), z) *
          (∑ r₀, T w y r₀ r * star (m r₀ (z, r₂))) * (η y * rM w m₀ m') := by
        rw [rtSum5a]
        simp only [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ m₀, ∑ z, ∑ w, ∑ y, ∑ z', ∑ r₂', ∑ w', qXM (r₁, (x, mm)) ((x', m₀), z) *
          (star (m r (z', r₂')) * T w' y r₂ r₂' * T w w' z z') * (η y * rM w m₀ m') := by
        simp only [hP1, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ y, ∑ z', ∑ r₂', ∑ w', (star (m r (z', r₂')) * T w' y r₂ r₂' * η y) *
          (∑ m₀, ∑ z, qXM (r₁, (x, mm)) ((x', m₀), z) * (∑ w, T w w' z z' * rM w m₀ m')) := by
        rw [rtSum7a]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ y, ∑ z', ∑ r₂', ∑ w', ∑ mm₀, (star (m r (z', r₂')) * T w' y r₂ r₂' * η y) *
          (rM w' mm mm₀ * qXM (r₁, (x, mm₀)) ((x', m'), z')) := by
        simp only [hNatE]
        simp only [Finset.mul_sum]
    _ = _ := by
        symm
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [rtSum5b]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Scalar

section EmbedRight

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)
  {Xo Hh Mm Hh' Mm' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Hh] [DecidableEq Hh] [Fintype Mm] [DecidableEq Mm]
  [Fintype Hh'] [DecidableEq Hh'] [Fintype Mm'] [DecidableEq Mm']

/-- The crossing of the further lists with the lists respects the coproduct of `ℛ`, from the product law of the
passage of `ℛ` through `𝒩` read leftwards. -/
theorem tailCross_coproduct (hP1 : LeftProductLaw (listRhoPass F s (longTailCarrier F t)) (F.frameMul t))
    (r : F.Tup t) (w y : F.Tup s) (z r₂ : F.Tup t) :
    ∑ r₀, F.tailCross t s w y r₀ r * star (F.frameMul t r₀ (z, r₂)) =
      ∑ z', ∑ r₂', ∑ w', star (F.frameMul t r (z', r₂')) * F.tailCross t s w' y r₂ r₂' *
        F.tailCross t s w w' z z' := by
  have e : ∀ (a b : F.Tup s) (u v : F.Tup t), listRhoPass F s (longTailCarrier F t) (a, u) (v, b) =
      F.tailCross t s a b u v := by
    intro a b u v
    change star (cableBlocks (fun i => (longTailCarrier F t).pass (s i)) b a v u) = _
    rw [F.star_cableBlocks_of_cross (longTailCarrier F t) t (Equiv.refl _) (longTailCarrier_cross F t) s]
    rfl
  have h := congrArg star (hP1 r y w z r₂)
  simp only [e, star_sum, star_mul', star_star] at h
  rw [h]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The embedding carries the right action of `η ⊗ 1` on `M'` to the action of `η` through the further lists**
(proof of Lemma 15.56, (i), (v)): if `Γ_M` carries the right action `R_M` of `η ⊗ 1` on `M'` to the action through the
further lists on `M ⊗ ℛ`, and the passage `q_{XM} = Φ_N^*` is a map of right modules through the further lists,
then `(1 ⊗ 1 ⊗ R_M) J = J (action of η through the further lists on X ⊗ H ⊗ M)`. -/
theorem longEmbed_passRight (ΦN : Matrix ((Xo × Mm) × F.Tup t) (F.Tup t × (Xo × Mm)) ℂ)
    (Γh : Matrix (Hh × F.Tup t) Hh' ℂ) (Γm : Matrix (Mm × F.Tup t) Mm' ℂ) (Rm : Matrix Mm' Mm' ℂ)
    (rM : (F.Tup s → ℂ) → Matrix Mm Mm ℂ) (η : F.Tup s → ℂ)
    (hm : Γm * Rm = passRightAct F s t rM η * Γm) (hmu : Γmᴴ * Γm = 1) (hmu' : Γm * Γmᴴ = 1)
    (hP1 : LeftProductLaw (listRhoPass F s (longTailCarrier F t)) (F.frameMul t))
    (hNat : ∀ η' : F.Tup s → ℂ, ΦNᴴ * passRightAct F s t (fun e => (1 : Matrix Xo Xo ℂ) ⊗ₖ rM e) η' =
      ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ ((1 : Matrix Xo Xo ℂ) ⊗ₖ rM η')) * ΦNᴴ) :
    ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Hh' Hh' ℂ) ⊗ₖ Rm)) * longEmbed F t ΦNᴴ Γh Γm =
      longEmbed F t ΦNᴴ Γh Γm *
        passRightAct F s t (fun e => (1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Hh Hh ℂ) ⊗ₖ rM e)) η := by
  have hm' : Rm * Γmᴴ = Γmᴴ * passRightAct F s t rM η := by
    calc Rm * Γmᴴ = Γmᴴ * (Γm * Rm) * Γmᴴ := by rw [← Matrix.mul_assoc, hmu, Matrix.one_mul]
      _ = Γmᴴ * passRightAct F s t rM η := by
          rw [hm, Matrix.mul_assoc, Matrix.mul_assoc, hmu', Matrix.mul_one]
  set A := (1 : Matrix Xo Xo ℂ) ⊗ₖ (Γhᴴ ⊗ₖ Γmᴴ) with hAdef
  set B := ((1 : Matrix Hh Hh ℂ) ⊗ₖ (ΦNᴴ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))).submatrix
      (longEmbedEquivOut Xo Hh Mm (F.Tup t)) (longEmbedEquivIn Xo Hh Mm (F.Tup t)) with hBdef
  set C := (1 : Matrix (Xo × (Hh × Mm)) (Xo × (Hh × Mm)) ℂ) ⊗ₖ (F.frameMul t)ᴴ with hCdef
  set Y := (1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix (Hh × F.Tup t) (Hh × F.Tup t) ℂ) ⊗ₖ passRightAct F s t rM η)
    with hYdef
  have hA : ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Hh' Hh' ℂ) ⊗ₖ Rm)) * A = A * Y := by
    rw [hAdef, hYdef]
    simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hm']
  have core : Y * (B * C) = B * C *
      passRightAct F s t (fun e => (1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Hh Hh ℂ) ⊗ₖ rM e)) η := by
    ext ⟨x, ⟨h, r₁⟩, ⟨mm, r₂⟩⟩ ⟨⟨x', h', m'⟩, r⟩
    have hNatE : ∀ (w' : F.Tup s) (z' : F.Tup t), ∑ m₀, ∑ z, ΦNᴴ (r₁, (x, mm)) ((x', m₀), z) *
        (∑ w, F.tailCross t s w w' z z' * rM (Pi.single w 1) m₀ m') =
        ∑ mm₀, rM (Pi.single w' 1) mm mm₀ * ΦNᴴ (r₁, (x, mm₀)) ((x', m'), z') := by
      intro w' z'
      have e := congrFun (congrFun (hNat (Pi.single w' 1)) (r₁, (x, mm))) ((x', m'), z')
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, passRightAct, of_apply, kroneckerMap_apply, Matrix.one_apply,
        Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at e
      exact e
    have sc := embed_passRight_scalar (fun w y a b => F.tailCross t s w y a b) (fun w => rM (Pi.single w 1)) ΦNᴴ
      (F.frameMul t) η x x' mm m' r₁ r₂ r (fun w y z r₂' => tailCross_coproduct F s t hP1 r w y z r₂') hNatE
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Fintype.sum_prod_type, hBdef, hCdef, longEmbed_core_apply, hYdef, kroneckerMap_apply, Matrix.one_apply,
      passRightAct, of_apply]
    by_cases hh : h = h'
    · subst hh
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.injEq, ite_and]
      exact sc
    · simp [hh]
  unfold longEmbed
  rw [← hAdef, ← hBdef, ← hCdef]
  calc ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Hh' Hh' ℂ) ⊗ₖ Rm)) * (A * B * C)
      = ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix Hh' Hh' ℂ) ⊗ₖ Rm)) * A * (B * C) := by
        simp only [Matrix.mul_assoc]
    _ = A * (Y * (B * C)) := by rw [hA, Matrix.mul_assoc]
    _ = _ := by rw [core]; simp only [Matrix.mul_assoc]

end EmbedRight

section NatTail

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The passage `Φ_Y` of `ℛ` through `𝒩 ⊗ Y` is natural for the right action of `𝒩` through the further lists**
(proof of Lemma 15.56, (i)): the left action of `1 ⊗ ρ` and the right action of `η ⊗ 1` on `𝒩' ⊗ Y` commute, and
`Γ` carries them to the actions through `Φ_Y` and through the further lists. -/
theorem furtherPass_passRight (Pc : F.Carrier Y) (η : F.Tup s → ℂ) :
    passRightAct F s t (adjRight F s Pc) η *
        successiveCarrierPassage (listRhoPass F s (longTailCarrier F t)) (F.framePassage Pc t) =
      successiveCarrierPassage (listRhoPass F s (longTailCarrier F t)) (F.framePassage Pc t) *
        ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ adjRight F s Pc η) := by
  refine passLeftAct_natural _ (F.frame_mul_unit t) _ _ _ ?_ ?_
  · intro w₂ b₂ w'
    have e : ∀ w y, ∑ r', F.tailCross t s w y b₂ r' * η y * adjRight F s Pc (Pi.single w 1) w₂ w' =
        (if w = y then 1 else 0) * η y * adjRight F s Pc (Pi.single w 1) w₂ w' := by
      intro w y
      rw [← sum_tailCross_in F t s w y b₂, Finset.sum_mul, Finset.sum_mul]
    calc ∑ r', passRightAct F s t (adjRight F s Pc) η (w₂, b₂) (w', r')
        = ∑ w, ∑ y, ∑ r', F.tailCross t s w y b₂ r' * η y * adjRight F s Pc (Pi.single w 1) w₂ w' := by
          simp only [passRightAct, of_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ w, η w • adjRight F s Pc (Pi.single w 1) w₂ w' := by
          simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_eq_mul]
      _ = adjRight F s Pc η w₂ w' := by
          rw [(isRightActionOf_adjRight (sort := s) Pc).expand η]
          simp only [Matrix.sum_apply, Matrix.smul_apply]
  · intro ρ
    have hu := longOut_unitary F s t Pc
    have hl := longOut_adjLeft_tailVec F s t Pc ρ
    have hr := longOut_adjRight_through F s t Pc η
    have hlr := adjLeft_adjRight_comm F (CodeFamily.appendSort t s) Pc (tailVec F s t ρ) (F.appendedConst t s η)
    set Γ := longOut F s t Pc
    set LA := passLeftAct (F.frameMul t) (successiveCarrierPassage (listRhoPass F s (longTailCarrier F t))
      (F.framePassage Pc t)) ρ
    set PR := passRightAct F s t (adjRight F s Pc) η
    have hl' : LA = Γ * adjLeft (Y := Y) F (CodeFamily.appendSort t s) (tailVec F s t ρ) * Γᴴ := by
      rw [hl, Matrix.mul_assoc, hu.1, Matrix.mul_one]
    have hr' : PR = Γ * adjRight F (CodeFamily.appendSort t s) Pc (F.appendedConst t s η) * Γᴴ := by
      rw [hr, Matrix.mul_assoc, hu.1, Matrix.mul_one]
    rw [hl', hr']
    calc Γ * adjLeft (Y := Y) F (CodeFamily.appendSort t s) (tailVec F s t ρ) * Γᴴ *
          (Γ * adjRight F (CodeFamily.appendSort t s) Pc (F.appendedConst t s η) * Γᴴ)
        = Γ * (adjLeft (Y := Y) F (CodeFamily.appendSort t s) (tailVec F s t ρ) * (Γᴴ * Γ) *
            adjRight F (CodeFamily.appendSort t s) Pc (F.appendedConst t s η)) * Γᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Γ * (adjRight F (CodeFamily.appendSort t s) Pc (F.appendedConst t s η) * (Γᴴ * Γ) *
            adjLeft (Y := Y) F (CodeFamily.appendSort t s) (tailVec F s t ρ)) * Γᴴ := by
          rw [hu.2, Matrix.mul_one, Matrix.mul_one, hlr]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- The inverse passage `Φ_Y^*` carries the right action through the further lists to the right action. -/
theorem furtherPass_adjoint_passRight (Pc : F.Carrier Y) (η : F.Tup s → ℂ) :
    (successiveCarrierPassage (listRhoPass F s (longTailCarrier F t)) (F.framePassage Pc t))ᴴ *
        passRightAct F s t (adjRight F s Pc) η =
      ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ adjRight F s Pc η) *
        (successiveCarrierPassage (listRhoPass F s (longTailCarrier F t)) (F.framePassage Pc t))ᴴ := by
  set Φ := successiveCarrierPassage (listRhoPass F s (longTailCarrier F t)) (F.framePassage Pc t)
  have hu : Φ * Φᴴ = 1 ∧ Φᴴ * Φ = 1 := by
    refine successiveCarrierPassage_unitary' _ _ ?_ (framePassage_unitary _ t _)
    have hu := framePassage_unitary F s (longTailCarrier F t)
    exact ⟨by rw [listRhoPass, conjTranspose_conjTranspose]; exact hu.2,
      by rw [listRhoPass, conjTranspose_conjTranspose]; exact hu.1⟩
  have h : passRightAct F s t (adjRight F s Pc) η * Φ =
      Φ * ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ adjRight F s Pc η) := furtherPass_passRight F s t Pc η
  calc Φᴴ * passRightAct F s t (adjRight F s Pc) η
      = Φᴴ * (passRightAct F s t (adjRight F s Pc) η * Φ) * Φᴴ := by
        simp only [Matrix.mul_assoc, hu.1, Matrix.mul_one]
    _ = _ := by rw [h, ← Matrix.mul_assoc, hu.2, Matrix.one_mul]

end NatTail

section NatObject

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)
  {Xo Mm : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Mm] [DecidableEq Mm]

/-- **The inverse passage through `X ⊗ M` is a map of right modules through the further lists** when the part through
`M` is: the right action acts on `M` only. -/
theorem successiveCable_passRight (A : Matrix (F.Tup t × Xo) (Xo × F.Tup t) ℂ)
    (B : Matrix (F.Tup t × Mm) (Mm × F.Tup t) ℂ) (rM : (F.Tup s → ℂ) → Matrix Mm Mm ℂ) (η : F.Tup s → ℂ)
    (hB : B * passRightAct F s t rM η = ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ rM η) * B) :
    successiveCablePassage A B * passRightAct F s t (fun e => (1 : Matrix Xo Xo ℂ) ⊗ₖ rM e) η =
      ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ ((1 : Matrix Xo Xo ℂ) ⊗ₖ rM η)) * successiveCablePassage A B := by
  ext ⟨r, ⟨x, m⟩⟩ ⟨⟨x', m'⟩, r'⟩
  have hBe : ∀ r₂ : F.Tup t, ∑ m₀, ∑ r₀, B (r₂, m) (m₀, r₀) * passRightAct F s t rM η (m₀, r₀) (m', r') =
      ∑ mm₀, rM η m mm₀ * B (r₂, mm₀) (m', r') := by
    intro r₂
    have e := congrFun (congrFun hB (r₂, m)) (m', r')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e
    exact e
  have sc : ∀ (a b : Mm) (u v : F.Tup t) (y y' : Xo), successiveCablePassage A B (u, (y, a)) ((y', b), v) =
      ∑ r₂, A (u, y) (y', r₂) * B (r₂, a) (b, v) := by
    intro a b u v y y'
    simp only [successiveCablePassage, passageBlock, Matrix.mul_apply]
  calc (successiveCablePassage A B * passRightAct F s t (fun e => (1 : Matrix Xo Xo ℂ) ⊗ₖ rM e) η)
        (r, (x, m)) ((x', m'), r')
      = ∑ m₀, ∑ r₀, successiveCablePassage A B (r, (x, m)) ((x', m₀), r₀) *
          passRightAct F s t rM η (m₀, r₀) (m', r') := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_eq_single x']
        · refine Finset.sum_congr rfl fun m₀ _ => Finset.sum_congr rfl fun r₀ _ => ?_
          simp only [passRightAct, of_apply, kroneckerMap_apply, one_apply_eq, one_mul]
        · intro x₀ hx
          refine Finset.sum_eq_zero fun m₀ _ => Finset.sum_eq_zero fun r₀ _ => ?_
          simp only [passRightAct, of_apply, kroneckerMap_apply, one_apply_ne hx, zero_mul, mul_zero,
            Finset.sum_const_zero]
    _ = ∑ r₂, A (r, x) (x', r₂) * ∑ m₀, ∑ r₀, B (r₂, m) (m₀, r₀) * passRightAct F s t rM η (m₀, r₀) (m', r') := by
        simp only [sc, Finset.sum_mul, Finset.mul_sum]
        rw [natSum3b]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          ring
    _ = ∑ r₂, A (r, x) (x', r₂) * ∑ mm₀, rM η m mm₀ * B (r₂, mm₀) (m', r') := by simp only [hBe]
    _ = _ := by
        have rhs : (((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ ((1 : Matrix Xo Xo ℂ) ⊗ₖ rM η)) *
            successiveCablePassage A B) (r, (x, m)) ((x', m'), r') =
            ∑ mm₀, rM η m mm₀ * successiveCablePassage A B (r, (x, mm₀)) ((x', m'), r') := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single r]
          · rw [Fintype.sum_prod_type, Fintype.sum_eq_single x]
            · simp only [kroneckerMap_apply, one_apply_eq, one_mul]
            · intro x₀ hx
              refine Finset.sum_eq_zero fun m₀ _ => ?_
              simp only [kroneckerMap_apply, one_apply_ne (Ne.symm hx), zero_mul, mul_zero, one_mul]
          · intro r₀ hr
            refine Finset.sum_eq_zero fun p _ => ?_
            simp only [kroneckerMap_apply, one_apply_ne (Ne.symm hr), zero_mul]
        rw [rhs]
        simp only [sc, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end NatObject

section LiftRightAct

open SymPlGH.Evaluation.Odd SymPlGH.TwoSorted

variable {q : ℕ} {Pq : Presentation q q} {R₀ : ResiduePalette Pq} {D : FramedProductData Pq R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n P : ℕ} {s : Fin (n + 2) → Bool} {t : Fin P → Bool}
  {pc : (shoreFamily M).Tup s → ℂ} {c : ℝ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {sX : Matrix (((shoreFamily M).Tup s × strType q (padded [])) × Xo) (Xo × ((shoreFamily M).Tup s × strType q (padded []))) ℂ}
  {sX' : Matrix (((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded [])) × Xo)
    (Xo × ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded []))) ℂ}
  {L : Type} [Fintype L] [DecidableEq L]
  {i : Matrix (Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L ℂ}

/-- **The passage of `ℛ` through `X ⊗ M`, `Φ_N = (ρ_X)^* · Φ_M`, is natural for the right action of `𝒩` through the
further lists**, for any passage `ρ_X` through `X`: its inverse carries the right action through the further lists on
`(X ⊗ M) ⊗ ℛ` to the right action on `ℛ ⊗ (X ⊗ M)`. -/
theorem objPassage_passRight (A : Matrix ((shoreFamily M).Tup t × Xo) (Xo × (shoreFamily M).Tup t) ℂ)
    (η : (shoreFamily M).Tup s → ℂ) :
    (successiveCarrierPassage Aᴴ (successiveCarrierPassage (listRhoPass (shoreFamily M) s
        (longTailCarrier (shoreFamily M) t)) ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier [true]) t)))ᴴ *
        passRightAct (shoreFamily M) s t
          (fun e => (1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight (shoreFamily M) s ((shoreKindCharts M).strCarrier [true]) e) η =
      ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ
          ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight (shoreFamily M) s ((shoreKindCharts M).strCarrier [true]) η)) *
        (successiveCarrierPassage Aᴴ (successiveCarrierPassage (listRhoPass (shoreFamily M) s
          (longTailCarrier (shoreFamily M) t)) ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier [true]) t)))ᴴ := by
  rw [successiveCarrierPassage_adjoint, conjTranspose_conjTranspose]
  exact successiveCable_passRight (shoreFamily M) s t A _ _ η
    (furtherPass_adjoint_passRight (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]) η)

/-- **Lemma 15.56: an element `η` of `𝒩` acts on the lift over the longer lists from the right through the further
lists**: on the range of `i' = J (i ⊗ 1)`, `r(η ⊗ 1)` carries `η` leftwards past the factor `ℛ` and then acts by the
right action `i^* r_Y i` of the lift over `𝒩`. -/
theorem longLift_r_app (H' : HostHyps (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX')
    (ΦN : Matrix ((Xo × ((shoreFamily M).Tup s × strType q [true])) × (shoreFamily M).Tup t)
      ((shoreFamily M).Tup t × (Xo × ((shoreFamily M).Tup s × strType q [true]))) ℂ)
    (hN : ΦN * ΦNᴴ = 1 ∧ ΦNᴴ * ΦN = 1)
    (hNat : ∀ η' : (shoreFamily M).Tup s → ℂ, ΦNᴴ * passRightAct (shoreFamily M) s t
        (fun e => (1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight (shoreFamily M) s ((shoreKindCharts M).strCarrier [true]) e) η' =
      ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ
          ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight (shoreFamily M) s ((shoreKindCharts M).strCarrier [true]) η')) * ΦNᴴ)
    (hP1 : LeftProductLaw (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
      ((shoreFamily M).frameMul t))
    (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c sX)
    (hcore : besideEmbed M s t ΦN *
        (hostPiFull pc c sX ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        (besideEmbed M s t ΦN)ᴴ =
      hostPiFull (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX')
    (cX' : ∀ T : List Bool, Matrix (((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded T)) × Xo)
      (Xo × ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded T))) ℂ) (hcX : cX' [] = sX')
    (η : (shoreFamily M).Tup s → ℂ) :
    (longLift H' (besideEmbed_isometry ΦN hN.1) hi hii hcore cX' hcX).bim.r ((shoreFamily M).appendedConst t s η) =
      passRightAct (shoreFamily M) s t (fun e => iᴴ * ractY (M := M) (sort := s) (Xo := Xo) e * i) η := by
  set J := besideEmbed M s t ΦN with hJdef
  have hJ : Jᴴ * J = 1 := besideEmbed_isometry ΦN hN.1
  have hYJ := longEmbed_passRight (shoreFamily M) s t ΦN
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
    (adjRight (shoreFamily M) (CodeFamily.appendSort t s) ((shoreKindCharts M).strCarrier [true])
      ((shoreFamily M).appendedConst t s η))
    (adjRight (shoreFamily M) s ((shoreKindCharts M).strCarrier [true])) η
    (longOut_adjRight_through (shoreFamily M) s t _ η) (longOut_unitary _ s t _).2 (longOut_unitary _ s t _).1
    hP1 hNat
  change _ * J = J * _ at hYJ
  change (longLiftIso J i)ᴴ * ractY (M := M) (n := P + n) (sort := CodeFamily.appendSort t s) (Xo := Xo)
    ((shoreFamily M).appendedConst t s η) * longLiftIso J i = _
  unfold longLiftIso
  unfold ractY
  set X := (1 : Matrix Xo Xo ℂ) ⊗ₖ ((1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false])
      ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false]) ℂ) ⊗ₖ
    adjRight (shoreFamily M) (CodeFamily.appendSort t s) ((shoreKindCharts M).strCarrier [true])
      ((shoreFamily M).appendedConst t s η)) with hX
  set PR := passRightAct (shoreFamily M) s t (fun e => (1 : Matrix Xo Xo ℂ) ⊗ₖ
    ((1 : Matrix ((shoreFamily M).Tup s × strType q [false]) ((shoreFamily M).Tup s × strType q [false]) ℂ) ⊗ₖ
      adjRight (shoreFamily M) s ((shoreKindCharts M).strCarrier [true]) e)) η with hPR
  set I1 := i ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)
  have hYJ' : X * J = J * PR := hYJ
  calc (J * I1)ᴴ * X * (J * I1) = I1ᴴ * Jᴴ * (X * J) * I1 := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = I1ᴴ * (Jᴴ * J) * PR * I1 := by rw [hYJ']; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hJ, Matrix.mul_one]
        exact passRightAct_compress _ _ _ _ _ _

end LiftRightAct

end SymPlGH.Paper.Section15Steps
