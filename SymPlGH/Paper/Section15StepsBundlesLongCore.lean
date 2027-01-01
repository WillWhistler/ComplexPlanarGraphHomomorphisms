module

public import SymPlGH.Paper.Section15StepsBundlesLongAbstract
public import SymPlGH.Paper.Section15StepsBundlesHostModules

/-!
# Section 15.11, Lemma 15.56 (v): the projection of the lift over the longer lists

The constructions over `𝒩' = 𝒩 ⊗ ℛ`, read through `Γ`, are the constructions over `𝒩` beside `ℛ` in the coordinates of
`Section15StepsBundlesLongAbstract`:

* `longPhi`: the passage of the further lists `ℛ` through `𝒩 ⊗ Y`, the lists passed by `ρ` and then `Y`;
* `longConcat_eq_tilde2`: the concatenation over `𝒩'` through `Γ` is `tilde2` of the concatenation over `𝒩`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The passage of the further lists through `𝒩 ⊗ Y`**: `ℛ` passes the lists `𝒩` by `ρ`, then `Y`. -/
abbrev longPhi (Pd : F.Carrier Y) : Matrix ((F.Tup s × Y) × F.Tup t) (F.Tup t × (F.Tup s × Y)) ℂ :=
  successiveCarrierPassage (listRhoPass F s (longTailCarrier F t)) (F.framePassage Pd t)

theorem longPhi_apply (Pd : F.Carrier Y) (b : F.Tup s) (y : Y) (r ra : F.Tup t) (b₂ : F.Tup s) (y₀ : Y) :
    longPhi F s t Pd ((b, y), r) (ra, (b₂, y₀)) =
      ∑ h, F.tailCross t s b b₂ h ra * cableBlocks (fun i => Pd.pass (t i)) r h y y₀ := by
  unfold longPhi
  rw [successiveCarrierPassage_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  congr 1
  change star (cableBlocks (fun i => (longTailCarrier F t).pass (s i)) b₂ b ra h) = _
  rw [F.star_cableBlocks_of_cross (longTailCarrier F t) t (Equiv.refl _) (longTailCarrier_cross F t) s]
  rfl

/-- **The concatenation over the longer lists through `Γ` is the concatenation beside `ℛ`** (Lemma 15.56, (i)). -/
theorem longConcat_eq_tilde2 (Pc : F.Carrier X) (Pd : F.Carrier Y) :
    longConcat F s t Pc Pd = tilde2 (concatGen s Pc (Y := Y)) (longPhi F s t Pd) (F.frameMul t) := by
  ext ⟨⟨z, x, y⟩, r⟩ ⟨⟨⟨a, x₀⟩, ra⟩, ⟨⟨b₂, y₀⟩, rb⟩⟩
  simp only [longConcat, tilde2, of_apply, Fintype.sum_prod_type, longPhi_apply, concatGen]
  simp only [Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, ite_true, mul_one, Finset.sum_ite_eq, Finset.mem_univ]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Generic

section Nil

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)
  {q : ℕ} {l r : ℕ} {Pr : Presentation l r} {R₀ : ResiduePalette Pr} (K : KindCharts R₀ F q)
  {Z : Type} [Fintype Z]

/-- **On the empty string `Γ` only regroups the lists**: `Γ_∅ A` is `A` read at `(z, r) ↦ z ⊗ r`. -/
theorem longOut_nil_mul (A : Matrix (F.Tup (CodeFamily.appendSort t s) × strType q []) Z ℂ) :
    longOut F s t (K.strCarrier []) * A =
      A.submatrix (fun p : (F.Tup s × strType q []) × F.Tup t => (F.tupJoin t s p.1.1 p.2, p.1.2)) id := by
  ext ⟨⟨z, u⟩, r⟩ w
  rw [Matrix.mul_apply, Fintype.sum_prod_type, F.sum_tupJoin t s]
  simp only [longOut_apply, submatrix_apply, id]
  have hc : ∀ (zt : F.Tup t) (u₁ : strType q []), cableBlocks (fun i => (K.strCarrier []).pass (t i)) r zt u u₁ =
      if r = zt then 1 else 0 := by
    intro zt u₁
    change cableBlocks (fun i => (CodeFamily.Carrier.unitC F).pass (t i)) r zt u u₁ = _
    rw [cableBlocks_unitC]
    rw [Subsingleton.elim u u₁]
    by_cases h : r = zt
    · rw [if_pos h, if_pos h]
      change (1 : Matrix (strType q []) (strType q []) ℂ) u₁ u₁ = 1
      exact Matrix.one_apply_eq u₁
    · rw [if_neg h, if_neg h]
      rfl
  simp only [hc, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Fintype.sum_unique, Subsingleton.elim default u]

end Nil

section Cancel

/-- Sums in the reverse order. -/
theorem sum_perm3c {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  have h1 : ∑ a, ∑ b, ∑ c, f a b c = ∑ p : A × B × C, f p.1 p.2.1 p.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ b, ∑ a, f a b c = ∑ p : C × B × A, f p.2.2 p.2.1 p.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2, p.2.1, p.1)
      invFun := fun p => (p.2.2, p.2.1, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl


/-- Sums in the order `4 5 6 7 1 2 3`. -/
theorem sum_perm7c {A B C D F G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I]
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


variable {A B C A' B' C' Z E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
  [DecidableEq C] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] [Fintype C'] [DecidableEq C']
  [Fintype Z] [DecidableEq Z] [Fintype E] [DecidableEq E]

/-- Unitaries on the inner factors of a contraction cancel. -/
theorem assoc_cancel_left (X : Matrix Z (A × B) ℂ) (Y : Matrix (B × C) E ℂ) (U : Matrix A A' ℂ) (V : Matrix B B' ℂ)
    (W : Matrix C C' ℂ) (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1) (hW : W * Wᴴ = 1) :
    ((X * (U ⊗ₖ V)) ⊗ₖ W).submatrix id (Equiv.prodAssoc A' B' C').symm * (Uᴴ ⊗ₖ ((V ⊗ₖ W)ᴴ * Y)) =
      (X ⊗ₖ (1 : Matrix C C ℂ)).submatrix id (Equiv.prodAssoc A B C).symm * ((1 : Matrix A A ℂ) ⊗ₖ Y) := by
  have eU : ∀ a₁ a, ∑ a', U a₁ a' * star (U a a') = if a₁ = a then 1 else 0 := fun a₁ a => by
    have := congrFun (congrFun hU a₁) a
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using this
  have eV : ∀ b₁ b, ∑ b', V b₁ b' * star (V b b') = if b₁ = b then 1 else 0 := fun b₁ b => by
    have := congrFun (congrFun hV b₁) b
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using this
  have eW : ∀ c₁ c, ∑ c', W c₁ c' * star (W c c') = if c₁ = c then 1 else 0 := fun c₁ c => by
    have := congrFun (congrFun hW c₁) c
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using this
  ext ⟨z, c⟩ ⟨a, e⟩
  simp only [Matrix.mul_apply, submatrix_apply, id, Equiv.prodAssoc_symm_apply, kroneckerMap_apply, conjTranspose_apply,
    Fintype.sum_prod_type, Matrix.one_apply, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [sum_perm7c]
  have key : ∀ (b₂ : B) (c₂ : C) (a₁ : A) (b₁ : B), ∑ a', ∑ b', ∑ c', X z (a₁, b₁) * (U a₁ a' * V b₁ b') * W c c' *
      (star (U a a') * (star (V b₂ b') * star (W c₂ c') * Y (b₂, c₂) e)) =
      X z (a₁, b₁) * Y (b₂, c₂) e * ((if a₁ = a then 1 else 0) * (if b₁ = b₂ then 1 else 0) *
        (if c = c₂ then 1 else 0)) := by
    intro b₂ c₂ a₁ b₁
    rw [← eU, ← eV, ← eW]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [sum_perm3c]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [key, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem mul_submatrix_cols {α β γ δ : Type} [Fintype β] (X : Matrix α β ℂ) (Y : Matrix β γ ℂ) (f : δ → γ) :
    X * Y.submatrix id f = (X * Y).submatrix id f := by
  ext i j
  simp only [Matrix.mul_apply, submatrix_apply, id]

/-- Unitaries on the inner factors of an insertion cancel. -/
theorem assoc_cancel_right (Y : Matrix E (B × A) ℂ) (X : Matrix (A × C) Z ℂ) (U : Matrix A A' ℂ) (V : Matrix B B' ℂ)
    (W : Matrix C C' ℂ) (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1) (hW : W * Wᴴ = 1) :
    ((Y * (V ⊗ₖ U)) ⊗ₖ W) * (Vᴴ ⊗ₖ ((U ⊗ₖ W)ᴴ * X)).submatrix (Equiv.prodAssoc B' A' C') id =
      (Y ⊗ₖ (1 : Matrix C C ℂ)) * ((1 : Matrix B B ℂ) ⊗ₖ X).submatrix (Equiv.prodAssoc B A C) id := by
  have eU : ∀ a₁ a, ∑ a', U a₁ a' * star (U a a') = if a₁ = a then 1 else 0 := fun a₁ a => by
    have := congrFun (congrFun hU a₁) a
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using this
  have eV : ∀ b₁ b, ∑ b', V b₁ b' * star (V b b') = if b₁ = b then 1 else 0 := fun b₁ b => by
    have := congrFun (congrFun hV b₁) b
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using this
  have eW : ∀ c₁ c, ∑ c', W c₁ c' * star (W c c') = if c₁ = c then 1 else 0 := fun c₁ c => by
    have := congrFun (congrFun hW c₁) c
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using this
  ext ⟨e, c⟩ ⟨b, z⟩
  simp only [Matrix.mul_apply, submatrix_apply, id, Equiv.prodAssoc_apply, kroneckerMap_apply, conjTranspose_apply,
    Fintype.sum_prod_type, Matrix.one_apply, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [sum_perm7c]
  have key : ∀ (a₂ : A) (c₂ : C) (b₁ : B) (a₁ : A), ∑ b', ∑ a', ∑ c', Y e (b₁, a₁) * (V b₁ b' * U a₁ a') * W c c' *
      (star (V b b') * (star (U a₂ a') * star (W c₂ c') * X (a₂, c₂) z)) =
      Y e (b₁, a₁) * X (a₂, c₂) z * ((if b₁ = b then 1 else 0) * (if a₁ = a₂ then 1 else 0) *
        (if c = c₂ then 1 else 0)) := by
    intro a₂ c₂ b₁ a₁
    rw [← eU, ← eV, ← eW]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [sum_perm3c]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [key, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

end Cancel

section TildeLemmas

/-- Sums in the order `4 3 1 2`. -/
theorem sum_perm4d {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ p : A × B × C × D, f p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ d, ∑ c, ∑ a, ∑ b, f a b c d = ∑ p : D × C × A × B, f p.2.2.1 p.2.2.2 p.2.1 p.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2, p.2.2.1, p.1, p.2.1)
      invFun := fun p => (p.2.2.1, p.2.2.2, p.2.1, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl


variable {A B C C' R : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype C'] [DecidableEq C'] [Fintype R] [DecidableEq R]

theorem kron_one_mul_tilde2 (X : Matrix C' C ℂ) (g : Matrix C (A × B) ℂ) (ΦB : Matrix (B × R) (R × B) ℂ)
    (m : Matrix R (R × R) ℂ) : (X ⊗ₖ (1 : Matrix R R ℂ)) * tilde2 g ΦB m = tilde2 (X * g) ΦB m := by
  ext ⟨c, r⟩ ⟨⟨a, ra⟩, ⟨b, rb⟩⟩
  simp only [Matrix.mul_apply, tilde2, of_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.mul_sum, Finset.sum_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sum_perm3b]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem tilde2_mul_cuts (f : Matrix C (A × B) ℂ) (ΦB : Matrix (B × R) (R × B) ℂ) (m : Matrix R (R × R) ℂ)
    (Qa : Matrix A A ℂ) (Qb : Matrix B B ℂ) (hQ : ΦB * ((1 : Matrix R R ℂ) ⊗ₖ Qb) = (Qb ⊗ₖ (1 : Matrix R R ℂ)) * ΦB) :
    tilde2 f ΦB m * ((Qa ⊗ₖ (1 : Matrix R R ℂ)) ⊗ₖ (Qb ⊗ₖ (1 : Matrix R R ℂ))) = tilde2 (f * (Qa ⊗ₖ Qb)) ΦB m := by
  have hQe : ∀ b' r' r₁ b₁, ∑ b₂, ΦB (b', r') (r₁, b₂) * Qb b₂ b₁ = ∑ b₃, Qb b' b₃ * ΦB (b₃, r') (r₁, b₁) := by
    intro b' r' r₁ b₁
    have := congrFun (congrFun hQ (b', r')) (r₁, b₁)
    simpa only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] using this
  ext ⟨c, r⟩ ⟨⟨a₁, r₁⟩, ⟨b₁, r₂⟩⟩
  simp only [Matrix.mul_apply, tilde2, of_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  calc _ = ∑ a', ∑ b', ∑ r', ∑ b₃, f c (a', b') * m r (r', r₂) * Qa a' a₁ * (Qb b' b₃ * ΦB (b₃, r') (r₁, b₁)) := by
        refine Finset.sum_congr rfl fun a' _ => ?_
        simp only [Finset.sum_mul]
        rw [sum_perm3b]
        refine Finset.sum_congr rfl fun b' _ => ?_
        refine Finset.sum_congr rfl fun r' _ => ?_
        rw [← Finset.mul_sum, ← hQe, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [sum_perm4d]
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

end TildeLemmas

theorem submatrix_rows_mul {α β γ δ : Type} [Fintype β] (X : Matrix α β ℂ) (Y : Matrix β γ ℂ) (f : δ → α) :
    X.submatrix f id * Y = (X * Y).submatrix f id := by
  ext i j
  simp only [Matrix.mul_apply, submatrix_apply, id]

section Forms

variable {Hr Mr Er G0r : Type} [Fintype Hr] [DecidableEq Hr] [Fintype Mr] [DecidableEq Mr] [Fintype Er]
  [DecidableEq Er] [Fintype G0r] [DecidableEq G0r]

theorem contract_form (lcT : Matrix Hr (G0r × Hr) ℂ) (aNT : Matrix G0r (Hr × Mr) ℂ) (εT : Matrix Er (Mr × Hr) ℂ) :
    Matrix.of (fun p (q : Hr × Er) => ∑ ns : G0r, ∑ ht : Hr,
      lcT p (ns, ht) * ∑ mu : Mr, aNT ns (q.1, mu) * star (εT q.2 (mu, ht))) =
    lcT * (aNT ⊗ₖ (1 : Matrix Hr Hr ℂ)).submatrix id (Equiv.prodAssoc Hr Mr Hr).symm *
      ((1 : Matrix Hr Hr ℂ) ⊗ₖ εTᴴ) := by
  ext p ⟨h₁, e⟩
  simp only [of_apply, Matrix.mul_apply, submatrix_apply, id, Equiv.prodAssoc_symm_apply, kroneckerMap_apply,
    conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_mul, Finset.mul_sum]
  rw [sum_perm3c]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem insert_form (εT : Matrix Er (Mr × Hr) ℂ) (aNT : Matrix G0r (Hr × Mr) ℂ) (rcT : Matrix Mr (Mr × G0r) ℂ) :
    Matrix.of (fun (p : Er × Mr) (q : Mr) => ∑ mu : Mr, ∑ hv : Hr,
      εT p.1 (mu, hv) * ∑ nw : G0r, star (aNT nw (hv, p.2)) * star (rcT q (mu, nw))) =
    (εT ⊗ₖ (1 : Matrix Mr Mr ℂ)) * (((1 : Matrix Mr Mr ℂ) ⊗ₖ aNTᴴ).submatrix (Equiv.prodAssoc Mr Hr Mr) id * rcTᴴ) := by
  ext ⟨e, m₂⟩ m₁
  simp only [of_apply, Matrix.mul_apply, submatrix_apply, id, Equiv.prodAssoc_apply, kroneckerMap_apply,
    conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_mul, Finset.mul_sum]

end Forms

section Blocks

/-- Sums with the first one last. -/
theorem sum_perm5e {A B C D F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F]
    (f : A → B → C → D → F → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, f a b c d e := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ p : A × B × C × D × F, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, f a b c d e = ∑ p : B × C × D × F × A, f p.2.2.2.2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, p.1)
      invFun := fun p => (p.2.2.2.2, p.1, p.2.1, p.2.2.1, p.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl


/-- Sums with the first one last. -/
theorem sum_perm7d {A B C D F G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F] [Fintype G] [Fintype I]
    (f : A → B → C → D → F → G → I → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, f a b c d e g i = ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ a, f a b c d e g i := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, f a b c d e g i = ∑ p : A × B × C × D × F × G × I, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ i, ∑ a, f a b c d e g i = ∑ p : B × C × D × F × G × I × A, f p.2.2.2.2.2.2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2, p.1)
      invFun := fun p => (p.2.2.2.2.2.2, p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Sums in the order `2 4 1 5 3`. -/
theorem sum_perm5d {A B C D F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F]
    (f : A → B → C → D → F → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ b, ∑ d, ∑ a, ∑ e, ∑ c, f a b c d e := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ p : A × B × C × D × F, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ b, ∑ d, ∑ a, ∑ e, ∑ c, f a b c d e = ∑ p : B × D × A × F × C, f p.2.2.1 p.1 p.2.2.2.2 p.2.1 p.2.2.2.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.1, p.2.2.2.1, p.1, p.2.2.2.2, p.2.2.1)
      invFun := fun p => (p.2.2.1, p.1, p.2.2.2.2, p.2.1, p.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl


variable {Hr Mr Er H' M' E' Xo R : Type} [Fintype Hr] [DecidableEq Hr] [Fintype Mr] [DecidableEq Mr] [Fintype Er]
  [DecidableEq Er] [Fintype H'] [DecidableEq H'] [Fintype M'] [DecidableEq M'] [Fintype E'] [DecidableEq E']
  [Fintype Xo] [DecidableEq Xo] [Fintype R] [DecidableEq R]

/-- **A contraction conjugated by unitaries on its wires.** -/
theorem conj_contract (Uh : Matrix Hr H' ℂ) (Um : Matrix Mr M' ℂ) (UE : Matrix Er E' ℂ) (hE : UEᴴ * UE = 1)
    (A : Matrix H' (H' × E') ℂ) (B : Matrix (E' × M') M' ℂ) :
    (Uh ⊗ₖ Um) * ((A ⊗ₖ (1 : Matrix M' M' ℂ)).submatrix id (Equiv.prodAssoc H' E' M').symm *
        ((1 : Matrix H' H' ℂ) ⊗ₖ B)) * (Uh ⊗ₖ Um)ᴴ =
      ((Uh * A * (Uh ⊗ₖ UE)ᴴ) ⊗ₖ (1 : Matrix Mr Mr ℂ)).submatrix id (Equiv.prodAssoc Hr Er Mr).symm *
        ((1 : Matrix Hr Hr ℂ) ⊗ₖ ((UE ⊗ₖ Um) * B * Umᴴ)) := by
  have eE : ∀ e₁ e₂ : E', ∑ x, star (UE x e₁) * UE x e₂ = if e₁ = e₂ then 1 else 0 := fun e₁ e₂ => by
    have := congrFun (congrFun hE e₁) e₂
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using this
  ext ⟨h, m⟩ ⟨h₁, m₁⟩
  simp only [Matrix.mul_apply, submatrix_apply, id, Equiv.prodAssoc_symm_apply, kroneckerMap_apply, conjTranspose_apply,
    Fintype.sum_prod_type, Matrix.one_apply, star_mul', mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_mul, Finset.mul_sum]
  symm
  rw [sum_perm7d]
  have key : ∀ (m₁' : M') (e₂ : E') (m' : M') (h₁' : H') (e₁ : E') (h' : H'), ∑ x : Er, Uh h h' * A h' (h₁', e₁) *
      (star (Uh h₁ h₁') * star (UE x e₁)) * (UE x e₂ * Um m m' * B (e₂, m') m₁' * star (Um m₁ m₁')) =
      Uh h h' * A h' (h₁', e₁) * star (Uh h₁ h₁') * (Um m m' * B (e₂, m') m₁' * star (Um m₁ m₁')) *
        (if e₁ = e₂ then 1 else 0) := by
    intro m₁' e₂ m' h₁' e₁ h'
    rw [← eE, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [key, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum_perm5d, sum_perm5e]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Blocks

section KBlock

/-- Sums in the order `5 3 4 1 2`. -/
theorem sum_perm5f {A B C D F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype F]
    (f : A → B → C → D → F → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ e, ∑ c, ∑ d, ∑ a, ∑ b, f a b c d e := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ p : A × B × C × D × F, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  have h2 : ∑ e, ∑ c, ∑ d, ∑ a, ∑ b, f a b c d e = ∑ p : F × C × D × A × B, f p.2.2.2.1 p.2.2.2.2 p.2.1 p.2.2.1 p.1 := by
    simp (config := { maxSteps := 4000000 }) only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.2, p.2.2.1, p.2.2.2.1, p.1, p.2.1)
      invFun := fun p => (p.2.2.2.1, p.2.2.2.2, p.2.1, p.2.2.1, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl


variable {E M X R : Type} [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X]
  [Fintype R] [DecidableEq R]

/-- The insertion followed by the passage of `X` through the host, as a map `X ⊗ M → E ⊗ (X ⊗ M)`. -/
def insPass (S : Matrix (E × X) (X × E) ℂ) (ι : Matrix (E × M) M ℂ) : Matrix (E × (X × M)) (X × M) ℂ :=
  Matrix.of fun p q => ((passageBlock S p.2.1 q.1 ⊗ₖ (1 : Matrix M M ℂ)) * ι) (p.1, p.2.2) q.2

/-- **The blocks of the insertion beside `ℛ` after the passage of `X`** through `E ⊗ ℛ`. -/
theorem absKT_block (ι : Matrix (E × M) M ℂ) (S : Matrix (E × X) (X × E) ℂ) (ρ : Matrix (R × X) (X × R) ℂ)
    (ΦM : Matrix (M × R) (R × M) ℂ) (m : Matrix R (R × R) ℂ) (y x : X) :
    ((∑ h, passageBlock S h x ⊗ₖ passageBlock ρ y h) ⊗ₖ (1 : Matrix (M × R) (M × R) ℂ)) * absKT ι ΦM m =
      Matrix.of fun (p : (E × R) × (M × R)) (q : M × R) =>
        absKT (insPass S ι) (successiveCarrierPassage ρᴴ ΦM) m (p.1, ((y, p.2.1), p.2.2)) ((x, q.1), q.2) := by
  ext ⟨⟨e, ra⟩, ⟨m₂, rb⟩⟩ ⟨m₁, r⟩
  simp only [Matrix.mul_apply, of_apply, absKT, insPass, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    Matrix.sum_apply, passageBlock, successiveCarrierPassage_apply, conjTranspose_apply, star_sum, star_mul',
    star_star, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  rw [sum_perm5f]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end KBlock

section Shores

variable {q : ℕ} {Pq : Presentation q q} {R₀ : ResiduePalette Pq} {D : FramedProductData Pq R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) {n P : ℕ} (s : Fin (n + 2) → Bool) (t : Fin P → Bool)
  (pc : (shoreFamily M).Tup s → ℂ) (c : ℝ)


/-- **A concatenation over the longer lists, read through `Γ`, is the concatenation beside `ℛ`.** -/
theorem rawConc_eq (S S' : List Bool) :
    (longConcat (shoreFamily M) s t ((shoreKindCharts M).strCarrier S) ((shoreKindCharts M).strCarrier S')).submatrix
        (fun p : ((shoreFamily M).Tup s × strType q (S ++ S')) × (shoreFamily M).Tup t => ((p.1.1, strAppendEquiv S S' p.1.2), p.2)) id =
      tilde2 (strConcat (shoreKindCharts M) s S S') (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier S')) ((shoreFamily M).frameMul t) := by
  rw [longConcat_eq_tilde2, strConcat_eq_concatGen_sub]
  ext p q'
  rfl

theorem hostConcRaw_eq :
    hostConcRaw M s t = tilde2 (strConcatTo (shoreKindCharts M) s [true] [false] (padded []) rfl)
      (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])) ((shoreFamily M).frameMul t) :=
  rawConc_eq M s t [true] [false]

theorem leftConcRaw_eq :
    leftConcRaw M s t = tilde2 (strConcatTo (shoreKindCharts M) s [] [false] [false] rfl) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])) ((shoreFamily M).frameMul t) :=
  rawConc_eq M s t [] [false]

theorem rightConcRaw_eq :
    rightConcRaw M s t = tilde2 (strConcatTo (shoreKindCharts M) s [true] [] [true] rfl) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [])) ((shoreFamily M).frameMul t) :=
  rawConc_eq M s t [true] []

set_option maxHeartbeats 1000000 in
/-- **The normalised cap over the longer lists, read through `Γ`, is the normalised cap beside `ℛ`**, the leg `M`
commuting with the passage of `ℛ`. -/
theorem normCapRaw_eq
    (hPm : longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]) * ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ legMs (q := q) s pc) =
      (legMs (q := q) s pc ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) * longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) :
    longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier []) * normCapRaw M s t pc c =
      tilde2 (normCapN M s pc c) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) ((shoreFamily M).frameMul t) := by
  have hL : legCapRaw M s t pc = (tilde2 (legCap (shoreKindCharts M) s pc) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) ((shoreFamily M).frameMul t)).submatrix
      ((shoreFamily M).tupJoinEquiv t s).symm id := by
    have e1 : legCapRaw M s t pc = ((((cupMap (shoreFamily M) (q := q) s)ᴴ ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        tilde2 (strConcatTo (shoreKindCharts M) s [false] [true] [false, true] rfl) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) ((shoreFamily M).frameMul t) *
        ((legHs (shoreKindCharts M) s pc ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) ⊗ₖ
          (legMs (q := q) s pc ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ))))).submatrix
        ((shoreFamily M).tupJoinEquiv t s).symm id := by
      rw [legCapRaw]
      erw [rawConc_eq M s t [false] [true]]
      rw [conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one, submatrix_rows_mul, submatrix_rows_mul]
      rfl
    have eL : legCap (shoreKindCharts M) s pc = (cupMap (shoreFamily M) (q := q) s)ᴴ *
        strConcatTo (shoreKindCharts M) s [false] [true] [false, true] rfl *
        (legHs (shoreKindCharts M) s pc ⊗ₖ legMs (q := q) s pc) := by
      unfold legCap; rfl
    rw [e1, Matrix.mul_assoc, tilde2_mul_cuts _ _ _ _ _ hPm, kron_one_mul_tilde2, eL, Matrix.mul_assoc]
  rw [longOut_nil_mul, normCapRaw, hL]
  ext ⟨⟨g, u⟩, r⟩ q'
  have ej : ((shoreFamily M).tupJoinEquiv t s).symm ((shoreFamily M).tupJoin t s g r) = (g, r) :=
    (shoreFamily M).tupSplit_tupJoin t s g r
  simp only [submatrix_apply, Matrix.smul_apply, id, ej, normCapN, tilde2, of_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem kron_mul_sub_one {α α' β β' γ δ : Type} [Fintype α'] [Fintype β'] [DecidableEq β']
    (A : Matrix α α' ℂ) (B : Matrix β β' ℂ) (Cm : Matrix α' γ ℂ) (e : δ → γ × β') :
    (A ⊗ₖ B) * (Cm ⊗ₖ (1 : Matrix β' β' ℂ)).submatrix id e = ((A * Cm) ⊗ₖ B).submatrix id e := by
  rw [mul_submatrix_cols, ← mul_kronecker_mul, Matrix.mul_one]

set_option maxHeartbeats 1000000 in
/-- **The contraction over the longer lists, read through `Γ`** (Lemma 15.56, (iii)): the contraction beside `ℛ`
built from the concatenations and the cap beside `ℛ`. -/
theorem capCon_conj (hpc : IsPlace M s pc)
    (hPm : longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]) *
        ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ legMs (q := q) s pc) =
      (legMs (q := q) s pc ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) :
    longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]) *
        capCon M (n := P + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c *
        (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]) ⊗ₖ
          longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded [])))ᴴ =
      tilde2 (strConcatTo (shoreKindCharts M) s [] [false] [false] rfl)
          (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])) ((shoreFamily M).frameMul t) *
        (tilde2 (normCapN M s pc c) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
          ((shoreFamily M).frameMul t) ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × (shoreFamily M).Tup t)
            (((shoreFamily M).Tup s × strType q [false]) × (shoreFamily M).Tup t) ℂ)).submatrix id
          (Equiv.prodAssoc _ _ _).symm *
        ((1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × (shoreFamily M).Tup t)
            (((shoreFamily M).Tup s × strType q [false]) × (shoreFamily M).Tup t) ℂ) ⊗ₖ
          (tilde2 (strConcatTo (shoreKindCharts M) s [true] [false] (padded []) rfl)
            (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])) ((shoreFamily M).frameMul t))ᴴ) := by
  set Γh := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]) with hΓh
  set Γm := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]) with hΓm
  set ΓE := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded [])) with hΓE
  set Γ0 := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier []) with hΓ0
  have uh := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])
  have um := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])
  have uE := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded []))
  have hl := longOut_leftConc M s t
  have hE := longOut_hostConc M s t
  have hN : Γ0 * normCapN M (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c =
      tilde2 (normCapN M s pc c) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
        ((shoreFamily M).frameMul t) * (Γh ⊗ₖ Γm) := by
    rw [normCapN_appended M s t pc c hpc, ← Matrix.mul_assoc, normCapRaw_eq M s t pc c hPm]
  have hEc : ((1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false])
      ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false]) ℂ) ⊗ₖ (strConcatTo (shoreKindCharts M) (CodeFamily.appendSort t s) [true] [false]
      (padded []) rfl)ᴴ) * (Γh ⊗ₖ ΓE)ᴴ = Γhᴴ ⊗ₖ ((Γm ⊗ₖ Γh)ᴴ * (hostConcRaw M s t)ᴴ) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, Matrix.one_mul, ← conjTranspose_mul, ← conjTranspose_mul, hE]
    rfl
  unfold capCon
  calc _ = (Γh * strConcatTo (shoreKindCharts M) (CodeFamily.appendSort t s) [] [false] [false] rfl) *
        ((normCapN M (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false])
            ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false]) ℂ)).submatrix id (Equiv.prodAssoc _ _ _).symm *
        (((1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false])
            ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false]) ℂ) ⊗ₖ (strConcatTo (shoreKindCharts M) (CodeFamily.appendSort t s) [true] [false]
          (padded []) rfl)ᴴ) * (Γh ⊗ₖ ΓE)ᴴ)) := by simp only [Matrix.mul_assoc]; rfl
    _ = leftConcRaw M s t * (((Γ0 * normCapN M (CodeFamily.appendSort t s)
          ((shoreFamily M).appendedConst t s pc) c) ⊗ₖ Γh).submatrix id (Equiv.prodAssoc _ _ _).symm *
        (Γhᴴ ⊗ₖ ((Γm ⊗ₖ Γh)ᴴ * (hostConcRaw M s t)ᴴ))) := by
          rw [hl, hEc, Matrix.mul_assoc, ← Matrix.mul_assoc (Γ0 ⊗ₖ Γh), kron_mul_sub_one]
          rfl
    _ = leftConcRaw M s t * ((tilde2 (normCapN M s pc c) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
          ((shoreFamily M).frameMul t) ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × (shoreFamily M).Tup t)
            (((shoreFamily M).Tup s × strType q [false]) × (shoreFamily M).Tup t) ℂ)).submatrix id
          (Equiv.prodAssoc _ _ _).symm *
        ((1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × (shoreFamily M).Tup t)
            (((shoreFamily M).Tup s × strType q [false]) × (shoreFamily M).Tup t) ℂ) ⊗ₖ (hostConcRaw M s t)ᴴ)) := by
          rw [hN, assoc_cancel_left _ _ _ _ _ uh.1 um.1 uh.1]
    _ = _ := by rw [leftConcRaw_eq, hostConcRaw_eq, Matrix.mul_assoc]

set_option maxHeartbeats 1000000 in
/-- **The insertion over the longer lists, read through `Γ`** (Lemma 15.56, (iii)): the insertion beside `ℛ` built
from the concatenations and the cap beside `ℛ`. -/
theorem cupIns_conj (hpc : IsPlace M s pc)
    (hPm : longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]) *
        ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ legMs (q := q) s pc) =
      (legMs (q := q) s pc ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) :
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded [])) ⊗ₖ
        longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) *
      cupIns M (n := P + n) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c *
      (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))ᴴ =
    (tilde2 (strConcatTo (shoreKindCharts M) s [true] [false] (padded []) rfl)
        (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])) ((shoreFamily M).frameMul t) ⊗ₖ
        (1 : Matrix (((shoreFamily M).Tup s × strType q [true]) × (shoreFamily M).Tup t)
          (((shoreFamily M).Tup s × strType q [true]) × (shoreFamily M).Tup t) ℂ)) *
      (((1 : Matrix (((shoreFamily M).Tup s × strType q [true]) × (shoreFamily M).Tup t)
          (((shoreFamily M).Tup s × strType q [true]) × (shoreFamily M).Tup t) ℂ) ⊗ₖ
          (tilde2 (normCapN M s pc c) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
            ((shoreFamily M).frameMul t))ᴴ).submatrix (Equiv.prodAssoc _ _ _) id *
        (tilde2 (strConcatTo (shoreKindCharts M) s [true] [] [true] rfl)
          (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [])) ((shoreFamily M).frameMul t))ᴴ) := by
  set Γh := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]) with hΓh
  set Γm := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]) with hΓm
  set ΓE := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (padded [])) with hΓE
  set Γ0 := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier []) with hΓ0
  have uh := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false])
  have um := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])
  have hr := longOut_rightConc M s t
  have hE := longOut_hostConc M s t
  have hN : Γ0 * normCapN M (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c =
      tilde2 (normCapN M s pc c) (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))
        ((shoreFamily M).frameMul t) * (Γh ⊗ₖ Γm) := by
    rw [normCapN_appended M s t pc c hpc, ← Matrix.mul_assoc, normCapRaw_eq M s t pc c hPm]
  have hA : ((1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true])
          ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true]) ℂ) ⊗ₖ (normCapN M (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c)ᴴ) *
      (Γm * strConcatTo (shoreKindCharts M) (CodeFamily.appendSort t s) [true] [] [true] rfl)ᴴ =
      (Γmᴴ ⊗ₖ ((Γh ⊗ₖ Γm)ᴴ * (tilde2 (normCapN M s pc c)
        (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) ((shoreFamily M).frameMul t))ᴴ)) *
      (rightConcRaw M s t)ᴴ := by
    rw [hr, conjTranspose_mul, conjTranspose_kronecker, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
      ← conjTranspose_mul, hN, conjTranspose_mul]
    rfl
  unfold cupIns cupInsN
  calc _ = ((ΓE * strConcatTo (shoreKindCharts M) (CodeFamily.appendSort t s) [true] [false] (padded []) rfl) ⊗ₖ Γm) *
        ((((1 : Matrix ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true])
          ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true]) ℂ) ⊗ₖ (normCapN M (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) c)ᴴ) *
          (Γm * strConcatTo (shoreKindCharts M) (CodeFamily.appendSort t s) [true] [] [true] rfl)ᴴ).submatrix
            (Equiv.prodAssoc _ _ _) id) := by
        rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, submatrix_rows_mul,
          Matrix.mul_assoc, conjTranspose_mul]
        rfl
    _ = ((hostConcRaw M s t * (Γm ⊗ₖ Γh)) ⊗ₖ Γm) *
        ((Γmᴴ ⊗ₖ ((Γh ⊗ₖ Γm)ᴴ * (tilde2 (normCapN M s pc c)
          (longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true])) ((shoreFamily M).frameMul t))ᴴ)).submatrix
            (Equiv.prodAssoc _ _ _) id * (rightConcRaw M s t)ᴴ) := by
        rw [hA, ← submatrix_rows_mul, hE]
        rfl
    _ = _ := by
        rw [← Matrix.mul_assoc, assoc_cancel_right _ _ _ _ _ uh.1 um.1 um.1, Matrix.mul_assoc, hostConcRaw_eq,
          rightConcRaw_eq]

end Shores

end SymPlGH.Paper.Section15Steps
