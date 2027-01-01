module

public import SymPlGH.Paper.Section15StepsBundlesLongerRealisations
public import SymPlGH.Paper.Section15StepsBundlesStrings
public import SymPlGH.Paper.Section15StepsBundlesObjectBraid
public import SymPlGH.Paper.Section15StepsLiftsPassingRealisable

/-!
# Section 15.11, Lemma 15.56 (vi): the passages read through the realisations over the longer lists

For the list algebra `𝒩' = 𝒩 ⊗ ℛ` with further numbers, a realisation `ρ` of a lift over `𝒩` and the realisation
`ρ' = Γ^* (ρ ⊗ 1)` of the lift over `𝒩'`: if the passages `R'_T` over `𝒩'` are the passages `R_T` over `𝒩` beside the
identity of `ℛ`, then the passages `R'_T` read through `ρ'` are the passages `R_T` read through `ρ`, beside the
identity of `ℛ` and read through `Γ`; so they are realisable when those over `𝒩` are.

* `tilde2_submatrix`, `longOut_strConcat_tilde2`: `Γ ε'_{S,S'} = ε̃_{S,S'} (Γ_S ⊗ Γ_{S'})`;
* `tilde2_mul_realised`: the concatenation beside `ℛ` after `ρ`, by the passage `τ` carried by `ρ`;
* `longPassIn_eq_one`, `longPassIn_tilde2_adjoint`: the source comparison against the adjoint concatenation;
* `realisedPass_beside`: the passage read through `ρ'` is the passage read through `ρ` beside `ℛ`, through `Γ`;
* `passagesRealised_beside`: **the passages read through `ρ'` are realisable**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {A B C D L U' R : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
  [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L] [Fintype U'] [DecidableEq U']
  [Fintype R] [DecidableEq R]

/-- Four nested sums in another order. -/
theorem objSum4_perm {A0 A1 A2 A3 : Type} [Fintype A0] [Fintype A1] [Fintype A2] [Fintype A3]
    (f : A0 → A1 → A2 → A3 → ℂ) :
    ∑ a0, ∑ a1, ∑ a2, ∑ a3, f a0 a1 a2 a3 = ∑ a3, ∑ a0, ∑ a2, ∑ a1, f a0 a1 a2 a3 := by
  simp only [← Finset.sum_product']
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2, p.1, p.2.2.1, p.2.1)
      invFun := fun p => (p.2.1, p.2.2.2, p.2.2.1, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Six nested sums in another order. -/
theorem objSum6_perm {A0 A1 A2 A3 A4 A5 : Type} [Fintype A0] [Fintype A1] [Fintype A2] [Fintype A3] [Fintype A4]
    [Fintype A5] (f : A0 → A1 → A2 → A3 → A4 → A5 → ℂ) :
    ∑ a0, ∑ a1, ∑ a2, ∑ a3, ∑ a4, ∑ a5, f a0 a1 a2 a3 a4 a5 =
      ∑ a3, ∑ a4, ∑ a5, ∑ a2, ∑ a0, ∑ a1, f a0 a1 a2 a3 a4 a5 := by
  simp only [← Finset.sum_product']
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, p.2.2.1, p.1, p.2.1)
      invFun := fun p => (p.2.2.2.2.1, p.2.2.2.2.2, p.2.2.2.1, p.1, p.2.1, p.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- The concatenation beside `ℛ` of a map read on its rows through a relabelling. -/
theorem tilde2_submatrix (f : Matrix C (A × B) ℂ) (g : D → C) (ΦB : Matrix (B × R) (R × B) ℂ)
    (m : Matrix R (R × R) ℂ) :
    tilde2 (f.submatrix g id) ΦB m = (tilde2 f ΦB m).submatrix (fun p => (g p.1, p.2)) id := by
  ext p q
  simp only [tilde2, of_apply, submatrix_apply, id]

/-- **The concatenation beside `ℛ` after a realisation**: if `ρ` carries the passage `τ` to the passage `Φ_B`, then
`ε̃ (Γ ⊗ (ρ ⊗ 1)) = (ε (1 ⊗ ρ) ⊗ 1) · longPassOut Γ τ m`. -/
theorem tilde2_mul_realised (f : Matrix C (A × B) ℂ) (ΦB : Matrix (B × R) (R × B) ℂ) (m : Matrix R (R × R) ℂ)
    (Γ : Matrix (A × R) U' ℂ) (ρ : Matrix B L ℂ) (τ : Matrix (L × R) (R × L) ℂ)
    (h : (ρ ⊗ₖ (1 : Matrix R R ℂ)) * τ = ΦB * ((1 : Matrix R R ℂ) ⊗ₖ ρ)) :
    tilde2 f ΦB m * (Γ ⊗ₖ (ρ ⊗ₖ (1 : Matrix R R ℂ))) =
      ((f * ((1 : Matrix A A ℂ) ⊗ₖ ρ)) ⊗ₖ (1 : Matrix R R ℂ)) * longPassOut Γ τ m := by
  have he : ∀ (b' : B) (r₁ ra : R) (l : L),
      ∑ b, ΦB (b', r₁) (ra, b) * ρ b l = ∑ l', ρ b' l' * τ (l', r₁) (ra, l) := by
    intro b' r₁ ra l
    have e := congrFun (congrFun h (b', r₁)) (ra, l)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] at e
    exact e.symm
  ext ⟨c, r⟩ ⟨u', ⟨l, r'⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, tilde2, longPassOut, of_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  calc ∑ a, ∑ ra, ∑ b, (∑ b', ∑ r₁, f c (a, b') * m r (r₁, r') * ΦB (b', r₁) (ra, b)) * (Γ (a, ra) u' * ρ b l)
      = ∑ a, ∑ ra, ∑ b', ∑ r₁, f c (a, b') * m r (r₁, r') * Γ (a, ra) u' * (∑ b, ΦB (b', r₁) (ra, b) * ρ b l) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun ra _ => ?_
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [tauSum3a]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, ∑ ra, ∑ b', ∑ r₁, f c (a, b') * m r (r₁, r') * Γ (a, ra) u' * (∑ l', ρ b' l' * τ (l', r₁) (ra, l)) := by
        simp only [he]
    _ = _ := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [objSum4_perm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

/-- The source comparison through `Γ` is the source comparison without `Γ`, followed by `Γ`. -/
theorem longPassIn_eq_one (Γ : Matrix (A × R) U' ℂ) (Φ : Matrix (A × R) (R × A) ℂ) (m : Matrix R (R × R) ℂ) :
    longPassIn (V := B) Γ Φ m =
      longPassIn (V := B) (1 : Matrix (A × R) (A × R) ℂ) Φ m * ((1 : Matrix (B × R) (B × R) ℂ) ⊗ₖ Γ) := by
  ext ⟨⟨b₀, a₀⟩, r₀⟩ ⟨⟨b₁, ρ₀⟩, u'⟩
  simp only [longPassIn, longPassFurther, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq]
  simp only [ite_and, mul_ite, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  split_ifs with h
  · simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun r₁ _ => ?_
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rfl

/-- **The source comparison against the adjoint concatenation beside `ℛ`**: for `Γ Γ^* = 1`, `Φ Φ^* = 1` and
`m m^* = 1`, `longPassIn Γ Φ m (1 ⊗ Γ^*) ε̃^* = ε^* ⊗ 1`. -/
theorem longPassIn_tilde2_adjoint (g : Matrix C (B × A) ℂ) (Φ : Matrix (A × R) (R × A) ℂ) (m : Matrix R (R × R) ℂ)
    (Γ : Matrix (A × R) U' ℂ) (hΓ : Γ * Γᴴ = 1) (hΦ : Φ * Φᴴ = 1) (hm : m * mᴴ = 1) :
    longPassIn (V := B) Γ Φ m * ((1 : Matrix (B × R) (B × R) ℂ) ⊗ₖ Γᴴ) * (tilde2 g Φ m)ᴴ =
      gᴴ ⊗ₖ (1 : Matrix R R ℂ) := by
  have hΦe : ∀ (a₀ a' : A) (b r₂ : R), ∑ ρ₀, ∑ a, Φ (a₀, b) (ρ₀, a) * star (Φ (a', r₂) (ρ₀, a)) =
      if a₀ = a' ∧ b = r₂ then 1 else 0 := by
    intro a₀ a' b r₂
    have e := congrFun (congrFun hΦ (a₀, b)) (a', r₂)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] at e
    exact e
  have hme : ∀ (r₀ r : R), ∑ b, ∑ r₁, m r₀ (b, r₁) * star (m r (b, r₁)) = if r₀ = r then 1 else 0 := by
    intro r₀ r
    have e := congrFun (congrFun hm r₀) r
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, Matrix.one_apply] at e
    exact e
  rw [longPassIn_eq_one, Matrix.mul_assoc _ ((1 : Matrix (B × R) (B × R) ℂ) ⊗ₖ Γ), ← mul_kronecker_mul,
    Matrix.one_mul, hΓ, one_kronecker_one, Matrix.mul_one]
  ext ⟨⟨b₀, a₀⟩, r₀⟩ ⟨c, r⟩
  simp only [longPassIn, longPassFurther, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, Matrix.one_apply,
    conjTranspose_apply, tilde2, kroneckerMap_apply, Prod.mk.injEq]
  simp only [ite_and, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  calc ∑ ρ₀, ∑ a, ∑ ra, ∑ a', ∑ r₂, ∑ b,
        Φ (a₀, b) (ρ₀, a) * m r₀ (b, ra) * (star (g c (b₀, a')) * star (m r (r₂, ra)) * star (Φ (a', r₂) (ρ₀, a)))
      = ∑ a', ∑ r₂, ∑ b, ∑ ra, star (g c (b₀, a')) * (m r₀ (b, ra) * star (m r (r₂, ra))) *
          (∑ ρ₀, ∑ a, Φ (a₀, b) (ρ₀, a) * star (Φ (a', r₂) (ρ₀, a))) := by
        simp only [Finset.mul_sum]
        rw [objSum6_perm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ b, ∑ ra, star (g c (b₀, a₀)) * (m r₀ (b, ra) * star (m r (b, ra))) := by
        simp only [hΦe, ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = _ := by
        simp only [← Finset.mul_sum, hme, mul_ite, mul_one, mul_zero]

end Generic

section Strings

variable {l r : ℕ} {Pr : Presentation l r} {R₀ : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R₀ F q) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)

/-- **The concatenation of strings over the longer lists, carried by `Γ`**, is the concatenation over `𝒩` beside `ℛ`:
`Γ_{S S'} ε'_{S,S'} = ε̃_{S,S'} (Γ_S ⊗ Γ_{S'})` (proof of Lemma 15.56, (i)–(iii)). -/
theorem longOut_strConcat_tilde2 (S S' : List Bool) :
    longOut F s t (K.strCarrier (S ++ S')) * strConcat K (CodeFamily.appendSort t s) S S' =
      tilde2 (strConcat K s S S') (longPhi F s t (K.strCarrier S')) (F.frameMul t) *
        (longOut F s t (K.strCarrier S) ⊗ₖ longOut F s t (K.strCarrier S')) := by
  rw [longOut_strConcat K s t S S', longConcat_eq_tilde2, strConcat_eq_concatGen_sub K s S S', tilde2_submatrix]

/-- **A passage read through the realisation over the longer lists** (Lemma 15.56, (vi)): if `ρ` carries the passage
`τ` of `ℛ` through the lift to its passage through `𝒩 ⊗ S`, and the passage `R'_T` over `𝒩'` is `R_T` beside the
identity of `ℛ`, then `R'_T` read through `ρ' = Γ_S^* (ρ ⊗ 1)` is `R_T` read through `ρ`, beside `ℛ` and through `Γ`. -/
theorem realisedPass_beside {L : Type} [Fintype L] [DecidableEq L] (S T : List Bool)
    (ρ : Matrix (F.Tup s × strType q S) L ℂ) (τ : Matrix (L × F.Tup t) (F.Tup t × L) ℂ)
    (hint : (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * τ =
      longPhi F s t (K.strCarrier S) * ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ ρ))
    (RT : Matrix ((F.Tup s × strType q T) × L) (L × (F.Tup s × strType q T)) ℂ)
    (RT' : Matrix ((F.Tup (CodeFamily.appendSort t s) × strType q T) × (L × F.Tup t))
      ((L × F.Tup t) × (F.Tup (CodeFamily.appendSort t s) × strType q T)) ℂ)
    (hpass : longPassOut (longOut F s t (K.strCarrier T)) τ (F.frameMul t) * RT' =
      (RT ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) *
        longPassIn (longOut F s t (K.strCarrier T)) (longPhi F s t (K.strCarrier T)) (F.frameMul t)) :
    strConcat K (CodeFamily.appendSort t s) T S *
        (((1 : Matrix (F.Tup (CodeFamily.appendSort t s) × strType q T)
            (F.Tup (CodeFamily.appendSort t s) × strType q T) ℂ) ⊗ₖ
            ((longOut F s t (K.strCarrier S))ᴴ * (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)))) * RT' *
          (((longOut F s t (K.strCarrier S))ᴴ * (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)))ᴴ ⊗ₖ
            (1 : Matrix (F.Tup (CodeFamily.appendSort t s) × strType q T)
              (F.Tup (CodeFamily.appendSort t s) × strType q T) ℂ))) *
        (strConcat K (CodeFamily.appendSort t s) S T)ᴴ =
      (longOut F s t (K.strCarrier (T ++ S)))ᴴ *
        ((strConcat K s T S * (((1 : Matrix (F.Tup s × strType q T) (F.Tup s × strType q T) ℂ) ⊗ₖ ρ) * RT *
            (ρᴴ ⊗ₖ (1 : Matrix (F.Tup s × strType q T) (F.Tup s × strType q T) ℂ))) *
          (strConcat K s S T)ᴴ) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) *
        longOut F s t (K.strCarrier (S ++ T)) := by
  set ρ' := (longOut F s t (K.strCarrier S))ᴴ * (ρ ⊗ₖ ((1 : Matrix (F.Tup t) (F.Tup t) ℂ))) with hρ'
  set LHS := strConcat K (CodeFamily.appendSort t s) T S *
      (((1 : Matrix (F.Tup (CodeFamily.appendSort t s) × strType q T)
        (F.Tup (CodeFamily.appendSort t s) × strType q T) ℂ) ⊗ₖ ρ') * RT' *
        (ρ'ᴴ ⊗ₖ (1 : Matrix (F.Tup (CodeFamily.appendSort t s) × strType q T)
          (F.Tup (CodeFamily.appendSort t s) × strType q T) ℂ))) *
      (strConcat K (CodeFamily.appendSort t s) S T)ᴴ with hLHS
  have uA := longOut_unitary F s t (K.strCarrier (T ++ S))
  have uB := longOut_unitary F s t (K.strCarrier (S ++ T))
  have uT := longOut_unitary F s t (K.strCarrier T)
  have uS := longOut_unitary F s t (K.strCarrier S)
  have key1 : ((longOut F s t (K.strCarrier T)) ⊗ₖ (longOut F s t (K.strCarrier S))) * ((1 : Matrix (F.Tup (CodeFamily.appendSort t s) × strType q T)
      (F.Tup (CodeFamily.appendSort t s) × strType q T) ℂ) ⊗ₖ ρ') = (longOut F s t (K.strCarrier T)) ⊗ₖ (ρ ⊗ₖ ((1 : Matrix (F.Tup t) (F.Tup t) ℂ))) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, hρ', ← Matrix.mul_assoc, uS.1, Matrix.one_mul]
  have key2 : (ρ'ᴴ ⊗ₖ (1 : Matrix (F.Tup (CodeFamily.appendSort t s) × strType q T)
      (F.Tup (CodeFamily.appendSort t s) × strType q T) ℂ)) * ((longOut F s t (K.strCarrier S)) ⊗ₖ (longOut F s t (K.strCarrier T)))ᴴ =
      ((ρᴴ ⊗ₖ ((1 : Matrix (F.Tup t) (F.Tup t) ℂ))) ⊗ₖ (1 : Matrix (F.Tup (CodeFamily.appendSort t s) × strType q T)
        (F.Tup (CodeFamily.appendSort t s) × strType q T) ℂ)) *
        ((1 : Matrix ((F.Tup s × strType q S) × F.Tup t) ((F.Tup s × strType q S) × F.Tup t) ℂ) ⊗ₖ (longOut F s t (K.strCarrier T))ᴴ) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hρ',
      conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, uS.1, Matrix.mul_one, conjTranspose_kronecker,
      conjTranspose_one]
  have hA := tilde2_mul_realised (strConcat K s T S) (longPhi F s t (K.strCarrier S)) (F.frameMul t) (longOut F s t (K.strCarrier T)) ρ τ hint
  have hC := longPassIn_compress (W := L) (L := F.Tup s × strType q S) (longOut F s t (K.strCarrier T)) (longPhi F s t (K.strCarrier T)) (F.frameMul t) ρᴴ
  have hB := longPassIn_tilde2_adjoint (strConcat K s S T) (longPhi F s t (K.strCarrier T)) (F.frameMul t) (longOut F s t (K.strCarrier T)) uT.1
    (longListPass_unitary F s t (K.strCarrier T)).1 (listMul_coisometry F t)
  have h0 : (longOut F s t (K.strCarrier (T ++ S))) * LHS * (longOut F s t (K.strCarrier (S ++ T)))ᴴ = ((longOut F s t (K.strCarrier (T ++ S))) * strConcat K (CodeFamily.appendSort t s) T S) *
      (((1 : Matrix (F.Tup (CodeFamily.appendSort t s) × strType q T)
        (F.Tup (CodeFamily.appendSort t s) × strType q T) ℂ) ⊗ₖ ρ') * RT' *
        (ρ'ᴴ ⊗ₖ (1 : Matrix (F.Tup (CodeFamily.appendSort t s) × strType q T)
          (F.Tup (CodeFamily.appendSort t s) × strType q T) ℂ))) *
      ((longOut F s t (K.strCarrier (S ++ T))) * strConcat K (CodeFamily.appendSort t s) S T)ᴴ := by
    rw [hLHS, conjTranspose_mul (longOut F s t (K.strCarrier (S ++ T)))]
    simp only [Matrix.mul_assoc]
  rw [longOut_strConcat_tilde2, longOut_strConcat_tilde2, conjTranspose_mul (tilde2 _ _ _)] at h0
  have h1 : (longOut F s t (K.strCarrier (T ++ S))) * LHS * (longOut F s t (K.strCarrier (S ++ T)))ᴴ =
      (strConcat K s T S * (((1 : Matrix (F.Tup s × strType q T) (F.Tup s × strType q T) ℂ) ⊗ₖ ρ) * RT *
          (ρᴴ ⊗ₖ (1 : Matrix (F.Tup s × strType q T) (F.Tup s × strType q T) ℂ))) *
        (strConcat K s S T)ᴴ) ⊗ₖ ((1 : Matrix (F.Tup t) (F.Tup t) ℂ)) := by
    rw [h0]
    calc _ = tilde2 (strConcat K s T S) (longPhi F s t (K.strCarrier S)) (F.frameMul t) * (((longOut F s t (K.strCarrier T)) ⊗ₖ (longOut F s t (K.strCarrier S))) * ((1 : Matrix (F.Tup (CodeFamily.appendSort t s) ×
            strType q T) (F.Tup (CodeFamily.appendSort t s) × strType q T) ℂ) ⊗ₖ ρ')) * RT' *
          ((ρ'ᴴ ⊗ₖ (1 : Matrix (F.Tup (CodeFamily.appendSort t s) × strType q T)
            (F.Tup (CodeFamily.appendSort t s) × strType q T) ℂ)) * ((longOut F s t (K.strCarrier S)) ⊗ₖ (longOut F s t (K.strCarrier T)))ᴴ) *
          (tilde2 (strConcat K s S T) (longPhi F s t (K.strCarrier T)) (F.frameMul t))ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = ((strConcat K s T S * ((1 : Matrix (F.Tup s × strType q T) (F.Tup s × strType q T) ℂ) ⊗ₖ ρ)) ⊗ₖ ((1 : Matrix (F.Tup t) (F.Tup t) ℂ))) *
          (longPassOut (longOut F s t (K.strCarrier T)) τ (F.frameMul t) * RT') * ((ρᴴ ⊗ₖ ((1 : Matrix (F.Tup t) (F.Tup t) ℂ))) ⊗ₖ (1 : Matrix (F.Tup (CodeFamily.appendSort t s) × strType q T)
            (F.Tup (CodeFamily.appendSort t s) × strType q T) ℂ)) *
          (((1 : Matrix ((F.Tup s × strType q S) × F.Tup t) ((F.Tup s × strType q S) × F.Tup t) ℂ) ⊗ₖ (longOut F s t (K.strCarrier T))ᴴ) *
            (tilde2 (strConcat K s S T) (longPhi F s t (K.strCarrier T)) (F.frameMul t))ᴴ) := by
          rw [key1, key2, hA]; simp only [Matrix.mul_assoc]
      _ = ((strConcat K s T S * ((1 : Matrix (F.Tup s × strType q T) (F.Tup s × strType q T) ℂ) ⊗ₖ ρ)) ⊗ₖ ((1 : Matrix (F.Tup t) (F.Tup t) ℂ))) *
          (RT ⊗ₖ ((1 : Matrix (F.Tup t) (F.Tup t) ℂ))) * (longPassIn (longOut F s t (K.strCarrier T)) (longPhi F s t (K.strCarrier T)) (F.frameMul t) * ((ρᴴ ⊗ₖ ((1 : Matrix (F.Tup t) (F.Tup t) ℂ))) ⊗ₖ (1 : Matrix (F.Tup (CodeFamily.appendSort t s) ×
            strType q T) (F.Tup (CodeFamily.appendSort t s) × strType q T) ℂ))) *
          (((1 : Matrix ((F.Tup s × strType q S) × F.Tup t) ((F.Tup s × strType q S) × F.Tup t) ℂ) ⊗ₖ (longOut F s t (K.strCarrier T))ᴴ) *
            (tilde2 (strConcat K s S T) (longPhi F s t (K.strCarrier T)) (F.frameMul t))ᴴ) := by
          rw [hpass]; simp only [Matrix.mul_assoc]
      _ = ((strConcat K s T S * ((1 : Matrix (F.Tup s × strType q T) (F.Tup s × strType q T) ℂ) ⊗ₖ ρ)) ⊗ₖ ((1 : Matrix (F.Tup t) (F.Tup t) ℂ))) *
          (RT ⊗ₖ ((1 : Matrix (F.Tup t) (F.Tup t) ℂ))) * ((ρᴴ ⊗ₖ (1 : Matrix (F.Tup s × strType q T) (F.Tup s × strType q T) ℂ)) ⊗ₖ ((1 : Matrix (F.Tup t) (F.Tup t) ℂ))) *
          (longPassIn (V := F.Tup s × strType q S) (longOut F s t (K.strCarrier T)) (longPhi F s t (K.strCarrier T)) (F.frameMul t) *
            ((1 : Matrix ((F.Tup s × strType q S) × F.Tup t) ((F.Tup s × strType q S) × F.Tup t) ℂ) ⊗ₖ (longOut F s t (K.strCarrier T))ᴴ) *
            (tilde2 (strConcat K s S T) (longPhi F s t (K.strCarrier T)) (F.frameMul t))ᴴ) := by
          rw [hC]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hB, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
  calc LHS = (longOut F s t (K.strCarrier (T ++ S)))ᴴ * ((longOut F s t (K.strCarrier (T ++ S))) * LHS * (longOut F s t (K.strCarrier (S ++ T)))ᴴ) * (longOut F s t (K.strCarrier (S ++ T))) := by
        simp only [← Matrix.mul_assoc]
        rw [uA.2, Matrix.one_mul, Matrix.mul_assoc, uB.2, Matrix.mul_one]
    _ = _ := by rw [h1]

/-- **The passages read through the realisation over the longer lists are realisable** (Lemma 15.56, (vi)): if the
passages `R_T` read through `ρ` are realisable over `𝒩`, `ρ` carries `τ` to the passage of `ℛ` through `𝒩 ⊗ S`, the
passages `R'_T` over `𝒩'` are the `R_T` beside the identity of `ℛ`, and realisable maps read through `Γ` are
realisable, then the passages `R'_T` read through `ρ' = Γ_S^* (ρ ⊗ 1)` are realisable, with the same `ν`. -/
theorem passagesRealised_beside {L : Type} [Fintype L] [DecidableEq L] (S : List Bool)
    (ρ : Matrix (F.Tup s × strType q S) L ℂ) (ν : ℝ) (τ : Matrix (L × F.Tup t) (F.Tup t × L) ℂ)
    (hint : (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * τ =
      longPhi F s t (K.strCarrier S) * ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ ρ))
    (R : ∀ T : List Bool, Matrix ((F.Tup s × strType q T) × L) (L × (F.Tup s × strType q T)) ℂ)
    (R' : ∀ T : List Bool, Matrix ((F.Tup (CodeFamily.appendSort t s) × strType q T) × (L × F.Tup t))
      ((L × F.Tup t) × (F.Tup (CodeFamily.appendSort t s) × strType q T)) ℂ)
    (hpass : ∀ T : List Bool, longPassOut (longOut F s t (K.strCarrier T)) τ (F.frameMul t) * R' T =
      (R T ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) *
        longPassIn (longOut F s t (K.strCarrier T)) (longPhi F s t (K.strCarrier T)) (F.frameMul t))
    (hR1 : ∀ (T T' : List Bool) (A : Matrix (F.Tup s × strType q T') (F.Tup s × strType q T) ℂ),
      K.Realisable s T T' A →
      K.Realisable (CodeFamily.appendSort t s) T T'
        ((longOut F s t (K.strCarrier T'))ᴴ * (A ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) *
          longOut F s t (K.strCarrier T)))
    (hY : ∀ T : List Bool, K.Realisable s (S ++ T) (T ++ S)
      (((ν : ℂ)⁻¹) • (strConcat K s T S *
        (((1 : Matrix (F.Tup s × strType q T) (F.Tup s × strType q T) ℂ) ⊗ₖ ρ) * R T *
          (ρᴴ ⊗ₖ (1 : Matrix (F.Tup s × strType q T) (F.Tup s × strType q T) ℂ))) *
        (strConcat K s S T)ᴴ)))
    (T : List Bool) :
    K.Realisable (CodeFamily.appendSort t s) (S ++ T) (T ++ S)
      (((ν : ℂ)⁻¹) • (strConcat K (CodeFamily.appendSort t s) T S *
        (((1 : Matrix (F.Tup (CodeFamily.appendSort t s) × strType q T)
            (F.Tup (CodeFamily.appendSort t s) × strType q T) ℂ) ⊗ₖ
            ((longOut F s t (K.strCarrier S))ᴴ * (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)))) * R' T *
          (((longOut F s t (K.strCarrier S))ᴴ * (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)))ᴴ ⊗ₖ
            (1 : Matrix (F.Tup (CodeFamily.appendSort t s) × strType q T)
              (F.Tup (CodeFamily.appendSort t s) × strType q T) ℂ))) *
        (strConcat K (CodeFamily.appendSort t s) S T)ᴴ)) := by
  rw [realisedPass_beside K s t S T ρ τ hint (R T) (R' T) (hpass T), ← Matrix.smul_mul, ← Matrix.mul_smul,
    ← smul_kronecker]
  exact hR1 _ _ _ (hY T)

end Strings

end SymPlGH.Paper.Section15Steps
