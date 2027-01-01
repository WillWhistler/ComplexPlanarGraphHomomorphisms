module

public import SymPlGH.Paper.Section15StepsBundlesLiftRight
public import SymPlGH.Paper.Section15StepsLiftsPassing
public import SymPlGH.Paper.Section15StepsBundlesLongCore
public import SymPlGH.Paper.Section15StepsBundlesLiftPassageForms

/-!
# Section 15.11, Lemma 15.56 (vi): the realisations over the longer lists

The list algebra `𝒩' = 𝒩 ⊗ ℛ` is spanned by the products `(η ⊗ 1)(1 ⊗ ρ)`: the basis vector at `(z, zt)` is the
product of `δ_z ⊗ 1` and `1 ⊗ δ_zt` (`frameProd_appendedConst_tailVec`). Hence a map intertwines two left (right)
actions of `𝒩'` as soon as it intertwines the actions of `𝒩 ⊗ 1` and of `1 ⊗ ℛ` (`intertwine_left_of_gen`,
`intertwine_right_of_gen`).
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

section Span

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)

/-- **The basis vectors of `𝒩'` are the products `(δ_z ⊗ 1)(1 ⊗ δ_zt)`.** -/
theorem frameProd_appendedConst_tailVec (z : F.Tup s) (zt : F.Tup t) :
    F.frameProd (CodeFamily.appendSort t s) (F.appendedConst t s (Pi.single z 1)) (tailVec F s t (Pi.single zt 1)) =
      Pi.single (F.tupJoin t s z zt) 1 := by
  funext w'
  rw [← F.tupJoin_tupSplit t s w']
  generalize (F.tupSplit t s w').1 = a
  generalize (F.tupSplit t s w').2 = at₀
  simp only [CodeFamily.frameProd, CodeFamily.appendedConst, tailVec]
  rw [F.sum_tupJoin t s]
  simp only [F.sum_tupJoin t s, F.tupSplit_tupJoin, F.frameMul_appendSort t s]
  have hs : ∀ (x : F.Tup s) (xt : F.Tup t) (y : F.Tup s) (yt : F.Tup t),
      (∑ w, ∑ A, F.frameMul s a (x, w) * F.tailCross t s w y A xt * F.frameMul t at₀ (A, yt)) *
        (Pi.single z (1 : ℂ) : F.Tup s → ℂ) x * (Pi.single zt (1 : ℂ) : F.Tup t → ℂ) yt =
      if x = z ∧ yt = zt then ∑ w, ∑ A, F.frameMul s a (x, w) * F.tailCross t s w y A xt * F.frameMul t at₀ (A, yt)
        else 0 := by
    intro x xt y yt
    simp only [Pi.single_apply]
    split_ifs <;> simp_all
  simp only [hs, ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e1 : ∀ w A, ∑ xt, ∑ y, F.frameMul s a (z, w) * F.tailCross t s w y A xt * F.frameMul t at₀ (A, zt) =
      F.frameMul s a (z, w) * F.frameMul t at₀ (A, zt) := by
    intro w A
    rw [Finset.sum_comm]
    have : ∀ y, ∑ xt, F.frameMul s a (z, w) * F.tailCross t s w y A xt * F.frameMul t at₀ (A, zt) =
        F.frameMul s a (z, w) * (if w = y then 1 else 0) * F.frameMul t at₀ (A, zt) := by
      intro y
      rw [← sum_tailCross_in F t s w y A, Finset.mul_sum, Finset.sum_mul]
    simp only [this, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc ∑ xt, ∑ y, ∑ w, ∑ A, F.frameMul s a (z, w) * F.tailCross t s w y A xt * F.frameMul t at₀ (A, zt)
      = ∑ w, ∑ A, ∑ xt, ∑ y, F.frameMul s a (z, w) * F.tailCross t s w y A xt * F.frameMul t at₀ (A, zt) := by
        rw [tauSum4a]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = (∑ w, F.frameMul s a (z, w)) * ∑ A, F.frameMul t at₀ (A, zt) := by
        simp only [e1, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
    _ = _ := by
        rw [F.frame_mul_unit s a z, F.frame_unit_mul t at₀ zt]
        by_cases h1 : a = z <;> by_cases h2 : at₀ = zt <;> simp [Pi.single_apply, F.tupJoin_eq_iff t s, h1, h2]

/-- **A map intertwines two left actions of `𝒩'`** if it intertwines those of `𝒩 ⊗ 1` and of `1 ⊗ ℛ`. -/
theorem intertwine_left_of_gen {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (lW : (F.Tup (CodeFamily.appendSort t s) → ℂ) → Matrix W W ℂ)
    (lV : (F.Tup (CodeFamily.appendSort t s) → ℂ) → Matrix V V ℂ)
    (hW : IsLeftActionOf (F := F) (CodeFamily.appendSort t s) lW)
    (hV : IsLeftActionOf (F := F) (CodeFamily.appendSort t s) lV) (A : Matrix V W ℂ)
    (h₁ : ∀ e : F.Tup s → ℂ, A * lW (F.appendedConst t s e) = lV (F.appendedConst t s e) * A)
    (h₂ : ∀ e : F.Tup t → ℂ, A * lW (tailVec F s t e) = lV (tailVec F s t e) * A)
    (η : F.Tup (CodeFamily.appendSort t s) → ℂ) : A * lW η = lV η * A := by
  rw [hW.expand η, hV.expand η, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [← F.tupJoin_tupSplit t s x, ← frameProd_appendedConst_tailVec, hW.mul, hV.mul, ← Matrix.mul_assoc, h₁,
    Matrix.mul_assoc, h₂, Matrix.mul_assoc]

/-- **A map intertwines two right actions of `𝒩'`** if it intertwines those of `𝒩 ⊗ 1` and of `1 ⊗ ℛ`. -/
theorem intertwine_right_of_gen {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (rW : (F.Tup (CodeFamily.appendSort t s) → ℂ) → Matrix W W ℂ)
    (rV : (F.Tup (CodeFamily.appendSort t s) → ℂ) → Matrix V V ℂ)
    (hW : IsRightActionOf (F := F) (CodeFamily.appendSort t s) rW)
    (hV : IsRightActionOf (F := F) (CodeFamily.appendSort t s) rV) (A : Matrix V W ℂ)
    (h₁ : ∀ e : F.Tup s → ℂ, A * rW (F.appendedConst t s e) = rV (F.appendedConst t s e) * A)
    (h₂ : ∀ e : F.Tup t → ℂ, A * rW (tailVec F s t e) = rV (tailVec F s t e) * A)
    (η : F.Tup (CodeFamily.appendSort t s) → ℂ) : A * rW η = rV η * A := by
  rw [hW.expand η, hV.expand η, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [← F.tupJoin_tupSplit t s x, ← frameProd_appendedConst_tailVec, hW.mul, hV.mul, ← Matrix.mul_assoc, h₂,
    Matrix.mul_assoc, h₁, Matrix.mul_assoc]

end Span

section KronApply

variable {V L R C : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

theorem kronOne_mul_apply_long (ρ : Matrix V L ℂ) (A : Matrix (L × R) C ℂ) (v : V) (r : R) (c : C) :
    ((ρ ⊗ₖ (1 : Matrix R R ℂ)) * A) (v, r) c = ∑ l, ρ v l * A (l, r) c := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

theorem mul_kronOne_apply_long (A : Matrix C (V × R) ℂ) (ρ : Matrix V L ℂ) (c : C) (l : L) (r : R) :
    (A * (ρ ⊗ₖ (1 : Matrix R R ℂ))) c (l, r) = ∑ v, A c (v, r) * ρ v l := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

end KronApply

section Natural

variable {V L R : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- A map that carries one passage to another carries the actions through them. -/
theorem passLeftAct_natural_map (m : Matrix R (R × R) ℂ) (ρ : Matrix V L ℂ) (τ : Matrix (L × R) (R × L) ℂ)
    (Φ : Matrix (V × R) (R × V) ℂ) (h : (ρ ⊗ₖ (1 : Matrix R R ℂ)) * τ = Φ * ((1 : Matrix R R ℂ) ⊗ₖ ρ)) (e : R → ℂ) :
    (ρ ⊗ₖ (1 : Matrix R R ℂ)) * passLeftAct m τ e = passLeftAct m Φ e * (ρ ⊗ₖ (1 : Matrix R R ℂ)) := by
  ext ⟨v, r⟩ ⟨l', r'⟩
  have he : ∀ (b a : R), ∑ l, ρ v l * τ (l, b) (a, l') = ∑ v', Φ (v, b) (a, v') * ρ v' l' := by
    intro b a
    have e2 := congrFun (congrFun h (v, b)) (a, l')
    rw [kronOne_mul_apply_long, Matrix.mul_apply, Fintype.sum_prod_type] at e2
    rw [e2, Fintype.sum_eq_single a]
    · refine Finset.sum_congr rfl fun v' _ => ?_
      simp only [kroneckerMap_apply, one_apply_eq, one_mul]
    · intro a' ha'
      refine Finset.sum_eq_zero fun v' _ => ?_
      simp only [kroneckerMap_apply, one_apply_ne ha', zero_mul, mul_zero]
  rw [kronOne_mul_apply_long, mul_kronOne_apply_long]
  simp only [passLeftAct, of_apply]
  calc ∑ l, ρ v l * ∑ a, ∑ b, m r (b, r') * τ (l, b) (a, l') * e a
      = ∑ a, ∑ b, m r (b, r') * (∑ l, ρ v l * τ (l, b) (a, l')) * e a := by
        simp only [Finset.mul_sum]
        rw [tauSum3a]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, ∑ b, m r (b, r') * (∑ v', Φ (v, b) (a, v') * ρ v' l') * e a := by simp only [he]
    _ = _ := by
        simp only [Finset.sum_mul]
        rw [tauSum3a]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring

end Natural

section NaturalRight

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)
  {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

/-- A map intertwining two right actions of `𝒩` intertwines the actions through the further lists. -/
theorem passRightAct_natural_map (rL : (F.Tup s → ℂ) → Matrix L L ℂ) (rV : (F.Tup s → ℂ) → Matrix V V ℂ)
    (ρ : Matrix V L ℂ) (h : ∀ e, ρ * rL e = rV e * ρ) (η : F.Tup s → ℂ) :
    (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * passRightAct F s t rL η =
      passRightAct F s t rV η * (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) := by
  ext ⟨v, r⟩ ⟨l', r'⟩
  have he : ∀ w, ∑ l, ρ v l * rL (Pi.single w 1) l l' = ∑ v', rV (Pi.single w 1) v v' * ρ v' l' := by
    intro w
    have e2 := congrFun (congrFun (h (Pi.single w 1)) v) l'
    simpa only [Matrix.mul_apply] using e2
  rw [kronOne_mul_apply_long, mul_kronOne_apply_long]
  simp only [passRightAct, of_apply]
  calc ∑ l, ρ v l * ∑ w, ∑ y, F.tailCross t s w y r r' * η y * rL (Pi.single w 1) l l'
      = ∑ w, ∑ y, F.tailCross t s w y r r' * η y * (∑ l, ρ v l * rL (Pi.single w 1) l l') := by
        simp only [Finset.mul_sum]
        rw [tauSum3a]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ w, ∑ y, F.tailCross t s w y r r' * η y * (∑ v', rV (Pi.single w 1) v v' * ρ v' l') := by simp only [he]
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_rhs => rw [tauSum3a]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        exact Finset.sum_congr rfl fun _ _ => by ring

end NaturalRight

section Unitary

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem mul_adj_of_unitary (Γ : Matrix A B ℂ) (X : Matrix B B ℂ) (Y : Matrix A A ℂ) (hu : Γ * Γᴴ = 1 ∧ Γᴴ * Γ = 1)
    (h : Γ * X = Y * Γ) : X * Γᴴ = Γᴴ * Y := by
  calc X * Γᴴ = Γᴴ * (Γ * X) * Γᴴ := by rw [← Matrix.mul_assoc, hu.2, Matrix.one_mul]
    _ = Γᴴ * Y := by rw [h, Matrix.mul_assoc, Matrix.mul_assoc, hu.1, Matrix.mul_one]

end Unitary

section RealGen

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)
  {Y L : Type} [Fintype Y] [DecidableEq Y] [Fintype L] [DecidableEq L]

/-- **The realisation beside `ℛ` intertwines the left actions** of `𝒩'`, from the actions of `𝒩 ⊗ 1` (as on the lift
over `𝒩`) and of `1 ⊗ ℛ` (through `τ`), when `ρ` carries `τ` to the passage `Φ_Y`. -/
theorem realBeside_left (Pc : F.Carrier Y) (ρ : Matrix (F.Tup s × Y) L ℂ)
    (τ : Matrix (L × F.Tup t) (F.Tup t × L) ℂ)
    (lW : (F.Tup (CodeFamily.appendSort t s) → ℂ) → Matrix (L × F.Tup t) (L × F.Tup t) ℂ)
    (hW : IsLeftActionOf (F := F) (CodeFamily.appendSort t s) lW) (lB : (F.Tup s → ℂ) → Matrix L L ℂ)
    (hApp : ∀ e, lW (F.appendedConst t s e) = lB e ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))
    (hTail : ∀ e, lW (tailVec F s t e) = passLeftAct (F.frameMul t) τ e)
    (hact : ∀ e, ρ * lB e = adjLeft (Y := Y) F s e * ρ)
    (hint : (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * τ =
      successiveCarrierPassage (listRhoPass F s (longTailCarrier F t)) (F.framePassage Pc t) *
        ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ ρ))
    (η : F.Tup (CodeFamily.appendSort t s) → ℂ) :
    (longOut F s t Pc)ᴴ * (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * lW η =
      adjLeft (Y := Y) F (CodeFamily.appendSort t s) η * ((longOut F s t Pc)ᴴ * (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))) := by
  have hu := longOut_unitary F s t Pc
  refine intertwine_left_of_gen F s t _ _ hW (isLeftActionOf_adjLeft (sort := CodeFamily.appendSort t s)) _
    (fun e => ?_) (fun e => ?_) η
  · rw [hApp e, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, hact e,
      show (adjLeft (Y := Y) F s e * ρ) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ) =
        (adjLeft (Y := Y) F s e ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) by
          rw [← mul_kronecker_mul, Matrix.mul_one],
      ← Matrix.mul_assoc, ← mul_adj_of_unitary _ _ _ hu (longOut_adjLeft F s t Pc e), Matrix.mul_assoc]
  · rw [hTail e, Matrix.mul_assoc, passLeftAct_natural_map _ ρ _ _ hint e, ← Matrix.mul_assoc,
      ← mul_adj_of_unitary _ _ _ hu (longOut_adjLeft_tailVec F s t Pc e), Matrix.mul_assoc]

/-- **The realisation beside `ℛ` intertwines the right actions** of `𝒩'`. -/
theorem realBeside_right (Pc : F.Carrier Y) (ρ : Matrix (F.Tup s × Y) L ℂ)
    (rW : (F.Tup (CodeFamily.appendSort t s) → ℂ) → Matrix (L × F.Tup t) (L × F.Tup t) ℂ)
    (hW : IsRightActionOf (F := F) (CodeFamily.appendSort t s) rW) (rB : (F.Tup s → ℂ) → Matrix L L ℂ)
    (hApp : ∀ e, rW (F.appendedConst t s e) = passRightAct F s t rB e)
    (hTail : ∀ e, rW (tailVec F s t e) = (1 : Matrix L L ℂ) ⊗ₖ listRight F t e)
    (hact : ∀ e, ρ * rB e = adjRight F s Pc e * ρ)
    (η : F.Tup (CodeFamily.appendSort t s) → ℂ) :
    (longOut F s t Pc)ᴴ * (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * rW η =
      adjRight F (CodeFamily.appendSort t s) Pc η * ((longOut F s t Pc)ᴴ * (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))) := by
  have hu := longOut_unitary F s t Pc
  refine intertwine_right_of_gen F s t _ _ hW (isRightActionOf_adjRight (sort := CodeFamily.appendSort t s) Pc) _
    (fun e => ?_) (fun e => ?_) η
  · rw [hApp e, Matrix.mul_assoc, passRightAct_natural_map F s t _ _ ρ hact e, ← Matrix.mul_assoc,
      ← mul_adj_of_unitary _ _ _ hu (longOut_adjRight_through F s t Pc e), Matrix.mul_assoc]
  · rw [hTail e, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      show ρ ⊗ₖ listRight F t e = ((1 : Matrix (F.Tup s × Y) (F.Tup s × Y) ℂ) ⊗ₖ listRight F t e) *
        (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) by rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
      ← Matrix.mul_assoc, ← mul_adj_of_unitary _ _ _ hu (longOut_adjRight_tail F s t Pc e), Matrix.mul_assoc]

end RealGen

section ConcatReal

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)
  {X Y L : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype L] [DecidableEq L]

/-- The entries of the concatenation over the longer lists through `Γ`, with the passage `Φ_Y`. -/
theorem longConcat_apply' (Pc : F.Carrier X) (Pd : F.Carrier Y) (z a b : F.Tup s) (x x₀ : X) (y y₀ : Y)
    (r ra rb : F.Tup t) :
    longConcat F s t Pc Pd ((z, (x, y)), r) (((a, x₀), ra), ((b, y₀), rb)) =
      ∑ b', ∑ r₁, concatGen s Pc (Y := Y) (z, (x, y)) ((a, x₀), (b', y)) * longPhi F s t Pd ((b', y), r₁) (ra, (b, y₀)) *
        F.frameMul t r (r₁, rb) := by
  simp only [longConcat, of_apply, longPhi_apply]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end ConcatReal

section Realisation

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

/-- **Lemma 15.56 (vi), the realisations**: a realisation `ρ` of the lift over `𝒩` (on the range of `i`) gives the
realisation `ρ' = Γ^* (ρ ⊗ 1)` of the lift over `𝒩' = 𝒩 ⊗ ℛ` (on the range of `i' = J (i ⊗ 1)`), with the same
`ν`: the realisation over `𝒩` beside the identity of `ℛ`, given that `ρ` carries the passage `τ` of `ℛ` through
the lift to its passage through `𝒩 ⊗ T_X` and that realisable maps read through `Γ` are realisable. -/
theorem longLift_isRealisation (H : HostHyps pc c sX)
    (H' : HostHyps (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX')
    (ΦN : Matrix ((Xo × ((shoreFamily M).Tup s × strType q [true])) × (shoreFamily M).Tup t)
      ((shoreFamily M).Tup t × (Xo × ((shoreFamily M).Tup s × strType q [true]))) ℂ)
    (hL : LeftProductLaw ΦN ((shoreFamily M).frameMul t)) (hN : ΦN * ΦNᴴ = 1 ∧ ΦNᴴ * ΦN = 1)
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
    (cX : ∀ T : List Bool, Matrix (((shoreFamily M).Tup s × strType q (padded T)) × Xo)
      (Xo × ((shoreFamily M).Tup s × strType q (padded T))) ℂ) (hcX : cX [] = sX)
    (R : ∀ T : List Bool, Matrix (((shoreFamily M).Tup s × strType q T) × L) (L × ((shoreFamily M).Tup s × strType q T)) ℂ)
    (hR : ∀ T, IsLiftPassage (liftAtOfIso H i hi hii cX hcX) T (R T))
    (cX' : ∀ T : List Bool, Matrix (((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded T)) × Xo)
      (Xo × ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded T))) ℂ) (hcX' : cX' [] = sX')
    (R' : ∀ T : List Bool, Matrix (((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T) ×
      (L × (shoreFamily M).Tup t)) ((L × (shoreFamily M).Tup t) × ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q T)) ℂ)
    (hR' : ∀ T, IsLiftPassage (longLift H' (besideEmbed_isometry ΦN hN.1) hi hii hcore cX' hcX') T (R' T))
    {m : ℕ} (ρ : Matrix ((shoreFamily M).Tup s × strType q (realPow m)) L ℂ) (ν : ℝ)
    (hρ : IsRealisation (⟨liftAtOfIso H i hi hii cX hcX, R, hR⟩ :
      PlaceLift (M := M) (sort := s) (pc := pc) Xo cX) m ρ ν)
    (hint : (ρ ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) * longTau M s t ΦN i =
      longPhi (shoreFamily M) s t ((shoreKindCharts M).strCarrier (realPow m)) *
        ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ ρ))
    (hR1 : ∀ A : Matrix ((shoreFamily M).Tup s × strType q (realPow m)) ((shoreFamily M).Tup s × strType q (realPow m)) ℂ,
      (shoreKindCharts M).Realisable s (realPow m) (realPow m) A →
      (shoreKindCharts M).Realisable (CodeFamily.appendSort t s) (realPow m) (realPow m)
        ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (realPow m)))ᴴ *
          (A ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
          longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (realPow m)))) :
    IsRealisation (⟨longLift H' (besideEmbed_isometry ΦN hN.1) hi hii hcore cX' hcX', R', hR'⟩ :
      PlaceLift (M := M) (sort := CodeFamily.appendSort t s) (pc := (shoreFamily M).appendedConst t s pc) Xo cX') m
      ((longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (realPow m)))ᴴ *
        (ρ ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ))) ν := by
  obtain ⟨hν, hρρ, hact, hreal⟩ := hρ
  set Γ := longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier (realPow m)) with hΓ
  set I1 := (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)
  have hu := longOut_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier (realPow m))
  have hq : (ΦNᴴ)ᴴ * ΦNᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hN.1
  have hρρ' : ρᴴ * ρ = (ν : ℂ) • (1 : Matrix L L ℂ) := hρρ
  have c2 : (Γᴴ * (ρ ⊗ₖ I1))ᴴ * (Γᴴ * (ρ ⊗ₖ I1)) = (ν : ℂ) • (1 : Matrix (L × (shoreFamily M).Tup t) _ ℂ) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Γ, hu.1,
      Matrix.one_mul, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hρρ', Matrix.mul_one,
      smul_kronecker, one_kronecker_one]
  have c4 : ((ν : ℂ)⁻¹) • (Γᴴ * (ρ ⊗ₖ I1) * (Γᴴ * (ρ ⊗ₖ I1))ᴴ) =
      Γᴴ * ((((ν : ℂ)⁻¹) • (ρ * ρᴴ)) ⊗ₖ I1) * Γ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ρ ⊗ₖ I1),
      ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc]
  have c5 : (shoreKindCharts M).Realisable (CodeFamily.appendSort t s) (realPow m) (realPow m)
      (((ν : ℂ)⁻¹) • (Γᴴ * (ρ ⊗ₖ I1) * (Γᴴ * (ρ ⊗ₖ I1))ᴴ)) := by
    rw [c4]; exact hR1 _ hreal
  refine ⟨hν, c2, fun η => ⟨?_, ?_⟩, c5⟩
  · exact realBeside_left (shoreFamily M) s t _ ρ (longTau M s t ΦN i) _ (BimoduleWire.isLeftActionOf _)
      (fun e => iᴴ * lactY (M := M) (sort := s) (Xo := Xo) e * i)
      (longLift_l_app H' ΦNᴴ hq hi hii hcore cX' hcX') (longLift_l_tail H' ΦN hL hN hi hii hcore cX' hcX')
      (fun e => (hact e).1) hint η
  · exact realBeside_right (shoreFamily M) s t _ ρ _ (BimoduleWire.isRightActionOf _)
      (fun e => iᴴ * ractY (M := M) (sort := s) (Xo := Xo) e * i)
      (longLift_r_app H' ΦN hN hNat hP1 hi hii hcore cX' hcX') (longLift_r_tail H' ΦNᴴ hq hi hii hcore cX' hcX')
      (fun e => (hact e).2) η

end Realisation

end SymPlGH.Paper.Section15Steps
