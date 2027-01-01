module

public import SymPlGH.Evaluation.Odd.Fine.ChainSlotExchange
public import SymPlGH.Evaluation.Odd.Fine.ChainInduce

/-!
# The slot twists of the realized maps Lemma 13.27, Lemma 15.17

Lemma 13.27, Lemma 15.17 (the transported `X^c` over the extended reference), Lemma 15.17 (the slot
arrows act on the maps by conjugation with `α_g`).

For unitary automorphisms `A`, `A'` of two special dagger Frobenius products and a column map `K` with `A' K = K A`,
induction along `K` commutes with the conjugations: `ind (A f Aᴴ) = A' (ind f) A'ᴴ` (`indMat_kronConj`). Both sides
commute with the left multiplications (`leftLin_kronConj`) and agree on the range of `K ⊗ 1`, which determines a
left-linear map (`eq_zero_of_leftLin_wire`).

At the old reference the conjugate of a map of the openings by a slot action `α_g` is again a map of the openings:
`α_g` is an automorphism moving through the compressed passages (`kronConj_comm_openedRight`, `slotTwistBim`). For a
slot permutation `g'` of the extended frame acting on the old slots as `g`, `α'_g' K = K α_g`
(`slotAct_chainMat`), so the realization of the slot twist by `g` is the slot twist by `g'` of the realization
(`realizeMat_slotTwistBim`), the twist keeps the naturality for the passages of the new codes
(`newNatural_slotTwistBim`), and the slot permutations moving only new slots fix every realized map
(`realizeMat_newSlots`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

section KronOne

variable {α β γ W : Type} [Fintype β] [Fintype W] [DecidableEq W]

/-- The adjoint of `B ⊗ₖ 1` is `Bᴴ ⊗ₖ 1`. -/
theorem kronOne_adj (B : Matrix α β ℂ) : (B ⊗ₖ (1 : Matrix W W ℂ))ᴴ = Bᴴ ⊗ₖ (1 : Matrix W W ℂ) := by
  rw [conjTranspose_kronecker, conjTranspose_one]

/-- `(B ⊗ₖ 1) * (B' ⊗ₖ 1) = (B * B') ⊗ₖ 1`. -/
theorem kronOne_mul_kronOne (B : Matrix α β ℂ) (B' : Matrix β γ ℂ) :
    (B ⊗ₖ (1 : Matrix W W ℂ)) * (B' ⊗ₖ (1 : Matrix W W ℂ)) = (B * B') ⊗ₖ (1 : Matrix W W ℂ) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

end KronOne

section Conj

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {A : Matrix X X ℂ}
  (hA : Aᴴ * A = 1) (hA' : A * Aᴴ = 1) (hAm : A * m = m * (A ⊗ₖ A))
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

include hA hA' hAm in
/-- `Aᴴ L_a = L_(Aᴴ a) Aᴴ` for a unitary automorphism `A`. -/
theorem adj_mul_leftAction (a : Matrix X Unit ℂ) :
    Aᴴ * frobeniusLeftAction m a = frobeniusLeftAction m (Aᴴ * a) * Aᴴ := by
  have h := leftAction_conj (α := Aᴴ) (by rw [conjTranspose_conjTranspose]; exact hA) (adj_mul_of_mul hA hA' hAm) a
  rw [conjTranspose_conjTranspose] at h
  rw [← h, Matrix.mul_assoc (Aᴴ * frobeniusLeftAction m a) A Aᴴ, hA', Matrix.mul_one]

include hA hA' hAm in
/-- `A L_(Aᴴ a) = L_a A` for a unitary automorphism `A`. -/
theorem mul_leftAction_adj (a : Matrix X Unit ℂ) :
    A * frobeniusLeftAction m (Aᴴ * a) = frobeniusLeftAction m a * A := by
  have h := leftAction_conj hA' hAm (Aᴴ * a)
  rw [← Matrix.mul_assoc A Aᴴ a, hA', Matrix.one_mul] at h
  rw [← h, Matrix.mul_assoc (A * frobeniusLeftAction m (Aᴴ * a)) Aᴴ A, hA, Matrix.mul_one]

include hA hA' hAm in
/-- **The conjugate of a left-linear map by a unitary automorphism is left-linear.** -/
theorem leftLin_kronConj {f : Matrix (X × Z) (X × Y) ℂ} (hf : LeftLin m f) : LeftLin m (kronConj A f) := by
  intro a
  unfold kronConj
  rw [kronOne_adj]
  calc (A ⊗ₖ (1 : Matrix Z Z ℂ)) * f * (Aᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (frobeniusLeftAction m a ⊗ₖ (1 : Matrix Y Y ℂ))
      = (A ⊗ₖ (1 : Matrix Z Z ℂ)) * (f * (frobeniusLeftAction m (Aᴴ * a) ⊗ₖ (1 : Matrix Y Y ℂ))) *
          (Aᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [Matrix.mul_assoc _ (Aᴴ ⊗ₖ (1 : Matrix Y Y ℂ)), kronOne_mul_kronOne, adj_mul_leftAction hA hA' hAm, ← kronOne_mul_kronOne]
        simp only [Matrix.mul_assoc]
    _ = (A ⊗ₖ (1 : Matrix Z Z ℂ)) * ((frobeniusLeftAction m (Aᴴ * a) ⊗ₖ (1 : Matrix Z Z ℂ)) * f) *
          (Aᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by rw [hf]
    _ = (frobeniusLeftAction m a ⊗ₖ (1 : Matrix Z Z ℂ)) * ((A ⊗ₖ (1 : Matrix Z Z ℂ)) * f *
          (Aᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [← Matrix.mul_assoc (A ⊗ₖ (1 : Matrix Z Z ℂ)), kronOne_mul_kronOne, mul_leftAction_adj hA hA' hAm, ← kronOne_mul_kronOne]
        simp only [Matrix.mul_assoc]

variable {η : Matrix X Unit ℂ} (hunit : A * η = η) {cP : Matrix (Y × X) (X × Y) ℂ} {cQ : Matrix (Z × X) (X × Z) ℂ}
  (hcP : cP * (A ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ A) * cP)
  (hcQ : cQ * (A ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ A) * cQ)

include hA hA' hAm hunit hcP hcQ in
/-- **The conjugate of a map commuting with a right action through passages the automorphism moves through
commutes with the right action**: if `f ρ_P(Aᴴ T A) = ρ_Q(Aᴴ T A) f` then `(A f Aᴴ) ρ_P(T) = ρ_Q(T) (A f Aᴴ)`. -/
theorem kronConj_comm_openedRight {f : Matrix (X × Z) (X × Y) ℂ} {T : Matrix X X ℂ}
    (hf : f * openedRight m η cP (Aᴴ * T * A) = openedRight m η cQ (Aᴴ * T * A) * f) :
    kronConj A f * openedRight m η cP T = openedRight m η cQ T * kronConj A f := by
  have uP : (A ⊗ₖ (1 : Matrix Y Y ℂ)) * (A ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ = 1 := kron_mul_adj hA'
  have uQ : (A ⊗ₖ (1 : Matrix Z Z ℂ)) * (A ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ = 1 := kron_mul_adj hA'
  have rP := openedRight_conj hA hA' hAm hunit hcP T
  have rQ := openedRight_conj hA hA' hAm hunit hcQ T
  unfold kronConj
  calc (A ⊗ₖ (1 : Matrix Z Z ℂ)) * f * (A ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * openedRight m η cP T
      = (A ⊗ₖ (1 : Matrix Z Z ℂ)) * f * ((A ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * openedRight m η cP T *
          (A ⊗ₖ (1 : Matrix Y Y ℂ))) * (A ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
        simp only [Matrix.mul_assoc]; rw [uP, Matrix.mul_one]
    _ = (A ⊗ₖ (1 : Matrix Z Z ℂ)) * (f * openedRight m η cP (Aᴴ * T * A)) * (A ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
        rw [rP]; simp only [Matrix.mul_assoc]
    _ = (A ⊗ₖ (1 : Matrix Z Z ℂ)) * (openedRight m η cQ (Aᴴ * T * A) * f) * (A ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
        rw [hf]
    _ = ((A ⊗ₖ (1 : Matrix Z Z ℂ)) * ((A ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ * openedRight m η cQ T *
          (A ⊗ₖ (1 : Matrix Z Z ℂ)))) * f * (A ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
        rw [rQ]; simp only [Matrix.mul_assoc]
    _ = openedRight m η cQ T * ((A ⊗ₖ (1 : Matrix Z Z ℂ)) * f * (A ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) := by
        simp only [← Matrix.mul_assoc]; rw [uQ, Matrix.one_mul]

end Conj

section Induce

variable {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ} {m' : Matrix X' (X' × X') ℂ} {η' : Matrix X' Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1) (laws' : SpecialDaggerFrobeniusMatrix m' η' 1)
  (K : Matrix X' X ℂ)
  (hmul : ∀ a b : Matrix X Unit ℂ, K * (frobeniusLeftAction m a * b) = frobeniusLeftAction m' (K * a) * (K * b))
  (hunit : K * η = η')
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

include laws laws' hmul hunit in
/-- **Induction commutes with automorphisms intertwined by the column map**: for unitary automorphisms `A`, `A'`
of the products with `A' K = K A`, `ind (A f Aᴴ) = A' (ind f) A'ᴴ`. -/
theorem indMat_kronConj {A : Matrix X X ℂ} {A' : Matrix X' X' ℂ} (hA : Aᴴ * A = 1) (hA' : A * Aᴴ = 1)
    (hAm : A * m = m * (A ⊗ₖ A)) (hB : A'ᴴ * A' = 1) (hB' : A' * A'ᴴ = 1) (hBm : A' * m' = m' * (A' ⊗ₖ A'))
    (hK : A' * K = K * A) {f : Matrix (X × Z) (X × Y) ℂ} (hf : LeftLin m f) :
    indMat m' η K (kronConj A f) = kronConj A' (indMat m' η K f) := by
  have hKadj : A'ᴴ * K = K * Aᴴ := by
    calc A'ᴴ * K = A'ᴴ * K * (A * Aᴴ) := by rw [hA', Matrix.mul_one]
      _ = A'ᴴ * (A' * K) * Aᴴ := by rw [hK]; simp only [Matrix.mul_assoc]
      _ = K * Aᴴ := by rw [← Matrix.mul_assoc, hB, Matrix.one_mul]
  have hfA := leftLin_kronConj hA hA' hAm hf
  have hG : LeftLin m' (indMat m' η K (kronConj A f) - kronConj A' (indMat m' η K f)) :=
    leftLin_sub (leftLin_indMat laws' K _) (leftLin_kronConj hB hB' hBm (leftLin_indMat laws' K f))
  have h0 : (indMat m' η K (kronConj A f) - kronConj A' (indMat m' η K f)) * (K ⊗ₖ (1 : Matrix Y Y ℂ)) = 0 := by
    rw [Matrix.sub_mul, indMat_wire laws K hmul hfA, sub_eq_zero]
    unfold kronConj
    rw [kronOne_adj, kronOne_adj]
    calc (K ⊗ₖ (1 : Matrix Z Z ℂ)) * ((A ⊗ₖ (1 : Matrix Z Z ℂ)) * f * (Aᴴ ⊗ₖ (1 : Matrix Y Y ℂ)))
        = ((K * A) ⊗ₖ (1 : Matrix Z Z ℂ)) * f * (Aᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
          rw [← kronOne_mul_kronOne]; simp only [Matrix.mul_assoc]
      _ = (A' ⊗ₖ (1 : Matrix Z Z ℂ)) * ((K ⊗ₖ (1 : Matrix Z Z ℂ)) * f) * (Aᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
          rw [← hK, ← kronOne_mul_kronOne]; simp only [Matrix.mul_assoc]
      _ = (A' ⊗ₖ (1 : Matrix Z Z ℂ)) * (indMat m' η K f * (K ⊗ₖ (1 : Matrix Y Y ℂ))) *
            (Aᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by rw [indMat_wire laws K hmul hf]
      _ = (A' ⊗ₖ (1 : Matrix Z Z ℂ)) * indMat m' η K f * ((K * Aᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
          rw [← kronOne_mul_kronOne]; simp only [Matrix.mul_assoc]
      _ = (A' ⊗ₖ (1 : Matrix Z Z ℂ)) * indMat m' η K f * (A'ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
            (K ⊗ₖ (1 : Matrix Y Y ℂ)) := by
          rw [← hKadj, ← kronOne_mul_kronOne]; simp only [Matrix.mul_assoc]
  exact sub_eq_zero.mp (eq_zero_of_leftLin_wire laws' K hunit hG h0)

end Induce

section Twist

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'}
  {e : σ → σ'} {n : ℕ} {old : Fin (n + 2) → σ} {M : ℕ} {new : Fin M → σ'} {k k' : ℕ}
  (R' : F.SlotResolution (extSort (e ∘ old) M new) k') (R : (F.restrictSorts e).SlotResolution old k)
  (he : Function.Injective e)
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] {P : F.Carrier Y} {Q : F.Carrier Z}

/-- The conjugate `αᴴ T α` of an element of the reference by a slot action, as an element of the reference. -/
def slotConjRef {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀] {F₀ : CodeFamily σ₀} {n₀ : ℕ} {sort₀ : Fin (n₀ + 2) → σ₀}
    {k₀ : ℕ} (S : F₀.SlotResolution sort₀ k₀) (g : SlotPerm (F₀.slotCount sort₀)) (T : S.refAlg) : S.refAlg :=
  ⟨(S.α g)ᴴ * (T : Matrix (Fin k₀) (Fin k₀) ℂ) * S.α g,
    conj_intertwines (slotAct_adj_mul S g) (S.α_unitary g) (slotAct_mul_hom S g) T.2⟩

/-- **The slot twist of a map of the openings over the old reference**: `(α_g ⊗ 1) f (α_g ⊗ 1)ᴴ`. -/
def slotTwistBim (g : SlotPerm ((F.restrictSorts e).slotCount old))
    (f : Chains.BimHom (oldOpening R P) (oldOpening R Q)) : Chains.BimHom (oldOpening R P) (oldOpening R Q) where
  mat := kronConj (R.α g) (fmat R f)
  left_comm t := by
    rw [oldOpening_left, oldOpening_left]
    have ht := IntertwinesRightProduct.eq_leftAction R.specialDaggerFrobenius.leftUnit (Matrix.mul_one _) t.2
    rw [ht]
    exact leftLin_kronConj (slotAct_adj_mul R g) (R.α_unitary g) (slotAct_mul_hom R g) (leftLin_of_bimHom R f) _
  right_comm b := by
    rw [oldOpening_right, oldOpening_right]
    exact kronConj_comm_openedRight (slotAct_adj_mul R g) (R.α_unitary g) (slotAct_mul_hom R g) (slotAct_unit R g)
      (slotAct_pass R (Carrier.restrictSorts F e P) g) (slotAct_pass R (Carrier.restrictSorts F e Q) g)
      (fmat_right R f (slotConjRef R g (unop b)))

/-- The matrix of the slot twist of a map of old openings is its conjugate by the slot action. -/
theorem slotTwistBim_mat (g : SlotPerm ((F.restrictSorts e).slotCount old))
    (f : Chains.BimHom (oldOpening R P) (oldOpening R Q)) :
    (slotTwistBim R g f).mat = kronConj (R.α g) (fmat R f) := rfl

end Twist

end SymPlGH.Evaluation.Odd.Fine
