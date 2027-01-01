module

public import SymPlGH.Tensor.Symmetry.OrdinaryWords
public import SymPlGH.Tensor.Symmetry.Integrality

/-!
# Permutations of letters as generated matrices

Theorem 13.32 and Section 44, the size in a concrete realization: unbending to permutations on that
power. The `m`-fold power of the letter `D` (`powB m`, nested to the left) has the coordinates
`Fin m → Fin n` (`powIndex`). Every permutation `σ` of the `m` letters acts on them by
`f ↦ f ∘ σ⁻¹` (`powPerm`), and its permutation matrix is a generated matrix of the ordinary
matching diagrams (`powPerm_mem`): the set of such permutations is closed under products, contains
the extensions of smaller ones (a permutation tensored with the identity) and the top transposition
(the flip of the two top letters between associators), and these generate.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix Equiv

/-- The `m`-fold power of the letter `D`, nested to the left. -/
@[reducible] def powB : ℕ → Word Bool
  | 0 => .empty
  | m + 1 => .tensor (powB m) (.letter true)

/-- The `m`-fold power of the conjugate letter `D̄`, nested to the right. -/
@[reducible] def dualPowB : ℕ → Word Bool
  | 0 => .empty
  | m + 1 => .tensor (.letter false) (dualPowB m)

/-- The dual of the lifted power word is the lifted dual power word. -/
theorem dualW_liftW_powB : ∀ m : ℕ, dualW (liftW (powB m)) = liftW (dualPowB m)
  | 0 => rfl
  | m + 1 => by
    change Word.tensor (.letter ((), false)) (dualW (liftW (powB m))) = _
    rw [dualW_liftW_powB m]

/-- The power word of length `m` has length `m`. -/
theorem wlen_powB : ∀ m : ℕ, Decision.Spaces.Fibres.wlen (powB m) = m
  | 0 => rfl
  | m + 1 => by
    change Decision.Spaces.Fibres.wlen (powB m) + 1 = m + 1
    rw [wlen_powB m]

/-- The dual power word of length `m` has length `m`. -/
theorem wlen_dualPowB : ∀ m : ℕ, Decision.Spaces.Fibres.wlen (dualPowB m) = m
  | 0 => rfl
  | m + 1 => by
    change 1 + Decision.Spaces.Fibres.wlen (dualPowB m) = m + 1
    rw [wlen_dualPowB m]
    omega

variable (n : Unit → ℕ)

/-- The coordinates of the power of the letter. -/
def powIndex : (m : ℕ) → Word.Index (matchAlphabet n).dim (liftW (powB m)) ≃ (Fin m → Fin (n ()))
  | 0 => Equiv.ofUnique _ _
  | m + 1 => ((powIndex m).prodCongr (Equiv.refl _)).trans
      ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Fin (n ())))

/-- A permutation of the letters acting on the coordinates of the power. -/
def powPerm {m : ℕ} (σ : Perm (Fin m)) :
    Word.Index (matchAlphabet n).dim (liftW (powB m)) ≃ Word.Index (matchAlphabet n).dim (liftW (powB m)) :=
  (powIndex n m).trans ((σ.arrowCongr (Equiv.refl (Fin (n ())))).trans (powIndex n m).symm)

/-- Permuting a power index by `σ` composes its coordinates with `σ⁻¹`. -/
theorem powIndex_powPerm {m : ℕ} (σ : Perm (Fin m)) (a : Word.Index (matchAlphabet n).dim (liftW (powB m))) :
    powIndex n m (powPerm n σ a) = powIndex n m a ∘ σ.symm := by
  simp [powPerm]
  rfl

/-- Power permutations are anti-multiplicative. -/
theorem powPerm_mul {m : ℕ} (σ τ : Perm (Fin m)) :
    powPerm n (σ * τ) = (powPerm n τ).trans (powPerm n σ) := by
  ext a
  apply (powIndex n m).injective
  rw [Equiv.trans_apply, powIndex_powPerm, powIndex_powPerm, powIndex_powPerm]
  rfl

/-- The identity permutation gives the identity power permutation. -/
theorem powPerm_one (m : ℕ) : powPerm n (1 : Perm (Fin m)) = Equiv.refl _ := by
  ext a
  apply (powIndex n m).injective
  rw [powIndex_powPerm]
  rfl

/-- Extending a permutation extends its power permutation by the identity. -/
theorem powPerm_extPerm {m : ℕ} (ρ : Perm (Fin m)) :
    powPerm n (extPerm ρ) = (powPerm n ρ).prodCongr (Equiv.refl _) := by
  refine Equiv.ext fun p => (powIndex n (m + 1)).injective ?_
  obtain ⟨a, x⟩ := p
  rw [powIndex_powPerm]
  change Fin.snoc (powIndex n m a) x ∘ _ = Fin.snoc (powIndex n m (powPerm n ρ a)) x
  rw [powIndex_powPerm]
  funext i
  induction i using Fin.lastCases with
  | last =>
    have : (extPerm ρ).symm (Fin.last m) = Fin.last m := by
      rw [Equiv.symm_apply_eq, extPerm_last]
    simp only [Function.comp_apply, this]
    exact (Fin.snoc_last (α := fun _ => Fin (n ())) _ _).trans
      (Fin.snoc_last (α := fun _ => Fin (n ())) _ _).symm
  | cast j =>
    have : (extPerm ρ).symm (Fin.castSucc j) = Fin.castSucc (ρ.symm j) := by
      rw [Equiv.symm_apply_eq, extPerm_castSucc, Equiv.apply_symm_apply]
    simp only [Function.comp_apply, this]
    exact (Fin.snoc_castSucc (α := fun _ => Fin (n ())) _ _ _).trans
      (Fin.snoc_castSucc (α := fun _ => Fin (n ())) x (powIndex n m a ∘ ρ.symm) j).symm

/-- The top swap is an involution. -/
theorem topSwap_symm_eq {m : ℕ} : (topSwap : Perm (Fin (m + 2))).symm = topSwap := by
  exact Equiv.symm_swap _ _

/-- The power permutation of the top swap swaps the last two factors. -/
theorem powPerm_topSwap (m : ℕ) :
    powPerm n (topSwap : Perm (Fin (m + 2))) =
      ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))).trans
        (Equiv.prodAssoc (Word.Index (matchAlphabet n).dim (liftW (powB m)))
          (Fin (n ())) (Fin (n ()))).symm := by
  refine Equiv.ext fun p => (powIndex n (m + 2)).injective ?_
  obtain ⟨⟨a, x⟩, y⟩ := p
  rw [powIndex_powPerm, topSwap_symm_eq]
  change Fin.snoc (Fin.snoc (powIndex n m a) x) y ∘ _ = Fin.snoc (Fin.snoc (powIndex n m a) y) x
  funext i
  induction i using Fin.lastCases with
  | last =>
    simp only [Function.comp_apply, topSwap_last]
    exact ((Fin.snoc_castSucc (α := fun _ => Fin (n ())) _ _ _).trans
      (Fin.snoc_last (α := fun _ => Fin (n ())) _ _)).trans
      (Fin.snoc_last (α := fun _ => Fin (n ())) _ _).symm
  | cast i' =>
    induction i' using Fin.lastCases with
    | last =>
      simp only [Function.comp_apply, topSwap_castSucc_last]
      exact (Fin.snoc_last (α := fun _ => Fin (n ())) _ _).trans
        ((Fin.snoc_last (α := fun _ => Fin (n ())) _ _).symm.trans
        (Fin.snoc_castSucc (α := fun _ => Fin (n ())) _ _ _).symm)
    | cast j =>
      simp only [Function.comp_apply, topSwap_castSucc_castSucc]
      exact ((Fin.snoc_castSucc (α := fun _ => Fin (n ())) _ _ _).trans
        (Fin.snoc_castSucc (α := fun _ => Fin (n ())) _ _ _)).trans
        ((Fin.snoc_castSucc (α := fun _ => Fin (n ())) _ _ _).trans
        (Fin.snoc_castSucc (α := fun _ => Fin (n ())) _ _ _)).symm

/-- The identity power permutation matrix is generated. -/
theorem powPerm_one_mem (m : ℕ) : ofEquiv (powPerm n (1 : Perm (Fin m))) ∈
    (matchAlphabet n).homSpan (liftW (powB m)) (liftW (powB m)) := by
  rw [powPerm_one]
  exact (matchAlphabet n).ofEquiv_refl_mem _

/-- Generated power permutation matrices are closed under products. -/
theorem powPerm_mul_mem {m : ℕ} {σ τ : Perm (Fin m)}
    (hσ : ofEquiv (powPerm n σ) ∈ (matchAlphabet n).homSpan (liftW (powB m)) (liftW (powB m)))
    (hτ : ofEquiv (powPerm n τ) ∈ (matchAlphabet n).homSpan (liftW (powB m)) (liftW (powB m))) :
    ofEquiv (powPerm n (σ * τ)) ∈ (matchAlphabet n).homSpan (liftW (powB m)) (liftW (powB m)) := by
  rw [powPerm_mul]
  exact (matchAlphabet n).ofEquiv_mem_trans hτ hσ

/-- Extending a generated power permutation matrix keeps it generated. -/
theorem powPerm_ext_mem {m : ℕ} {ρ : Perm (Fin m)}
    (hρ : ofEquiv (powPerm n ρ) ∈ (matchAlphabet n).homSpan (liftW (powB m)) (liftW (powB m))) :
    ofEquiv (powPerm n (extPerm ρ)) ∈
      (matchAlphabet n).homSpan (liftW (powB (m + 1))) (liftW (powB (m + 1))) := by
  rw [powPerm_extPerm]
  exact (matchAlphabet n).ofEquiv_mem_prod hρ ((matchAlphabet n).ofEquiv_refl_mem _)

set_option maxHeartbeats 400000 in
/-- The top swap power permutation matrix is generated. -/
theorem powPerm_top_mem (m : ℕ) : ofEquiv (powPerm n (topSwap : Perm (Fin (m + 2)))) ∈
    (matchAlphabet n).homSpan (liftW (powB (m + 2))) (liftW (powB (m + 2))) := by
  rw [powPerm_topSwap]
  have ha := (matchAlphabet n).assoc_mem (liftW (powB m)) (.letter ((), true)) (.letter ((), true))
  exact (matchAlphabet n).ofEquiv_mem_trans ((matchAlphabet n).ofEquiv_mem_trans ha
    ((matchAlphabet n).ofEquiv_mem_prod ((matchAlphabet n).ofEquiv_refl_mem _)
      (match_flips n ((), true) ((), true)))) ((matchAlphabet n).ofEquiv_mem_symm ha)

/-- **Every permutation of the letters is a generated matrix.** -/
theorem powPerm_mem : ∀ (m : ℕ) (σ : Perm (Fin m)),
    ofEquiv (powPerm n σ) ∈ (matchAlphabet n).homSpan (liftW (powB m)) (liftW (powB m))
  | 0, σ => by
    rw [Subsingleton.elim σ 1]
    exact powPerm_one_mem n 0
  | m + 1, σ => by
    have ih := powPerm_mem m
    have hτlast : (Equiv.swap (σ (Fin.last m)) (Fin.last m) * σ) (Fin.last m) = Fin.last m := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    have hτ := powPerm_ext_mem n (ih (restPerm (Equiv.swap (σ (Fin.last m)) (Fin.last m) * σ)))
    rw [extPerm_restPerm_of _ hτlast] at hτ
    have hσ : σ = Equiv.swap (σ (Fin.last m)) (Fin.last m) *
        (Equiv.swap (σ (Fin.last m)) (Fin.last m) * σ) := by
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    rw [hσ]
    refine powPerm_mul_mem n ?_ hτ
    by_cases hkl : σ (Fin.last m) = Fin.last m
    · rw [hkl, Equiv.swap_self]
      exact powPerm_one_mem n _
    · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hkl
      cases m with
      | zero =>
        exact absurd (Fin.ext (by have := (σ (Fin.last 0)).isLt; simp at this ⊢)) hkl
      | succ m' =>
        rw [← hj, swap_last_eq]
        refine powPerm_mul_mem n (powPerm_mul_mem n (powPerm_ext_mem n (ih _)) (powPerm_top_mem n m')) ?_
        exact powPerm_ext_mem n (ih _)

end SymPlGH.Tensor.Symmetry
