module

public import SymPlGH.Paper.Section15CentreInPairsPrimeCopy

@[expose] public section

/-!
# Lemma 15.66: the labels of a COPY reading over a family of orthogonal idempotents

For an object `J` of states `s = s J` with a product `m` that keeps `J` and a unit `u` in `J`, and a family of
states `p i j` of `J` that are orthogonal idempotents of `m` summing to `u`, with `read(p_ij p_ij^*) = N a` for every
`a`, every COPY reading of `J` has labels over the family, `N a` of them over each `p i j`
(`copyLabels_of_pairIdempotents`): in the reading the idempotents are indicators of a partition of the labels, and
the number of the labels under one of them is its squared norm.

Paper: Lemma 15.66.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} (R : PositiveRead D)
  {H : C}

/-- **The labels of a COPY reading over a family of orthogonal idempotents**: if `m` keeps `J`, `u` and the `p i j`
lie in `J`, the `p i j` are orthogonal idempotents of `m` summing to `u`, and `read(p_ij p_ij^*) = N a` for every
`a`, then every COPY reading of `J` has labels over the `p i j`, `N a` of them over each. -/
theorem copyLabels_of_pairIdempotents {J : H ⟶ H} {m : H ⊗ H ⟶ H} {u : 𝟙_ C ⟶ H} {I : Type} [Fintype I]
    [DecidableEq I] {p : I → I → (𝟙_ C ⟶ H)} {A : Type} {N : A → ℂ}
    (hmJ : ∀ s t, s ≫ J = s → t ≫ J = t → (ptensor s t ≫ m) ≫ J = ptensor s t ≫ m)
    (hu : u ≫ J = u) (hp : ∀ i j, p i j ≫ J = p i j)
    (hidem : ∀ i j k l, ptensor (p i j) (p k l) ≫ m = if (i, j) = (k, l) then p i j else 0)
    (hsum : ∑ i, ∑ j, p i j = u)
    (hnorm : ∀ i j a, R.read (p i j ≫ D.adjoint (p i j)) = N a)
    (X : Type) [Fintype X] [DecidableEq X] (Φ : (𝟙_ C ⟶ H) →ₗ[ℂ] (X → ℂ))
    (h : IsCopyReading R J m u X Φ) :
    CopyLabels J m u p N X Φ := by
  obtain ⟨hmul, hunit, hread, hbij⟩ := h
  -- injectivity of the reading on the states of `J`
  have inj : ∀ s t : 𝟙_ C ⟶ H, s ≫ J = s → t ≫ J = t → Φ s = Φ t → s = t := by
    intro s t hs ht hst
    obtain ⟨s₀, _, hu₀⟩ := hbij (Φ s)
    exact (hu₀ s ⟨hs, rfl⟩).trans (hu₀ t ⟨ht, hst.symm⟩).symm
  have hzero : (0 : 𝟙_ C ⟶ H) ≫ J = 0 := Limits.zero_comp
  have hsumJ : ∀ (S : Finset X) (f : X → (𝟙_ C ⟶ H)), (∀ x, f x ≫ J = f x) → (∑ x ∈ S, f x) ≫ J = ∑ x ∈ S, f x :=
    fun S f hf => by rw [Preadditive.sum_comp]; exact Finset.sum_congr rfl fun x _ => hf x
  -- the idempotents in the reading
  set f : I × I → X → ℂ := fun a => Φ (p a.1 a.2) with hf
  have fidem : ∀ a b x, f a x * f b x = if a = b then f a x else 0 := by
    intro a b x
    have e := congrFun (hmul (p a.1 a.2) (p b.1 b.2) (hp _ _) (hp _ _)) x
    rw [hidem] at e
    simp only [Pi.mul_apply] at e
    rw [← e]
    by_cases hab : a = b
    · subst hab; simp [hf]
    · have hab' : ¬ (a.1, a.2) = (b.1, b.2) := fun h' => hab (Prod.ext (congrArg Prod.fst h') (congrArg Prod.snd h'))
      simp only [hab', ite_false, map_zero]; rfl
  have fsum : ∀ x, ∑ a, f a x = 1 := by
    intro x
    have e := congrFun hunit x
    rw [← hsum, map_sum] at e
    simp only [map_sum, Finset.sum_apply] at e
    rw [Fintype.sum_prod_type]
    simpa [hf] using e
  obtain ⟨F, hFind, hFcard⟩ := copy_reading_fibres f fidem fsum
  -- the labels
  choose e he using fun x : X => (hbij (Pi.single x 1)).exists
  have heJ : ∀ x, e x ≫ J = e x := fun x => (he x).1
  have hΦe : ∀ x, Φ (e x) = Pi.single x 1 := fun x => (he x).2
  have hΦsum : ∀ (S : Finset X), Φ (∑ x ∈ S, e x) = ∑ x ∈ S, Pi.single x 1 := fun S => by
    rw [map_sum]; exact Finset.sum_congr rfl fun x _ => hΦe x
  refine ⟨e, F, fun x => ⟨heJ x, fun h0 => ?_, hΦe x⟩, fun x y => ?_, ?_, fun x i j => ?_, fun i j => ?_,
    fun i j a => ?_⟩
  · have := hΦe x
    rw [h0, map_zero] at this
    have h1 := congrFun this x
    simp at h1
  · refine inj _ _ (hmJ _ _ (heJ x) (heJ y)) (by split_ifs; exacts [heJ x, hzero]) ?_
    rw [hmul _ _ (heJ x) (heJ y), hΦe, hΦe]
    split_ifs with hxy
    · subst hxy; rw [hΦe]; funext w; simp only [Pi.mul_apply, Pi.single_apply]; split_ifs <;> simp
    · rw [map_zero]; funext w; simp only [Pi.mul_apply, Pi.zero_apply]
      by_cases hw : w = x
      · subst hw; rw [Pi.single_eq_of_ne hxy, mul_zero]
      · rw [Pi.single_eq_of_ne hw, zero_mul]
  · refine inj _ _ (hsumJ _ _ heJ) hu ?_
    rw [hΦsum, hunit]
    funext w
    simp [Finset.sum_apply, Pi.single_apply]
  · refine inj _ _ (hmJ _ _ (heJ x) (hp i j)) (by split_ifs; exacts [heJ x, hzero]) ?_
    rw [hmul _ _ (heJ x) (hp i j), hΦe]
    have hfij : Φ (p i j) = f (i, j) := rfl
    rw [hfij]
    split_ifs with hx
    · rw [hΦe]; funext w; simp only [Pi.mul_apply, Pi.single_apply]
      split_ifs with hw
      · subst hw; rw [hFind, if_pos hx]; ring
      · simp
    · rw [map_zero]; funext w; simp only [Pi.mul_apply, Pi.single_apply, Pi.zero_apply]
      split_ifs with hw
      · subst hw; rw [hFind, if_neg hx]; ring
      · simp
  · refine inj _ _ (hp i j) (hsumJ _ _ heJ) ?_
    rw [hΦsum]
    funext w
    have hfij : Φ (p i j) w = f (i, j) w := rfl
    rw [hfij, hFind, Finset.sum_apply]
    simp only [Pi.single_apply, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  · rw [hFcard (i, j), ← hnorm i j a, hread _ _ (hp i j) (hp i j)]

end SymPlGH.Paper.Section15
