module

public import SymPlGH.Paper.Section15PairsOfLoopsOverSummands

@[expose] public section

/-!
# Lemma 15.66: COPY readings carried along an isometry

An object `J` of states `s = s J` with a product `m` and a unit `u`, read through an isometry `σ`
(`σ σ^* = 1`) as the object `J′ = σ^* J σ` with the product `(σ^* ⊗ σ^*) m σ` and the unit `u σ`
(`conjRange`, `conjMul`), has the same COPY readings: a COPY reading `Φ′` of `J′` gives the COPY reading
`s ↦ Φ′(s σ)` of `J` (`IsCopyReading.of_conj`). The labels of a COPY reading of `J` (nonzero orthogonal idempotents
summing to the unit, each under exactly one of a family of states, with a count of those under each state) are
carried along `σ` to labels of the reading of `J′` (`CopyLabels.conj`), and so the labels of every COPY reading of
`J` give the labels of every COPY reading of `J′` (`copyLabels_of_conj`).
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
  {H H' : C}

/-- **A COPY reading** of an object of states `s = s J` with the product `m` and the unit `u`: a linear map `Φ` onto
the functions on a finite set `X`, bijective on the states of the object, that reads the product as the pointwise
product, the unit as the constant `1`, and the read of `s t^*` as the inner product of `ℂ^X`. -/
def IsCopyReading (J : H ⟶ H) (m : H ⊗ H ⟶ H) (u : 𝟙_ C ⟶ H) (X : Type) [Fintype X]
    (Φ : (𝟙_ C ⟶ H) →ₗ[ℂ] (X → ℂ)) : Prop :=
  (∀ s t, s ≫ J = s → t ≫ J = t → Φ (ptensor s t ≫ m) = Φ s * Φ t) ∧ Φ u = 1 ∧
    (∀ s t, s ≫ J = s → t ≫ J = t → R.read (s ≫ D.adjoint t) = ∑ x, Φ s x * star (Φ t x)) ∧
    (∀ f : X → ℂ, ∃! s, s ≫ J = s ∧ Φ s = f)

/-- **The labels of a COPY reading over a family of states `p i j`**, with the count `N a` over each of them: states
`e_x` of the object read as the labels `x`, nonzero orthogonal idempotents of `m` summing to `u`, each under exactly
one `p i j` (`m (e_x ⊗ p_ij) = e_x` or `0`), `p i j` the sum of those under it, and `N a` of them under each
`p i j`, for every `a`. -/
def CopyLabels (J : H ⟶ H) (m : H ⊗ H ⟶ H) (u : 𝟙_ C ⟶ H) {I : Type} [DecidableEq I] (p : I → I → (𝟙_ C ⟶ H)) {A : Type}
    (N : A → ℂ) (X : Type) [Fintype X] [DecidableEq X] (Φ : (𝟙_ C ⟶ H) →ₗ[ℂ] (X → ℂ)) : Prop :=
  ∃ (e : X → (𝟙_ C ⟶ H)) (F : X → I × I),
    (∀ x, e x ≫ J = e x ∧ e x ≠ 0 ∧ Φ (e x) = Pi.single x 1) ∧
    (∀ x y, ptensor (e x) (e y) ≫ m = if x = y then e x else 0) ∧
    (∑ x, e x = u) ∧
    (∀ x i j, ptensor (e x) (p i j) ≫ m = if F x = (i, j) then e x else 0) ∧
    (∀ i j, p i j = ∑ x ∈ Finset.univ.filter (fun x => F x = (i, j)), e x) ∧
    (∀ i j a, ((Finset.univ.filter fun x => F x = (i, j)).card : ℂ) = N a)

/-- The object `J′ = σ^* J σ`. -/
def conjRange (σ : H ⟶ H') (J : H ⟶ H) : H' ⟶ H' := D.adjoint σ ≫ J ≫ σ

/-- The product `(σ^* ⊗ σ^*) m σ` of `J′`. -/
def conjMul (σ : H ⟶ H') (m : H ⊗ H ⟶ H) : H' ⊗ H' ⟶ H' := (D.adjoint σ ⊗ₘ D.adjoint σ) ≫ m ≫ σ

variable {R}

section Conj

variable {σ : H ⟶ H'} (hσ : σ ≫ D.adjoint σ = 𝟙 H) {J : H ⟶ H} {m : H ⊗ H ⟶ H} {u : 𝟙_ C ⟶ H}

include hσ

theorem conj_fixed {s : 𝟙_ C ⟶ H} (hs : s ≫ J = s) : (s ≫ σ) ≫ conjRange (D := D) σ J = s ≫ σ := by
  rw [conjRange, Category.assoc, ← Category.assoc σ, hσ, Category.id_comp, ← Category.assoc, hs]

theorem conj_ptensor_mul (s t : 𝟙_ C ⟶ H) :
    ptensor (s ≫ σ) (t ≫ σ) ≫ conjMul (D := D) σ m = (ptensor s t ≫ m) ≫ σ := by
  rw [conjMul, ← ptensor_comp, Category.assoc, ← Category.assoc (σ ⊗ₘ σ), tensorHom_comp_tensorHom, hσ,
    tensorHom_id, id_whiskerRight, Category.id_comp, Category.assoc]

theorem conj_read (s t : 𝟙_ C ⟶ H) : (s ≫ σ) ≫ D.adjoint (t ≫ σ) = s ≫ D.adjoint t := by
  rw [D.adjoint_comp, Category.assoc, ← Category.assoc σ, hσ, Category.id_comp]

theorem comp_cancel (s : 𝟙_ C ⟶ H) : (s ≫ σ) ≫ D.adjoint σ = s := by
  rw [Category.assoc, hσ, Category.comp_id]

/-- **A COPY reading of `J′` is a COPY reading of `J`** through `s ↦ s σ`. -/
theorem IsCopyReading.of_conj {X : Type} [Fintype X] {Φ' : (𝟙_ C ⟶ H') →ₗ[ℂ] (X → ℂ)}
    (h : IsCopyReading R (conjRange (D := D) σ J) (conjMul (D := D) σ m) (u ≫ σ) X Φ') :
    IsCopyReading R J m u X (Φ'.comp (Linear.rightComp ℂ (𝟙_ C) σ)) := by
  obtain ⟨hmul, hunit, hread, hbij⟩ := h
  refine ⟨fun s t hs ht => ?_, hunit, fun s t hs ht => ?_, fun f => ?_⟩
  · simp only [LinearMap.comp_apply, Linear.rightComp_apply]
    rw [← conj_ptensor_mul hσ, hmul _ _ (conj_fixed hσ hs) (conj_fixed hσ ht)]
  · simp only [LinearMap.comp_apply, Linear.rightComp_apply]
    rw [← hread _ _ (conj_fixed hσ hs) (conj_fixed hσ ht), conj_read hσ]
  · obtain ⟨s', ⟨hs', hf⟩, huniq⟩ := hbij f
    have hfix : (s' ≫ D.adjoint σ) ≫ J = s' ≫ D.adjoint σ := by
      have e := congrArg (· ≫ D.adjoint σ) hs'
      simp only [conjRange, Category.assoc, hσ, Category.comp_id] at e
      rw [Category.assoc]; exact e
    have hback : (s' ≫ D.adjoint σ) ≫ σ = s' := by
      have e : s' ≫ conjRange (D := D) σ J = ((s' ≫ D.adjoint σ) ≫ J) ≫ σ := by
        simp only [conjRange, Category.assoc]
      rw [hfix] at e; rw [← e, hs']
    refine ⟨s' ≫ D.adjoint σ, ⟨hfix, ?_⟩, fun s₁ ⟨hs₁, hf₁⟩ => ?_⟩
    · simp only [LinearMap.comp_apply, Linear.rightComp_apply]; rw [hback, hf]
    · simp only [LinearMap.comp_apply, Linear.rightComp_apply] at hf₁
      have e := huniq (s₁ ≫ σ) ⟨conj_fixed hσ hs₁, hf₁⟩
      rw [← e, comp_cancel hσ]

/-- **The labels of a COPY reading of `J` are carried along `σ`** to labels of the reading of `J′`, over the family
`p i j σ`, with the same counts. -/
theorem CopyLabels.conj {I : Type} [DecidableEq I] {p : I → I → (𝟙_ C ⟶ H)} {A : Type} {N : A → ℂ} {X : Type} [Fintype X]
    [DecidableEq X] {Φ' : (𝟙_ C ⟶ H') →ₗ[ℂ] (X → ℂ)}
    (h : CopyLabels J m u p N X (Φ'.comp (Linear.rightComp ℂ (𝟙_ C) σ))) :
    CopyLabels (conjRange (D := D) σ J) (conjMul (D := D) σ m) (u ≫ σ) (fun i j => p i j ≫ σ) N X Φ' := by
  obtain ⟨e, F, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun x => e x ≫ σ, F, fun x => ⟨conj_fixed hσ (h1 x).1, fun h0 => (h1 x).2.1 ?_, ?_⟩,
    fun x y => ?_, ?_, fun x i j => ?_, fun i j => ?_, h6⟩
  · rw [← comp_cancel hσ (e x)]; simp only at h0; rw [h0, Limits.zero_comp]
  · have := (h1 x).2.2
    simpa only [LinearMap.comp_apply, Linear.rightComp_apply] using this
  · simp only; rw [conj_ptensor_mul hσ, h2]; split_ifs <;> simp
  · rw [← h3, Preadditive.sum_comp]
  · simp only; rw [conj_ptensor_mul hσ, h4]; split_ifs <;> simp
  · simp only; rw [h5, Preadditive.sum_comp]

/-- **The labels of every COPY reading of `J′`** from those of every COPY reading of `J`. -/
theorem copyLabels_of_conj {I : Type} [DecidableEq I] {p : I → I → (𝟙_ C ⟶ H)} {A : Type} {N : A → ℂ}
    (hJ : ∀ (X : Type) [Fintype X] [DecidableEq X] (Φ : (𝟙_ C ⟶ H) →ₗ[ℂ] (X → ℂ)),
      IsCopyReading R J m u X Φ → CopyLabels J m u p N X Φ)
    (X : Type) [Fintype X] [DecidableEq X] (Φ' : (𝟙_ C ⟶ H') →ₗ[ℂ] (X → ℂ))
    (h : IsCopyReading R (conjRange (D := D) σ J) (conjMul (D := D) σ m) (u ≫ σ) X Φ') :
    CopyLabels (conjRange (D := D) σ J) (conjMul (D := D) σ m) (u ≫ σ) (fun i j => p i j ≫ σ) N X Φ' :=
  CopyLabels.conj hσ (hJ X _ (IsCopyReading.of_conj hσ h))

end Conj

end SymPlGH.Paper.Section15
