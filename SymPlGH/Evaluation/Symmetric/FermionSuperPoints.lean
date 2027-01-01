module

public import SymPlGH.Evaluation.Symmetric.FermionNeutralSpecial
public import SymPlGH.Evaluation.Symmetric.FermionNeutralFrame
public import SymPlGH.Evaluation.Symmetric.CentreCopyPoints

/-!
# The super coordinate algebra of orthonormal even and odd points

See Lemma 17.16: on N use the normalized product sqrt(r) mu and unit eta/sqrt(r); the restricted
products m_(g,h) = sqrt(r) mu_(g,h) are coisometries, and the unit, associativity and Frobenius identities
hold by restriction. The map a ↦ a_b is an isomorphism of superalgebras with involution from N_cat onto the
fibre, and `ε ⊗ I_f = I_f ⊗ ε`.

Let `U i : 1 → W` and `V j : f → W` be orthonormal even and odd points of an object `W`, with `f ⊗ f ≅ 1` unitary,
resolving a projection `Π` (`Σ U†U + Σ V†V = Π`), whose products under a product `μ` of `W` are combinations of the
points with coefficients `M` vanishing off the parities, and whose unit is a combination of the even points
(`SuperPoints`). When `μ` is associative, unital and Frobenius, `Π` grades it and `|s|² ((Π ⊗ Π) μ)^* (Π ⊗ Π) μ = Π`,
the coefficients `s M` and `s⁻¹ e` satisfy the special law (`coord_special_all`), the unit laws, the associativity law
and the Frobenius law (`coord_frobenius_all`) at every pattern of parities, and so form a special dagger Frobenius
matrix algebra (`specialDaggerFrobeniusMatrix`) respecting the parity (`parity_mul`, `parity_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.CopyPartition SymPlGH.Algebra.SuperStar
open scoped Kronecker

universe u v

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K] [MonoidalPreadditive K]
  [MonoidalLinear ℂ K] {m m' : ℕ}

/-- **Orthonormal even and odd points carrying a superalgebra in coordinates**: even points `U i : 1 → W` and odd
points `V j : f → W`, orthonormal and resolving the projection `Pr` (`Pr = Σ U†U + Σ V†V`), whose products (read
on the unit, on `f` and through the square `ε`) are the combinations of the points with the coefficients `M`, which
vanish off the parities, and whose unit is the combination of the even points with the coefficients `e`, which
vanish on the odd points. -/
structure SuperPoints (dK : MonoidalDagger K) {f W : K} (ε : f ⊗ f ≅ 𝟙_ K) (Pr : W ⟶ W)
    (U : Fin m → (𝟙_ K ⟶ W)) (V : Fin m' → (f ⟶ W)) (μ : W ⊗ W ⟶ W) (η : 𝟙_ K ⟶ W)
    (M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ) (e : Fin m ⊕ Fin m' → ℂ) : Prop where
  orthU : ∀ i i', U i' ≫ dK.adjoint (U i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _
  orthV : ∀ j j', V j' ≫ dK.adjoint (V j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 _
  total : Pr = ∑ i, dK.adjoint (U i) ≫ U i + ∑ j, dK.adjoint (V j) ≫ V j
  ee : ∀ i j, (λ_ (𝟙_ K)).inv ≫ (U i ⊗ₘ U j) ≫ μ = ∑ k, M (.inl i) (.inl j) (.inl k) • U k
  eo : ∀ i j, (λ_ f).inv ≫ (U i ⊗ₘ V j) ≫ μ = ∑ k, M (.inl i) (.inr j) (.inr k) • V k
  oe : ∀ i j, (ρ_ f).inv ≫ (V i ⊗ₘ U j) ≫ μ = ∑ k, M (.inr i) (.inl j) (.inr k) • V k
  oo : ∀ i j, ε.inv ≫ (V i ⊗ₘ V j) ≫ μ = ∑ k, M (.inr i) (.inr j) (.inl k) • U k
  unit : η = ∑ k, e (.inl k) • U k
  shapeM : M = GeneratedReading.frameM (fun i j k => M (.inl i) (.inl j) (.inl k))
    (fun i j k => M (.inl i) (.inr j) (.inr k)) (fun i j k => M (.inr i) (.inl j) (.inr k))
    (fun i j k => M (.inr i) (.inr j) (.inl k))
  shapeE : e = Sum.elim (fun i => e (.inl i)) 0

namespace SuperPoints

variable {dK : MonoidalDagger K} {f W : K} {ε : f ⊗ f ≅ 𝟙_ K} {Pr : W ⟶ W} {U : Fin m → (𝟙_ K ⟶ W)}
  {V : Fin m' → (f ⟶ W)} {μ : W ⊗ W ⟶ W} {η : 𝟙_ K ⟶ W} {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ}
  {e : Fin m ⊕ Fin m' → ℂ} (hP : SuperPoints dK ε Pr U V μ η M e)

include hP

/-! ## The projection -/

/-- The projection fixes the even points. -/
theorem U_comp_proj (h₁f : ∀ g : 𝟙_ K ⟶ f, g = 0) (k : Fin m) : U k ≫ Pr = U k := by
  rw [hP.total, Preadditive.comp_add, Preadditive.comp_sum, Preadditive.comp_sum]
  have h0 : ∑ j, U k ≫ dK.adjoint (V j) ≫ V j = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [← Category.assoc, h₁f (U k ≫ _), Limits.zero_comp]
  rw [h0, add_zero]
  simp only [← Category.assoc, hP.orthU, Linear.smul_comp, Category.id_comp]
  rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ k) h)]
  simp

/-- The projection fixes the odd points. -/
theorem V_comp_proj (hf₁ : ∀ g : f ⟶ 𝟙_ K, g = 0) (k : Fin m') : V k ≫ Pr = V k := by
  rw [hP.total, Preadditive.comp_add, Preadditive.comp_sum, Preadditive.comp_sum]
  have h0 : ∑ i, V k ≫ dK.adjoint (U i) ≫ U i = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [← Category.assoc, hf₁ (V k ≫ _), Limits.zero_comp]
  rw [h0, zero_add]
  simp only [← Category.assoc, hP.orthV, Linear.smul_comp, Category.id_comp]
  rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ k) h)]
  simp

/-- The projection is self-adjoint. -/
theorem proj_adjoint : dK.adjoint Pr = Pr := by
  rw [hP.total, map_add, map_sum, map_sum]
  simp only [dK.adjoint_comp, dK.adjoint_adjoint]

/-- The projection is idempotent. -/
theorem proj_idem (h₁f : ∀ g : 𝟙_ K ⟶ f, g = 0) (hf₁ : ∀ g : f ⟶ 𝟙_ K, g = 0) : Pr ≫ Pr = Pr := by
  have h : Pr ≫ Pr = (∑ i, dK.adjoint (U i) ≫ U i + ∑ j, dK.adjoint (V j) ≫ V j) ≫ Pr := by rw [← hP.total]
  rw [h, Preadditive.add_comp, Preadditive.sum_comp, Preadditive.sum_comp]
  simp only [Category.assoc, hP.U_comp_proj h₁f, hP.V_comp_proj hf₁]
  exact hP.total.symm

/-- A projection followed by the adjoint of a point it fixes is the adjoint of the point. -/
theorem proj_comp_adjoint {S : K} (x : S ⟶ W) (hx : x ≫ Pr = x) : Pr ≫ dK.adjoint x = dK.adjoint x := by
  rw [← hP.proj_adjoint, ← dK.adjoint_comp, hx]

/-- **The pair points resolve the tensor square of the projection.** -/
theorem pair_total (hε : dK.adjoint ε.hom = ε.inv) :
    (∑ i, ∑ j, dK.adjoint (pairEE U i j) ≫ pairEE U i j) + (∑ i, ∑ j, dK.adjoint (pairOO V ε i j) ≫ pairOO V ε i j) +
      ((∑ i, ∑ j, dK.adjoint (pairEO U V i j) ≫ pairEO U V i j) +
        (∑ i, ∑ j, dK.adjoint (pairOE U V i j) ≫ pairOE U V i j)) = Pr ⊗ₘ Pr := by
  have hε' : dK.adjoint ε.inv = ε.hom := by
    rw [← hε]
    exact dK.adjoint_adjoint _
  have key : ∀ {X Y : K} (s : X ⟶ Y) (a : Y ⟶ W ⊗ W) (hs : dK.adjoint s ≫ s = 𝟙 Y) (b : X ⟶ W ⊗ W),
      b = s ≫ a → dK.adjoint b ≫ b = dK.adjoint a ≫ a := fun s a hs b hb => by
    rw [hb, dK.adjoint_comp, Category.assoc, ← Category.assoc (dK.adjoint s), hs, Category.id_comp]
  have hEE : ∀ i j, dK.adjoint (pairEE U i j) ≫ pairEE U i j =
      (dK.adjoint (U i) ≫ U i) ⊗ₘ (dK.adjoint (U j) ≫ U j) := fun i j => by
    rw [key (λ_ (𝟙_ K)).inv (U i ⊗ₘ U j)
        (by rw [SymPlGH.Decision.Spaces.Graded.adjoint_leftUnitor_inv, Iso.hom_inv_id]) (pairEE U i j) rfl,
      SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, tensorHom_comp_tensorHom]
  have hOO : ∀ i j, dK.adjoint (pairOO V ε i j) ≫ pairOO V ε i j =
      (dK.adjoint (V i) ≫ V i) ⊗ₘ (dK.adjoint (V j) ≫ V j) := fun i j => by
    rw [key ε.inv (V i ⊗ₘ V j) (by rw [hε', Iso.hom_inv_id]) (pairOO V ε i j) rfl,
      SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, tensorHom_comp_tensorHom]
  have hEO : ∀ i j, dK.adjoint (pairEO U V i j) ≫ pairEO U V i j =
      (dK.adjoint (U i) ≫ U i) ⊗ₘ (dK.adjoint (V j) ≫ V j) := fun i j => by
    rw [key (λ_ f).inv (U i ⊗ₘ V j)
        (by rw [SymPlGH.Decision.Spaces.Graded.adjoint_leftUnitor_inv, Iso.hom_inv_id]) (pairEO U V i j) rfl,
      SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, tensorHom_comp_tensorHom]
  have hOE : ∀ i j, dK.adjoint (pairOE U V i j) ≫ pairOE U V i j =
      (dK.adjoint (V i) ≫ V i) ⊗ₘ (dK.adjoint (U j) ≫ U j) := fun i j => by
    rw [key (ρ_ f).inv (V i ⊗ₘ U j)
        (by rw [SymPlGH.Decision.Spaces.Graded.adjoint_rightUnitor_inv, Iso.hom_inv_id]) (pairOE U V i j) rfl,
      SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, tensorHom_comp_tensorHom]
  simp only [hEE, hOO, hEO, hOE]
  rw [hP.total, MonoidalPreadditive.add_tensor, MonoidalPreadditive.tensor_add,
    MonoidalPreadditive.tensor_add, sum_tensor, sum_tensor, sum_tensor, sum_tensor]
  simp only [tensor_sum]
  abel

/-- When the fermion has no points and no copoints, the compressed multiplication `(Pr ⊗ Pr) ≫ μ`
    has Gram map `μ† ≫ (Pr ⊗ Pr) ≫ μ`. -/
theorem compressed_adjoint_comp (h₁f : ∀ g : 𝟙_ K ⟶ f, g = 0) (hf₁ : ∀ g : f ⟶ 𝟙_ K, g = 0) :
    dK.adjoint ((Pr ⊗ₘ Pr) ≫ μ) ≫ ((Pr ⊗ₘ Pr) ≫ μ) = dK.adjoint μ ≫ (Pr ⊗ₘ Pr) ≫ μ := by
  rw [dK.adjoint_comp, SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, hP.proj_adjoint, Category.assoc,
    ← Category.assoc (Pr ⊗ₘ Pr), tensorHom_comp_tensorHom, hP.proj_idem h₁f hf₁]

/-! ## The special law -/

/-- The product of two even points in coordinates. -/
theorem ee' (i j : Fin m) : pairEE U i j ≫ μ = ∑ k, M (.inl i) (.inl j) (.inl k) • U k :=
  (Category.assoc _ _ _).trans (hP.ee i j)

/-- The product of an even and an odd point in coordinates. -/
theorem eo' (i : Fin m) (j : Fin m') : pairEO U V i j ≫ μ = ∑ k, M (.inl i) (.inr j) (.inr k) • V k :=
  (Category.assoc _ _ _).trans (hP.eo i j)

/-- The product of an odd and an even point is the expansion in the odd points with the structure
    constants. -/
theorem oe' (i : Fin m') (j : Fin m) : pairOE U V i j ≫ μ = ∑ k, M (.inr i) (.inl j) (.inr k) • V k :=
  (Category.assoc _ _ _).trans (hP.oe i j)

/-- The product of two odd points is the expansion in the even points with the structure constants. -/
theorem oo' (i j : Fin m') : pairOO V ε i j ≫ μ = ∑ k, M (.inr i) (.inr j) (.inl k) • U k :=
  (Category.assoc _ _ _).trans (hP.oo i j)

/-- **The special law at the even coordinates.** -/
theorem coord_special_even (h1 : 𝟙 (𝟙_ K) ≠ 0) (h₁f : ∀ g : 𝟙_ K ⟶ f, g = 0) (hf₁ : ∀ g : f ⟶ 𝟙_ K, g = 0)
    (hε : dK.adjoint ε.hom = ε.inv) {c : ℂ}
    (hco : c • (dK.adjoint ((Pr ⊗ₘ Pr) ≫ μ) ≫ ((Pr ⊗ₘ Pr) ≫ μ)) = Pr) (k k' : Fin m) :
    c * (∑ i, ∑ j, M (.inl i) (.inl j) (.inl k) * star (M (.inl i) (.inl j) (.inl k')) +
      ∑ i, ∑ j, M (.inr i) (.inr j) (.inl k) * star (M (.inr i) (.inr j) (.inl k'))) =
      if k = k' then 1 else 0 := by
  have hA : U k' ≫ (c • (dK.adjoint μ ≫ (Pr ⊗ₘ Pr) ≫ μ)) ≫ dK.adjoint (U k) =
      (if k = k' then (1 : ℂ) else 0) • 𝟙 _ := by
    rw [← hP.compressed_adjoint_comp h₁f hf₁, hco, ← Category.assoc, hP.U_comp_proj h₁f, hP.orthU]
  rw [← hP.pair_total hε] at hA
  simp only [Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp,
    Preadditive.comp_sum, Category.assoc, special_term hP.orthU (hP.ee' _ _), special_term hP.orthU (hP.oo' _ _),
    special_term_zero hf₁, Finset.sum_const_zero, add_zero] at hA
  simp only [← Finset.sum_smul, ← add_smul, smul_smul] at hA
  exact smul_left_injective ℂ h1 hA

/-- **The special law at the odd coordinates.** -/
theorem coord_special_odd (hf1 : 𝟙 f ≠ 0) (h₁f : ∀ g : 𝟙_ K ⟶ f, g = 0) (hf₁ : ∀ g : f ⟶ 𝟙_ K, g = 0)
    (hε : dK.adjoint ε.hom = ε.inv) {c : ℂ}
    (hco : c • (dK.adjoint ((Pr ⊗ₘ Pr) ≫ μ) ≫ ((Pr ⊗ₘ Pr) ≫ μ)) = Pr) (k k' : Fin m') :
    c * (∑ i, ∑ j, M (.inl i) (.inr j) (.inr k) * star (M (.inl i) (.inr j) (.inr k')) +
      ∑ i, ∑ j, M (.inr i) (.inl j) (.inr k) * star (M (.inr i) (.inl j) (.inr k'))) =
      if k = k' then 1 else 0 := by
  have hA : V k' ≫ (c • (dK.adjoint μ ≫ (Pr ⊗ₘ Pr) ≫ μ)) ≫ dK.adjoint (V k) =
      (if k = k' then (1 : ℂ) else 0) • 𝟙 _ := by
    rw [← hP.compressed_adjoint_comp h₁f hf₁, hco, ← Category.assoc, hP.V_comp_proj hf₁, hP.orthV]
  rw [← hP.pair_total hε] at hA
  simp only [Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp,
    Preadditive.comp_sum, Category.assoc, special_term hP.orthV (hP.eo' _ _), special_term hP.orthV (hP.oe' _ _),
    special_term_zero h₁f, Finset.sum_const_zero, zero_add] at hA
  simp only [← Finset.sum_smul, ← add_smul, smul_smul] at hA
  exact smul_left_injective ℂ hf1 hA

/-! ## The Frobenius law -/

omit hP in
/-- **The term of an intermediate point in the Frobenius law**, before the coefficients are read off. -/
theorem frob_point {A E Kk D S B : K} (xa : A ⟶ W) (xe : E ⟶ W) (xk : Kk ⟶ W) (xd : D ⟶ W) (xb : B ⟶ W)
    (ha : xa ≫ Pr = xa) (hb : xb ≫ Pr = xb) (hd : Pr ≫ dK.adjoint xd = dK.adjoint xd) (σ : S ⟶ A ⊗ E)
    (τ' : Kk ⊗ D ⟶ S) :
    σ ≫ (xa ⊗ₘ xe) ≫ (W ◁ (dK.adjoint μ ≫ ((dK.adjoint xb ≫ xb) ⊗ₘ Pr))) ≫ (α_ W W W).inv ≫
        (((Pr ⊗ₘ Pr) ≫ μ) ▷ W) ≫ (dK.adjoint xk ⊗ₘ dK.adjoint xd) ≫ τ' =
      σ ≫ (A ◁ (xe ≫ dK.adjoint μ ≫ (dK.adjoint xb ⊗ₘ dK.adjoint xd))) ≫ (α_ A B D).inv ≫
        (((xa ⊗ₘ xb) ≫ μ ≫ dK.adjoint xk) ▷ D) ≫ τ' := by
  have s1 : (((Pr ⊗ₘ Pr) ≫ μ) ▷ W) ≫ (dK.adjoint xk ⊗ₘ dK.adjoint xd) =
      ((W ⊗ W) ◁ dK.adjoint xd) ≫ (((Pr ⊗ₘ Pr) ≫ μ ≫ dK.adjoint xk) ▷ D) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, tensorHom_def']
  have s2 : (α_ W W W).inv ≫ ((W ⊗ W) ◁ dK.adjoint xd) = (W ◁ (W ◁ dK.adjoint xd)) ≫ (α_ W W D).inv :=
    (associator_inv_naturality_right W W (dK.adjoint xd)).symm
  have s3 : ((dK.adjoint xb ≫ xb) ⊗ₘ Pr) ≫ (W ◁ dK.adjoint xd) =
      (dK.adjoint xb ⊗ₘ dK.adjoint xd) ≫ (xb ▷ D) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, hd, ← tensorHom_id, tensorHom_comp_tensorHom,
      Category.comp_id]
  have s4 : (xa ⊗ₘ xe) ≫ (W ◁ (dK.adjoint μ ≫ ((dK.adjoint xb ≫ xb) ⊗ₘ Pr))) ≫ (W ◁ (W ◁ dK.adjoint xd)) =
      (A ◁ (xe ≫ dK.adjoint μ ≫ (dK.adjoint xb ⊗ₘ dK.adjoint xd))) ≫ (xa ⊗ₘ (xb ▷ D)) := by
    rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc, s3, ← id_tensorHom, ← id_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    simp only [Category.assoc]
  have s5 : (xa ⊗ₘ (xb ▷ D)) ≫ (α_ W W D).inv = (α_ A B D).inv ≫ ((xa ⊗ₘ xb) ▷ D) := by
    rw [← tensorHom_id xb, ← tensorHom_id (xa ⊗ₘ xb), associator_inv_naturality]
  have s6 : ((xa ⊗ₘ xb) ▷ D) ≫ (((Pr ⊗ₘ Pr) ≫ μ ≫ dK.adjoint xk) ▷ D) =
      (((xa ⊗ₘ xb) ≫ μ ≫ dK.adjoint xk) ▷ D) := by
    rw [← comp_whiskerRight, ← Category.assoc (xa ⊗ₘ xb), tensorHom_comp_tensorHom, ha, hb]
  calc σ ≫ (xa ⊗ₘ xe) ≫ (W ◁ (dK.adjoint μ ≫ ((dK.adjoint xb ≫ xb) ⊗ₘ Pr))) ≫ (α_ W W W).inv ≫
        (((Pr ⊗ₘ Pr) ≫ μ) ▷ W) ≫ (dK.adjoint xk ⊗ₘ dK.adjoint xd) ≫ τ'
      = σ ≫ ((xa ⊗ₘ xe) ≫ (W ◁ (dK.adjoint μ ≫ ((dK.adjoint xb ≫ xb) ⊗ₘ Pr))) ≫
          (W ◁ (W ◁ dK.adjoint xd))) ≫ (α_ W W D).inv ≫
          (((Pr ⊗ₘ Pr) ≫ μ ≫ dK.adjoint xk) ▷ D) ≫ τ' := by
        rw [reassoc_of% s1, reassoc_of% s2]
        simp only [Category.assoc]
    _ = σ ≫ (A ◁ (xe ≫ dK.adjoint μ ≫ (dK.adjoint xb ⊗ₘ dK.adjoint xd))) ≫ ((xa ⊗ₘ (xb ▷ D)) ≫
          (α_ W W D).inv) ≫ (((Pr ⊗ₘ Pr) ≫ μ ≫ dK.adjoint xk) ▷ D) ≫ τ' := by
        rw [s4]
        simp only [Category.assoc]
    _ = _ := by
        rw [s5, Category.assoc, reassoc_of% s6]

/-- **The Frobenius side of the law splits over the intermediate points.** -/
theorem frob_expand (h₁f : ∀ g : 𝟙_ K ⟶ f, g = 0) (hf₁ : ∀ g : f ⟶ 𝟙_ K, g = 0) {A E Kk D S : K}
    (xa : A ⟶ W) (xe : E ⟶ W) (xk : Kk ⟶ W) (xd : D ⟶ W) (ha : xa ≫ Pr = xa) (hd : xd ≫ Pr = xd)
    (σ : S ⟶ A ⊗ E) (τ' : Kk ⊗ D ⟶ S) :
    σ ≫ (xa ⊗ₘ xe) ≫ (W ◁ (dK.adjoint μ ≫ (Pr ⊗ₘ Pr))) ≫ (α_ W W W).inv ≫ (((Pr ⊗ₘ Pr) ≫ μ) ▷ W) ≫
        (dK.adjoint xk ⊗ₘ dK.adjoint xd) ≫ τ' =
      ∑ i, σ ≫ (A ◁ (xe ≫ dK.adjoint μ ≫ (dK.adjoint (U i) ⊗ₘ dK.adjoint xd))) ≫ (α_ A (𝟙_ K) D).inv ≫
          (((xa ⊗ₘ U i) ≫ μ ≫ dK.adjoint xk) ▷ D) ≫ τ' +
        ∑ j, σ ≫ (A ◁ (xe ≫ dK.adjoint μ ≫ (dK.adjoint (V j) ⊗ₘ dK.adjoint xd))) ≫ (α_ A f D).inv ≫
          (((xa ⊗ₘ V j) ≫ μ ≫ dK.adjoint xk) ▷ D) ≫ τ' := by
  have hd' := hP.proj_comp_adjoint xd hd
  have hsplit : Pr ⊗ₘ Pr = ∑ i, ((dK.adjoint (U i) ≫ U i) ⊗ₘ Pr) + ∑ j, ((dK.adjoint (V j) ≫ V j) ⊗ₘ Pr) := by
    rw [← sum_tensor, ← sum_tensor, ← MonoidalPreadditive.add_tensor, ← hP.total]
  conv_lhs => rw [show dK.adjoint μ ≫ (Pr ⊗ₘ Pr) = dK.adjoint μ ≫ (∑ i, ((dK.adjoint (U i) ≫ U i) ⊗ₘ Pr) +
    ∑ j, ((dK.adjoint (V j) ≫ V j) ⊗ₘ Pr)) from by rw [← hsplit]]
  simp only [Preadditive.comp_add, Preadditive.comp_sum, MonoidalPreadditive.whiskerLeft_add,
    whiskerLeft_sum, Preadditive.add_comp, Preadditive.sum_comp]
  rw [Finset.sum_congr rfl fun i _ => frob_point xa xe xk xd (U i) ha (hP.U_comp_proj h₁f i) hd' σ τ',
    Finset.sum_congr rfl fun j _ => frob_point xa xe xk xd (V j) ha (hP.V_comp_proj hf₁ j) hd' σ τ']

omit hP in
/-- **The product side of the Frobenius law in coefficients.** -/
theorem frob_product {A E Kk D S : K} (xa : A ⟶ W) (xe : E ⟶ W) (xk : Kk ⟶ W) (xd : D ⟶ W) (σ : S ⟶ A ⊗ E)
    (τ0 : S ⟶ Kk ⊗ D) {n : ℕ} {z : Fin n → (S ⟶ W)}
    (hz : ∀ i i', z i' ≫ dK.adjoint (z i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _) {c c' : Fin n → ℂ}
    (hp : σ ≫ (xa ⊗ₘ xe) ≫ μ = ∑ l, c l • z l) (hq : τ0 ≫ (xk ⊗ₘ xd) ≫ μ = ∑ l, c' l • z l) :
    σ ≫ (xa ⊗ₘ xe) ≫ μ ≫ dK.adjoint μ ≫ (dK.adjoint xk ⊗ₘ dK.adjoint xd) ≫ dK.adjoint τ0 =
      (∑ l, c l * star (c' l)) • 𝟙 S := by
  have hq' : (τ0 ≫ (xk ⊗ₘ xd)) ≫ μ = ∑ l, c' l • z l := (Category.assoc _ _ _).trans hq
  have hl : ∀ l, z l ≫ dK.adjoint μ ≫ (dK.adjoint xk ⊗ₘ dK.adjoint xd) ≫ dK.adjoint τ0 = star (c' l) • 𝟙 S :=
    fun l => by
      have h := congrArg dK.adjoint (comp_adjoint_point_coeff (dK := dK) hz hq' l)
      rw [dagger_smul_id, dK.adjoint_comp, dK.adjoint_comp, dK.adjoint_adjoint, dK.adjoint_comp,
        SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom] at h
      simpa only [Category.assoc] using h
  rw [← Category.assoc σ, ← Category.assoc (σ ≫ _), Category.assoc σ, hp, Preadditive.sum_comp]
  simp only [Linear.smul_comp, Category.assoc, hl, smul_smul, Finset.sum_smul]

omit hP in
/-- **A term of the Frobenius law at an intermediate point of the right parity** is the product of the
coefficients. -/
theorem frob_term_valid {A E Kk D S B : K} (xa : A ⟶ W) (xd : D ⟶ W) (xb : B ⟶ W) (σ : S ⟶ A ⊗ E)
    (τ' : Kk ⊗ D ⟶ S) (ρ : E ≅ B ⊗ D) (hρ : dK.adjoint ρ.hom = ρ.inv) (σ0 : Kk ≅ A ⊗ B)
    (hcoh : σ ≫ (A ◁ ρ.hom) ≫ (α_ A B D).inv ≫ (σ0.inv ▷ D) ≫ τ' = 𝟙 S)
    {n1 n0 : ℕ} {z1 : Fin n1 → (E ⟶ W)} {z0 : Fin n0 → (Kk ⟶ W)}
    (hz1 : ∀ i i', z1 i' ≫ dK.adjoint (z1 i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hz0 : ∀ i i', z0 i' ≫ dK.adjoint (z0 i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    {c1 : Fin n1 → ℂ} {c0 : Fin n0 → ℂ} (h1 : ρ.hom ≫ (xb ⊗ₘ xd) ≫ μ = ∑ l, c1 l • z1 l)
    (h0 : σ0.hom ≫ (xa ⊗ₘ xb) ≫ μ = ∑ l, c0 l • z0 l) (e0 : Fin n1) (k0 : Fin n0) :
    σ ≫ (A ◁ (z1 e0 ≫ dK.adjoint μ ≫ (dK.adjoint xb ⊗ₘ dK.adjoint xd))) ≫ (α_ A B D).inv ≫
        (((xa ⊗ₘ xb) ≫ μ ≫ dK.adjoint (z0 k0)) ▷ D) ≫ τ' = (c0 k0 * star (c1 e0)) • 𝟙 S := by
  have hA : z1 e0 ≫ dK.adjoint μ ≫ (dK.adjoint xb ⊗ₘ dK.adjoint xd) = star (c1 e0) • ρ.hom := by
    have h := congrArg dK.adjoint (comp_adjoint_point_coeff (dK := dK) hz1
      ((Category.assoc _ _ _).trans h1) e0)
    rw [dagger_smul_id, dK.adjoint_comp, dK.adjoint_comp, dK.adjoint_adjoint, dK.adjoint_comp,
      SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, hρ] at h
    have h' := congrArg (· ≫ ρ.hom) h
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Linear.smul_comp, Category.id_comp] using h'
  have hB : (xa ⊗ₘ xb) ≫ μ ≫ dK.adjoint (z0 k0) = c0 k0 • σ0.inv := by
    have h := congrArg (σ0.inv ≫ ·) (comp_adjoint_point_coeff (dK := dK) hz0 ((Category.assoc _ _ _).trans h0) k0)
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Linear.comp_smul, Category.comp_id] using h
  rw [hA, hB, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, hcoh]

omit hP in
/-- **A term of the Frobenius law at an intermediate point of the wrong parity vanishes.** -/
theorem frob_term_zero {A E Kk D S B : K} (xa : A ⟶ W) (xe : E ⟶ W) (xk : Kk ⟶ W) (xd : D ⟶ W) (xb : B ⟶ W)
    (σ : S ⟶ A ⊗ E) (τ' : Kk ⊗ D ⟶ S) (hz : ∀ g : E ⟶ B ⊗ D, g = 0) :
    σ ≫ (A ◁ (xe ≫ dK.adjoint μ ≫ (dK.adjoint xb ⊗ₘ dK.adjoint xd))) ≫ (α_ A B D).inv ≫
        (((xa ⊗ₘ xb) ≫ μ ≫ dK.adjoint xk) ▷ D) ≫ τ' = 0 := by
  rw [hz (xe ≫ _), MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]

omit hP in
/-- If every arrow into an object is zero, every arrow into an isomorphic object is zero. -/
theorem zero_of_iso {S X Y : K} (i : X ≅ Y) (h : ∀ g : S ⟶ Y, g = 0) (g : S ⟶ X) : g = 0 := by
  rw [← Category.comp_id g, ← i.hom_inv_id, ← Category.assoc, h (g ≫ i.hom), Limits.zero_comp]

omit hP in
/-- A four-step composite equals a target arrow when its parts satisfy the given coherences. -/
theorem coh_of {S A B C D : K} (p : S ⟶ A) (q : A ⟶ B) (r : B ⟶ C) (t : C ⟶ D) (τ0 : S ⟶ D) (τ' : D ⟶ S)
    (h : p ≫ q ≫ r ≫ t = τ0) (hτ : τ0 ≫ τ' = 𝟙 S) : p ≫ q ≫ r ≫ t ≫ τ' = 𝟙 S := by
  rw [← hτ, ← h]
  simp only [Category.assoc]

/-- **The Frobenius law in coefficients, with even intermediate points.** -/
theorem frob_coeff_even {A E Kk D S : K}
    (h₁f : ∀ g : 𝟙_ K ⟶ f, g = 0) (hf₁ : ∀ g : f ⟶ 𝟙_ K, g = 0)
    (hcf : (W ◁ (dK.adjoint μ ≫ (Pr ⊗ₘ Pr))) ≫ (α_ W W W).inv ≫ (((Pr ⊗ₘ Pr) ≫ μ) ▷ W) =
      (Pr ▷ W) ≫ μ ≫ dK.adjoint μ ≫ (Pr ⊗ₘ Pr)) (h1 : 𝟙 S ≠ 0)
    (xa : A ⟶ W) (xd : D ⟶ W) (ha : xa ≫ Pr = xa) (hd : xd ≫ Pr = xd) (σ : S ⟶ A ⊗ E) (τ0 : S ⟶ Kk ⊗ D)
    (ρ : E ≅ 𝟙_ K ⊗ D) (hρ : dK.adjoint ρ.hom = ρ.inv) (σ0 : Kk ≅ A ⊗ 𝟙_ K)
    (hcoh : σ ≫ (A ◁ ρ.hom) ≫ (α_ A (𝟙_ K) D).inv ≫ (σ0.inv ▷ D) = τ0) (hτ : τ0 ≫ dK.adjoint τ0 = 𝟙 S)
    (hzero : ∀ g : E ⟶ f ⊗ D, g = 0)
    {n1 n0 n : ℕ} {z1 : Fin n1 → (E ⟶ W)} {z0 : Fin n0 → (Kk ⟶ W)} {z : Fin n → (S ⟶ W)}
    (hz1 : ∀ i i', z1 i' ≫ dK.adjoint (z1 i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hz0 : ∀ i i', z0 i' ≫ dK.adjoint (z0 i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hz : ∀ i i', z i' ≫ dK.adjoint (z i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hk : ∀ k, z0 k ≫ Pr = z0 k)
    {c1 : Fin m → Fin n1 → ℂ} {c0 : Fin m → Fin n0 → ℂ} {c c' : Fin n → ℂ}
    (hc1 : ∀ b, ρ.hom ≫ (U b ⊗ₘ xd) ≫ μ = ∑ l, c1 b l • z1 l)
    (hc0 : ∀ b, σ0.hom ≫ (xa ⊗ₘ U b) ≫ μ = ∑ l, c0 b l • z0 l) (e0 : Fin n1) (k0 : Fin n0)
    (hp : σ ≫ (xa ⊗ₘ z1 e0) ≫ μ = ∑ l, c l • z l) (hq : τ0 ≫ (z0 k0 ⊗ₘ xd) ≫ μ = ∑ l, c' l • z l) :
    ∑ l, c l * star (c' l) = ∑ b, c0 b k0 * star (c1 b e0) := by
  have hL := frob_product (dK := dK) (μ := μ) xa (z1 e0) (z0 k0) xd σ τ0 hz hp hq
  have hk' := hP.proj_comp_adjoint (z0 k0) (hk k0)
  have hd' := hP.proj_comp_adjoint xd hd
  have hE := hP.frob_expand h₁f hf₁ xa (z1 e0) (z0 k0) xd ha hd σ (dK.adjoint τ0)
  rw [reassoc_of% hcf] at hE
  have hPa : (xa ⊗ₘ z1 e0) ≫ (Pr ▷ W) = xa ⊗ₘ z1 e0 := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, ha, Category.comp_id]
  have hPk : (Pr ⊗ₘ Pr) ≫ (dK.adjoint (z0 k0) ⊗ₘ dK.adjoint xd) = dK.adjoint (z0 k0) ⊗ₘ dK.adjoint xd := by
    rw [tensorHom_comp_tensorHom, hk', hd']
  rw [reassoc_of% hPa, reassoc_of% hPk, hL] at hE
  rw [Finset.sum_congr rfl fun b _ => frob_term_valid xa xd (U b) σ (dK.adjoint τ0) ρ hρ σ0
      (coh_of _ _ _ _ _ _ hcoh hτ) hz1 hz0
      (hc1 b) (hc0 b) e0 k0,
    Finset.sum_congr rfl fun j _ => frob_term_zero xa (z1 e0) (z0 k0) xd (V j) σ (dK.adjoint τ0) hzero,
    Finset.sum_const_zero, add_zero, ← Finset.sum_smul] at hE
  exact smul_left_injective ℂ h1 hE

/-- **The Frobenius law in coefficients, with odd intermediate points.** -/
theorem frob_coeff_odd {A E Kk D S : K}
    (h₁f : ∀ g : 𝟙_ K ⟶ f, g = 0) (hf₁ : ∀ g : f ⟶ 𝟙_ K, g = 0)
    (hcf : (W ◁ (dK.adjoint μ ≫ (Pr ⊗ₘ Pr))) ≫ (α_ W W W).inv ≫ (((Pr ⊗ₘ Pr) ≫ μ) ▷ W) =
      (Pr ▷ W) ≫ μ ≫ dK.adjoint μ ≫ (Pr ⊗ₘ Pr)) (h1 : 𝟙 S ≠ 0)
    (xa : A ⟶ W) (xd : D ⟶ W) (ha : xa ≫ Pr = xa) (hd : xd ≫ Pr = xd) (σ : S ⟶ A ⊗ E) (τ0 : S ⟶ Kk ⊗ D)
    (ρ : E ≅ f ⊗ D) (hρ : dK.adjoint ρ.hom = ρ.inv) (σ0 : Kk ≅ A ⊗ f)
    (hcoh : σ ≫ (A ◁ ρ.hom) ≫ (α_ A f D).inv ≫ (σ0.inv ▷ D) = τ0) (hτ : τ0 ≫ dK.adjoint τ0 = 𝟙 S)
    (hzero : ∀ g : E ⟶ 𝟙_ K ⊗ D, g = 0)
    {n1 n0 n : ℕ} {z1 : Fin n1 → (E ⟶ W)} {z0 : Fin n0 → (Kk ⟶ W)} {z : Fin n → (S ⟶ W)}
    (hz1 : ∀ i i', z1 i' ≫ dK.adjoint (z1 i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hz0 : ∀ i i', z0 i' ≫ dK.adjoint (z0 i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hz : ∀ i i', z i' ≫ dK.adjoint (z i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hk : ∀ k, z0 k ≫ Pr = z0 k)
    {c1 : Fin m' → Fin n1 → ℂ} {c0 : Fin m' → Fin n0 → ℂ} {c c' : Fin n → ℂ}
    (hc1 : ∀ b, ρ.hom ≫ (V b ⊗ₘ xd) ≫ μ = ∑ l, c1 b l • z1 l)
    (hc0 : ∀ b, σ0.hom ≫ (xa ⊗ₘ V b) ≫ μ = ∑ l, c0 b l • z0 l) (e0 : Fin n1) (k0 : Fin n0)
    (hp : σ ≫ (xa ⊗ₘ z1 e0) ≫ μ = ∑ l, c l • z l) (hq : τ0 ≫ (z0 k0 ⊗ₘ xd) ≫ μ = ∑ l, c' l • z l) :
    ∑ l, c l * star (c' l) = ∑ b, c0 b k0 * star (c1 b e0) := by
  have hL := frob_product (dK := dK) (μ := μ) xa (z1 e0) (z0 k0) xd σ τ0 hz hp hq
  have hk' := hP.proj_comp_adjoint (z0 k0) (hk k0)
  have hd' := hP.proj_comp_adjoint xd hd
  have hE := hP.frob_expand h₁f hf₁ xa (z1 e0) (z0 k0) xd ha hd σ (dK.adjoint τ0)
  rw [reassoc_of% hcf] at hE
  have hPa : (xa ⊗ₘ z1 e0) ≫ (Pr ▷ W) = xa ⊗ₘ z1 e0 := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, ha, Category.comp_id]
  have hPk : (Pr ⊗ₘ Pr) ≫ (dK.adjoint (z0 k0) ⊗ₘ dK.adjoint xd) = dK.adjoint (z0 k0) ⊗ₘ dK.adjoint xd := by
    rw [tensorHom_comp_tensorHom, hk', hd']
  rw [reassoc_of% hPa, reassoc_of% hPk, hL] at hE
  rw [Finset.sum_congr rfl fun b _ => frob_term_valid xa xd (V b) σ (dK.adjoint τ0) ρ hρ σ0
      (coh_of _ _ _ _ _ _ hcoh hτ) hz1 hz0
      (hc1 b) (hc0 b) e0 k0,
    Finset.sum_congr rfl fun j _ => frob_term_zero xa (z1 e0) (z0 k0) xd (U j) σ (dK.adjoint τ0) hzero,
    Finset.sum_const_zero, zero_add, ← Finset.sum_smul] at hE
  exact smul_left_injective ℂ h1 hE

/-! ## The laws at every pattern of parities -/

section Laws

variable (h1 : 𝟙 (𝟙_ K) ≠ 0) (hf1 : 𝟙 f ≠ 0) (h₁f : ∀ g : 𝟙_ K ⟶ f, g = 0) (hf₁ : ∀ g : f ⟶ 𝟙_ K, g = 0)
  (hε : dK.adjoint ε.hom = ε.inv)
  (hεc : (λ_ f).inv ≫ (ε.inv ▷ f) ≫ (α_ f f f).hom = (ρ_ f).inv ≫ (f ◁ ε.inv))

include h1 hf1 h₁f hf₁ hε hεc in
/-- **The Frobenius law in coordinates** (Lemma 17.16, by restriction): for a Frobenius product graded by `Pr`,
`Σ_l M(a, e, l) conj M(k, d, l) = Σ_b M(a, b, k) conj M(b, d, e)` at every pattern of parities. -/
theorem coord_frobenius_all (hfrob : (W ◁ dK.adjoint μ) ≫ (α_ W W W).inv ≫ (μ ▷ W) = μ ≫ dK.adjoint μ)
    (hgr : (Pr ▷ W) ≫ μ ≫ Pr = (Pr ⊗ₘ Pr) ≫ μ) (a e k d : Fin m ⊕ Fin m') :
    ∑ l, M a e l * star (M k d l) = ∑ b, M a b k * star (M b d e) := by
  have hcf := compressed_frobenius (d := dK) (hP.proj_idem h₁f hf₁) hfrob hgr
  have hε' : dK.adjoint ε.inv = ε.hom := by rw [← hε, dK.adjoint_adjoint]
  have hlu := SymPlGH.Decision.Spaces.Graded.adjoint_leftUnitor_inv dK
  have hru := SymPlGH.Decision.Spaces.Graded.adjoint_rightUnitor_inv dK
  have hU := hP.U_comp_proj h₁f
  have hV := hP.V_comp_proj hf₁
  have P1 : ∀ a e k d : Fin m, ∑ l, M (.inl a) (.inl e) (.inl l) * star (M (.inl k) (.inl d) (.inl l)) =
      ∑ b, M (.inl a) (.inl b) (.inl k) * star (M (.inl b) (.inl d) (.inl e)) := fun a e k d =>
    hP.frob_coeff_even h₁f hf₁ hcf h1 (U a) (U d) (hU a) (hU d) (λ_ _).inv (λ_ _).inv (λ_ (𝟙_ K)).symm
      (hlu _) (λ_ (𝟙_ K)).symm
      (by simp only [Iso.symm_hom, Iso.symm_inv]; monoidal) (by rw [hlu, Iso.inv_hom_id])
      (zero_of_iso (ρ_ f) h₁f) hP.orthU hP.orthU hP.orthU hU (fun b => hP.ee b d) (fun b => hP.ee a b) e k
      (hP.ee a e) (hP.ee k d)
  have P2 : ∀ (a e : Fin m) (k d : Fin m'), ∑ l, M (.inl a) (.inl e) (.inl l) * star (M (.inr k) (.inr d) (.inl l)) =
      ∑ b, M (.inl a) (.inr b) (.inr k) * star (M (.inr b) (.inr d) (.inl e)) := fun a e k d =>
    hP.frob_coeff_odd h₁f hf₁ hcf h1 (U a) (V d) (hU a) (hV d) (λ_ _).inv ε.inv ε.symm hε' (λ_ f).symm
      (by simp only [Iso.symm_hom, Iso.symm_inv]; monoidal) (by rw [hε', Iso.inv_hom_id])
      (zero_of_iso (λ_ f) h₁f) hP.orthU hP.orthV hP.orthU hV (fun b => hP.oo b d) (fun b => hP.eo a b) e k
      (hP.ee a e) (hP.oo k d)
  have P3 : ∀ (a : Fin m) (e : Fin m') (k : Fin m) (d : Fin m'),
      ∑ l, M (.inl a) (.inr e) (.inr l) * star (M (.inl k) (.inr d) (.inr l)) =
      ∑ b, M (.inl a) (.inl b) (.inl k) * star (M (.inl b) (.inr d) (.inr e)) := fun a e k d =>
    hP.frob_coeff_even h₁f hf₁ hcf hf1 (U a) (V d) (hU a) (hV d) (λ_ f).inv (λ_ f).inv (λ_ f).symm
      (hlu _) (λ_ (𝟙_ K)).symm
      (by simp only [Iso.symm_hom, Iso.symm_inv]; monoidal) (by rw [hlu, Iso.inv_hom_id])
      (zero_of_iso ε hf₁) hP.orthV hP.orthU hP.orthV hU (fun b => hP.eo b d) (fun b => hP.ee a b) e k
      (hP.eo a e) (hP.eo k d)
  have P4 : ∀ (a : Fin m) (e k : Fin m') (d : Fin m),
      ∑ l, M (.inl a) (.inr e) (.inr l) * star (M (.inr k) (.inl d) (.inr l)) =
      ∑ b, M (.inl a) (.inr b) (.inr k) * star (M (.inr b) (.inl d) (.inr e)) := fun a e k d =>
    hP.frob_coeff_odd h₁f hf₁ hcf hf1 (U a) (U d) (hU a) (hU d) (λ_ f).inv (ρ_ f).inv (ρ_ f).symm
      (hru _) (λ_ f).symm
      (by simp only [Iso.symm_hom, Iso.symm_inv]; monoidal) (by rw [hru, Iso.inv_hom_id])
      (zero_of_iso (λ_ (𝟙_ K)) hf₁) hP.orthV hP.orthV hP.orthV hV (fun b => hP.oe b d) (fun b => hP.eo a b) e k
      (hP.eo a e) (hP.oe k d)
  have P5 : ∀ (a : Fin m') (e : Fin m) (k : Fin m') (d : Fin m),
      ∑ l, M (.inr a) (.inl e) (.inr l) * star (M (.inr k) (.inl d) (.inr l)) =
      ∑ b, M (.inr a) (.inl b) (.inr k) * star (M (.inl b) (.inl d) (.inl e)) := fun a e k d =>
    hP.frob_coeff_even h₁f hf₁ hcf hf1 (V a) (U d) (hV a) (hU d) (ρ_ f).inv (ρ_ f).inv (λ_ (𝟙_ K)).symm
      (hlu _) (ρ_ f).symm
      (by simp only [Iso.symm_hom, Iso.symm_inv]; monoidal) (by rw [hru, Iso.inv_hom_id])
      (zero_of_iso (ρ_ f) h₁f) hP.orthU hP.orthV hP.orthV hV (fun b => hP.ee b d) (fun b => hP.oe a b) e k
      (hP.oe a e) (hP.oe k d)
  have P6 : ∀ (a : Fin m') (e k : Fin m) (d : Fin m'),
      ∑ l, M (.inr a) (.inl e) (.inr l) * star (M (.inl k) (.inr d) (.inr l)) =
      ∑ b, M (.inr a) (.inr b) (.inl k) * star (M (.inr b) (.inr d) (.inl e)) := fun a e k d =>
    hP.frob_coeff_odd h₁f hf₁ hcf hf1 (V a) (V d) (hV a) (hV d) (ρ_ f).inv (λ_ f).inv ε.symm hε' ε.symm
      (by
          simp only [Iso.symm_hom, Iso.symm_inv]
          rw [← Category.assoc (ρ_ f).inv, ← hεc]
          simp)
        (by rw [hlu, Iso.inv_hom_id])
      (zero_of_iso (λ_ f) h₁f) hP.orthU hP.orthU hP.orthV hU (fun b => hP.oo b d) (fun b => hP.oo a b) e k
      (hP.oe a e) (hP.eo k d)
  have P7 : ∀ (a e : Fin m') (k d : Fin m),
      ∑ l, M (.inr a) (.inr e) (.inl l) * star (M (.inl k) (.inl d) (.inl l)) =
      ∑ b, M (.inr a) (.inr b) (.inl k) * star (M (.inr b) (.inl d) (.inr e)) := fun a e k d =>
    hP.frob_coeff_odd h₁f hf₁ hcf h1 (V a) (U d) (hV a) (hU d) ε.inv (λ_ (𝟙_ K)).inv (ρ_ f).symm
      (hru _) ε.symm
      (by
          simp only [Iso.symm_hom, Iso.symm_inv]
          have c : (f ◁ (ρ_ f).inv) ≫ (α_ f f (𝟙_ K)).inv ≫ (ε.hom ▷ 𝟙_ K) = ε.hom ≫ (λ_ (𝟙_ K)).inv := by
            monoidal
          rw [c, Iso.inv_hom_id_assoc])
        (by rw [hlu, Iso.inv_hom_id])
      (zero_of_iso (λ_ (𝟙_ K)) hf₁) hP.orthV hP.orthU hP.orthU hU (fun b => hP.oe b d) (fun b => hP.oo a b) e k
      (hP.oo a e) (hP.ee k d)
  have P8 : ∀ a e k d : Fin m', ∑ l, M (.inr a) (.inr e) (.inl l) * star (M (.inr k) (.inr d) (.inl l)) =
      ∑ b, M (.inr a) (.inl b) (.inr k) * star (M (.inl b) (.inr d) (.inr e)) := fun a e k d =>
    hP.frob_coeff_even h₁f hf₁ hcf h1 (V a) (V d) (hV a) (hV d) ε.inv ε.inv (λ_ f).symm
      (hlu _) (ρ_ f).symm
      (by simp only [Iso.symm_hom, Iso.symm_inv]; monoidal) (by rw [hε', Iso.inv_hom_id])
      (zero_of_iso ε hf₁) hP.orthV hP.orthV hP.orthU hV (fun b => hP.eo b d) (fun b => hP.oe a b) e k
      (hP.oo a e) (hP.oo k d)
  rw [hP.shapeM]
  rcases a with a | a <;> rcases e with e | e <;> rcases k with k | k <;> rcases d with d | d <;>
    simp only [Fintype.sum_sum_type, GeneratedReading.frameM, zero_mul, mul_zero, star_zero, Finset.sum_const_zero,
      add_zero, zero_add] <;>
    first
      | exact P1 a e k d
      | exact P2 a e k d
      | exact P3 a e k d
      | exact P4 a e k d
      | exact P5 a e k d
      | exact P6 a e k d
      | exact P7 a e k d
      | exact P8 a e k d

include h1 hf1 h₁f hf₁ hεc in
/-- **The associativity law in coordinates** at every pattern of parities. -/
theorem coord_assoc_all (hassoc : (μ ▷ W) ≫ μ = (α_ W W W).hom ≫ (W ◁ μ) ≫ μ) (a b c k : Fin m ⊕ Fin m') :
    ∑ t, M a b t * M t c k = ∑ t, M b c t * M a t k := by
  have A1 := assoc_eee (dK := dK) h1 hP.orthU hassoc hP.ee
  have A2 := assoc_eeo (dK := dK) hf1 hP.orthV hassoc hP.ee hP.eo
  have A3 := assoc_eoe (dK := dK) hf1 hP.orthV hassoc hP.eo hP.oe
  have A4 := assoc_eoo (dK := dK) h1 hP.orthU hassoc hP.ee hP.eo hP.oo
  have A5 := assoc_oee (dK := dK) hf1 hP.orthV hassoc hP.ee hP.oe
  have A6 := assoc_oeo (dK := dK) h1 hP.orthU hassoc hP.eo hP.oe hP.oo
  have A7 := assoc_ooe (dK := dK) h1 hP.orthU hassoc hP.ee hP.oe hP.oo
  have A8 := assoc_ooo (dK := dK) hf1 hP.orthV hassoc hεc hP.eo hP.oe hP.oo
  rw [hP.shapeM]
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> rcases k with k | k <;>
    simp only [Fintype.sum_sum_type, GeneratedReading.frameM, zero_mul, mul_zero, Finset.sum_const_zero,
      add_zero, zero_add] <;>
    first
      | exact A1 a b c k
      | exact A2 a b c k
      | exact A3 a b c k
      | exact A4 a b c k
      | exact A5 a b c k
      | exact A6 a b c k
      | exact A7 a b c k
      | exact A8 a b c k

include h1 hf1 h₁f hf₁ hε in
/-- **The special law in coordinates** at every pair of parities. -/
theorem coord_special_all {c : ℂ} (hco : c • (dK.adjoint ((Pr ⊗ₘ Pr) ≫ μ) ≫ ((Pr ⊗ₘ Pr) ≫ μ)) = Pr)
    (k k' : Fin m ⊕ Fin m') : c * ∑ i, ∑ j, M i j k * star (M i j k') = if k = k' then 1 else 0 := by
  have S1 := hP.coord_special_even h1 h₁f hf₁ hε hco
  have S2 := hP.coord_special_odd hf1 h₁f hf₁ hε hco
  rw [hP.shapeM]
  rcases k with k | k <;> rcases k' with k' | k' <;>
    simp only [Fintype.sum_sum_type, GeneratedReading.frameM, zero_mul, mul_zero, star_zero, Finset.sum_const_zero,
      add_zero, zero_add, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false]
  · exact S1 k k'
  · simpa only [add_comm] using S2 k k'

include h1 hf1 in
/-- **The unit laws in coordinates.** -/
theorem coord_unit_all (hunitL : (η ▷ W) ≫ μ = (λ_ W).hom) (hunitR : (W ◁ η) ≫ μ = (ρ_ W).hom)
    (j k : Fin m ⊕ Fin m') :
    (∑ i, e i * M i j k = if j = k then 1 else 0) ∧ (∑ i, e i * M j i k = if j = k then 1 else 0) := by
  have L1 := coord_unitL (dK := dK) h1 hP.orthU hunitL hP.unit hP.ee
  have L2 := coord_unitL (dK := dK) hf1 hP.orthV hunitL hP.unit hP.eo
  have R1 := coord_unitR (dK := dK) h1 hP.orthU hunitR hP.unit
    (fun j i => by rw [← unitors_inv_equal]; exact hP.ee j i)
  have R2 := coord_unitR (dK := dK) hf1 hP.orthV hunitR hP.unit hP.oe
  rw [hP.shapeM, hP.shapeE]
  rcases j with j | j <;> rcases k with k | k <;>
    simp only [Fintype.sum_sum_type, GeneratedReading.frameM, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
      mul_zero, Finset.sum_const_zero, add_zero, zero_add, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false,
      and_self]
  · exact ⟨L1 j k, R1 j k⟩
  · exact ⟨L2 j k, R2 j k⟩

end Laws

/-! ## The special dagger Frobenius matrix algebra of the coordinates -/

omit hP in
/-- A sum over `Fin n` along an equivalence with `Fin m ⊕ Fin m'`. -/
theorem sum_fin_equiv {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) (g : Fin n → ℂ) : ∑ x, g x = ∑ i, g (eqv i) :=
  (Equiv.sum_comp eqv g).symm

omit hP in
/-- Entry `(k, j)` of `m * insertLeftUnit η` is `∑ i, m k (i, j) * η i ()`. -/
theorem entry_leftUnit {X : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ) (η : Matrix X Unit ℂ)
    (k j : X) : (m * insertLeftUnit η) k j = ∑ i, m k (i, j) * η i () := by
  simp [Matrix.mul_apply, insertLeftUnit, Matrix.one_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]

omit hP in
/-- Entry `(k, j)` of `m * insertRightUnit η` is `∑ i, m k (j, i) * η i ()`. -/
theorem entry_rightUnit {X : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ) (η : Matrix X Unit ℂ)
    (k j : X) : (m * insertRightUnit η) k j = ∑ i, m k (j, i) * η i () := by
  simp [Matrix.mul_apply, insertRightUnit, Matrix.one_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]

omit hP in
/-- The entries of the left-bracketed product of a multiplication matrix. -/
theorem entry_assocL {X : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ) (k a b c : X) :
    (m * multiplyFirstPair m) k (a, b, c) = ∑ p, m k (p, c) * m p (a, b) := by
  simp [Matrix.mul_apply, multiplyFirstPair, Matrix.one_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]

omit hP in
/-- The entries of the right-bracketed product of a multiplication matrix. -/
theorem entry_assocR {X : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ) (k a b c : X) :
    (m * ((1 : Matrix X X ℂ) ⊗ₖ m)) k (a, b, c) = ∑ q, m k (a, q) * m q (b, c) := by
  simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]

omit hP in
/-- The entries of a multiplication matrix times its adjoint are the sums of the products of the
    entries. -/
theorem entry_special {X : Type} [Fintype X] (m : Matrix X (X × X) ℂ) (k k' : X) :
    (m * mᴴ) k k' = ∑ i, ∑ j, m k (i, j) * star (m k' (i, j)) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type]

omit hP in
/-- The entries of the adjoint of a multiplication matrix times the matrix are the sums of the
    products of the entries. -/
theorem entry_frobL {X : Type} [Fintype X] (m : Matrix X (X × X) ℂ) (p q : X × X) :
    (mᴴ * m) p q = ∑ k, star (m k p) * m k q := by
  simp [Matrix.mul_apply]

omit hP in
/-- The entries of the right Frobenius composite of a multiplication matrix. -/
theorem entry_frobR {X : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ) (p1 p2 q1 q2 : X) :
    (multiplyFirstPair m * ((1 : Matrix X X ℂ) ⊗ₖ m)ᴴ) (p1, p2) (q1, q2) =
      ∑ y, m p1 (q1, y) * star (m q2 (y, p2)) := by
  simp [Matrix.mul_apply, multiplyFirstPair, Matrix.one_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]

section Matrix

variable (h1 : 𝟙 (𝟙_ K) ≠ 0) (hf1 : 𝟙 f ≠ 0) (h₁f : ∀ g : 𝟙_ K ⟶ f, g = 0) (hf₁ : ∀ g : f ⟶ 𝟙_ K, g = 0)
  (hε : dK.adjoint ε.hom = ε.inv)
  (hεc : (λ_ f).inv ≫ (ε.inv ▷ f) ≫ (α_ f f f).hom = (ρ_ f).inv ≫ (f ◁ ε.inv))
  (hassoc : (μ ▷ W) ≫ μ = (α_ W W W).hom ≫ (W ◁ μ) ≫ μ)
  (hunitL : (η ▷ W) ≫ μ = (λ_ W).hom) (hunitR : (W ◁ η) ≫ μ = (ρ_ W).hom)
  (hfrob : (W ◁ dK.adjoint μ) ≫ (α_ W W W).inv ≫ (μ ▷ W) = μ ≫ dK.adjoint μ)
  (hgr : (Pr ▷ W) ≫ μ ≫ Pr = (Pr ⊗ₘ Pr) ≫ μ)

include h1 hf1 h₁f hf₁ hε hεc hassoc hunitL hunitR hfrob hgr in
/-- **The coordinates of the points form a special dagger Frobenius matrix algebra** (Section 17): for
an associative, unital and Frobenius product graded by `Pr` with `|s|² ((Pr ⊗ Pr) μ)^* (Pr ⊗ Pr) μ = Pr`, the
coefficients `s M` and `s⁻¹ e`, numbered by `Fin n`. -/
theorem specialDaggerFrobeniusMatrix {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ} (hs : s ≠ 0)
    (hco : (s * star s) • (dK.adjoint ((Pr ⊗ₘ Pr) ≫ μ) ≫ ((Pr ⊗ₘ Pr) ≫ μ)) = Pr) :
    SpecialDaggerFrobeniusMatrix (Matrix.of fun k ij => s * M (eqv.symm ij.1) (eqv.symm ij.2) (eqv.symm k))
      (colOf fun k => s⁻¹ * e (eqv.symm k)) 1 := by
  have hδ : ∀ a b : Fin n, (if eqv.symm a = eqv.symm b then (1 : ℂ) else 0) = (1 : Matrix (Fin n) (Fin n) ℂ) a b :=
    fun a b => by simp only [Matrix.one_apply, eqv.symm.injective.eq_iff]
  have hsu : ∀ x y : ℂ, s * x * (s⁻¹ * y) = y * x := fun x y => by field_simp
  have hU := hP.coord_unit_all h1 hf1 hunitL hunitR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext k j
    rw [entry_leftUnit, Matrix.one_apply]
    simp only [Matrix.of_apply, colOf]
    rw [sum_fin_equiv eqv]
    simp only [Equiv.symm_apply_apply, hsu]
    rw [(hU (eqv.symm j) (eqv.symm k)).1]
    exact if_congr (eqv.symm.injective.eq_iff.trans eq_comm) rfl rfl
  · ext k j
    rw [entry_rightUnit, Matrix.one_apply]
    simp only [Matrix.of_apply, colOf]
    rw [sum_fin_equiv eqv]
    simp only [Equiv.symm_apply_apply, hsu]
    rw [(hU (eqv.symm j) (eqv.symm k)).2]
    exact if_congr (eqv.symm.injective.eq_iff.trans eq_comm) rfl rfl
  · ext k ⟨a, b, c⟩
    rw [entry_assocL, entry_assocR]
    simp only [Matrix.of_apply]
    rw [sum_fin_equiv eqv, sum_fin_equiv eqv]
    simp only [Equiv.symm_apply_apply]
    have h := hP.coord_assoc_all h1 hf1 h₁f hf₁ hεc hassoc (eqv.symm a) (eqv.symm b) (eqv.symm c) (eqv.symm k)
    calc ∑ i, s * M i (eqv.symm c) (eqv.symm k) * (s * M (eqv.symm a) (eqv.symm b) i)
        = s * s * ∑ t, M (eqv.symm a) (eqv.symm b) t * M t (eqv.symm c) (eqv.symm k) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = s * s * ∑ t, M (eqv.symm b) (eqv.symm c) t * M (eqv.symm a) t (eqv.symm k) := by rw [h]
      _ = ∑ i, s * M (eqv.symm a) i (eqv.symm k) * (s * M (eqv.symm b) (eqv.symm c) i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  · ext k k'
    rw [entry_special, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [sum_fin_equiv eqv]
    simp only [sum_fin_equiv eqv, Equiv.symm_apply_apply]
    rw [show (if k = k' then (1 : ℂ) else 0) = if eqv.symm k = eqv.symm k' then 1 else 0 from
      if_congr eqv.symm.injective.eq_iff.symm rfl rfl, ← hP.coord_special_all h1 hf1 h₁f hf₁ hε hco, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul']
    ring
  · ext ⟨k, d⟩ ⟨a, e'⟩
    rw [entry_frobL, entry_frobR]
    simp only [Matrix.of_apply]
    rw [sum_fin_equiv eqv, sum_fin_equiv eqv]
    simp only [Equiv.symm_apply_apply]
    have h := hP.coord_frobenius_all h1 hf1 h₁f hf₁ hε hεc hfrob hgr (eqv.symm a) (eqv.symm e') (eqv.symm k)
      (eqv.symm d)
    calc ∑ i, star (s * M (eqv.symm k) (eqv.symm d) i) * (s * M (eqv.symm a) (eqv.symm e') i)
        = s * star s * ∑ l, M (eqv.symm a) (eqv.symm e') l * star (M (eqv.symm k) (eqv.symm d) l) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [star_mul']; ring
      _ = s * star s * ∑ b, M (eqv.symm a) b (eqv.symm k) * star (M b (eqv.symm d) (eqv.symm e')) := by rw [h]
      _ = ∑ i, s * M (eqv.symm a) i (eqv.symm k) * star (s * M i (eqv.symm d) (eqv.symm e')) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [star_mul']; ring

/-- **The coordinates respect the parity**: `γ M = M (γ ⊗ γ)` for the sign `γ` of the parity. -/
theorem parity_mul {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) (s : ℂ) :
    Matrix.diagonal (fun k => SymPlGH.Algebra.Super.sgn (Sum.elim 0 1 (eqv.symm k))) *
        Matrix.of (fun k ij => s * M (eqv.symm ij.1) (eqv.symm ij.2) (eqv.symm k)) =
      Matrix.of (fun k (ij : Fin n × Fin n) => s * M (eqv.symm ij.1) (eqv.symm ij.2) (eqv.symm k)) *
        (Matrix.diagonal (fun k => SymPlGH.Algebra.Super.sgn (Sum.elim 0 1 (eqv.symm k))) ⊗ₖ
          Matrix.diagonal (fun k => SymPlGH.Algebra.Super.sgn (Sum.elim 0 1 (eqv.symm k)))) := by
  ext k ⟨a, b⟩
  rw [Matrix.diagonal_kronecker_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.of_apply]
  generalize eqv.symm k = k'
  generalize eqv.symm a = a'
  generalize eqv.symm b = b'
  rw [hP.shapeM]
  rcases a' with a' | a' <;> rcases b' with b' | b' <;> rcases k' with k' | k' <;>
    simp [GeneratedReading.frameM, SymPlGH.Algebra.Super.sgn]

/-- **The unit coordinates are even.** -/
theorem parity_unit {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) (s : ℂ) :
    Matrix.diagonal (fun k => SymPlGH.Algebra.Super.sgn (Sum.elim 0 1 (eqv.symm k))) *ᵥ
        (fun k => s⁻¹ * e (eqv.symm k)) = fun k => s⁻¹ * e (eqv.symm k) := by
  funext k
  rw [Matrix.mulVec_diagonal]
  generalize eqv.symm k = k'
  rw [hP.shapeE]
  rcases k' with k' | k' <;> simp [SymPlGH.Algebra.Super.sgn]

end Matrix

end SuperPoints

end SymPlGH.Evaluation.Symmetric
