module

public import SymPlGH.Evaluation.Symmetric.FermionNeutralSplit
public import SymPlGH.Decision.Spaces.Graded.Presented

/-!
# The special, unit and associativity laws of the neutral object in the coordinates of its points

See Lemma 17.16: on N use the normalized product sqrt(r) mu and unit eta/sqrt(r); the restricted
products m_(g,h) = sqrt(r) mu_(g,h) are coisometries.

Let `N` be resolved isometrically by even points `u : 1 → N` and odd points `v : f_K → N`, with a unitary square
`ε : f_K ⊗ f_K ≅ 1`. The products of two points, read on the unit or on `f_K`, are the pair points of `N ⊗ N`
(`pairEE`, `pairOO`, `pairEO`, `pairOE`), which resolve the identity of `N ⊗ N` (`pair_total`). So when a product
`m_K` of `N` is special (`m_K† m_K = 1`) and the products of the points are combinations of the points with the
coefficients `M`, the coefficients satisfy the special law of the coordinate algebra, on the even and on the odd
coordinates (`coord_special_even`, `coord_special_odd`). A unital product gives the unit laws in coordinates
(`coord_unitL`, `coord_unitR`), and an associative one the associativity of the coefficients at every pattern of
parities (`assoc_coeff`, `assoc_eee` … `assoc_ooo`), the pattern of three odd points through the law
`ε ⊗ 1 = 1 ⊗ ε` of the square Lemma 17.16.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

universe u v

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K] [MonoidalPreadditive K]
  [MonoidalLinear ℂ K] {dK : MonoidalDagger K} {fK N : K}
  {m m' : ℕ} (u : Fin m → (𝟙_ K ⟶ N)) (v : Fin m' → (fK ⟶ N)) (εK : fK ⊗ fK ≅ 𝟙_ K)

/-- The product of two even points, on the unit. -/
def pairEE (i j : Fin m) : 𝟙_ K ⟶ N ⊗ N := (λ_ (𝟙_ K)).inv ≫ (u i ⊗ₘ u j)

/-- The product of two odd points, on the unit through the square. -/
def pairOO (i j : Fin m') : 𝟙_ K ⟶ N ⊗ N := εK.inv ≫ (v i ⊗ₘ v j)

/-- The product of an even and an odd point, on `f_K`. -/
def pairEO (i : Fin m) (j : Fin m') : fK ⟶ N ⊗ N := (λ_ fK).inv ≫ (u i ⊗ₘ v j)

/-- The product of an odd and an even point, on `f_K`. -/
def pairOE (i : Fin m') (j : Fin m) : fK ⟶ N ⊗ N := (ρ_ fK).inv ≫ (v i ⊗ₘ u j)

variable {u v εK}

include dK in
/-- **The pair points resolve the identity of `N ⊗ N`** when the even and odd points resolve that of `N` and the
square is unitary. -/
theorem pair_total (htot : ∑ i, dK.adjoint (u i) ≫ u i + ∑ j, dK.adjoint (v j) ≫ v j = 𝟙 N)
    (hεK : dK.adjoint εK.hom = εK.inv) :
    (∑ i, ∑ j, dK.adjoint (pairEE u i j) ≫ pairEE u i j) + (∑ i, ∑ j, dK.adjoint (pairOO v εK i j) ≫ pairOO v εK i j) +
      ((∑ i, ∑ j, dK.adjoint (pairEO u v i j) ≫ pairEO u v i j) +
        (∑ i, ∑ j, dK.adjoint (pairOE u v i j) ≫ pairOE u v i j)) = 𝟙 (N ⊗ N) := by
  have hεK' : dK.adjoint εK.inv = εK.hom := by
    rw [← hεK]
    exact dK.adjoint_adjoint _
  have hlam : ∀ X : K, dK.adjoint (λ_ X).inv = (λ_ X).hom := fun X => by
    rw [← dK.adjoint_leftUnitor]
    exact dK.adjoint_adjoint _
  have hrho : ∀ X : K, dK.adjoint (ρ_ X).inv = (ρ_ X).hom := fun X => by
    rw [← dK.adjoint_rightUnitor]
    exact dK.adjoint_adjoint _
  have key : ∀ {X Y : K} (s : X ⟶ Y) (a : Y ⟶ N ⊗ N) (hs : dK.adjoint s ≫ s = 𝟙 Y) (b : X ⟶ N ⊗ N),
      b = s ≫ a → dK.adjoint b ≫ b = dK.adjoint a ≫ a := fun s a hs b hb => by
    rw [hb, dK.adjoint_comp, Category.assoc, ← Category.assoc (dK.adjoint s), hs, Category.id_comp]
  have hEE : ∀ i j, dK.adjoint (pairEE u i j) ≫ pairEE u i j =
      (dK.adjoint (u i) ≫ u i) ⊗ₘ (dK.adjoint (u j) ≫ u j) := fun i j => by
    rw [key (λ_ (𝟙_ K)).inv (u i ⊗ₘ u j) (by rw [hlam, Iso.hom_inv_id]) (pairEE u i j) rfl,
      SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, tensorHom_comp_tensorHom]
  have hOO : ∀ i j, dK.adjoint (pairOO v εK i j) ≫ pairOO v εK i j =
      (dK.adjoint (v i) ≫ v i) ⊗ₘ (dK.adjoint (v j) ≫ v j) := fun i j => by
    rw [key εK.inv (v i ⊗ₘ v j) (by rw [hεK', Iso.hom_inv_id]) (pairOO v εK i j) rfl,
      SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, tensorHom_comp_tensorHom]
  have hEO : ∀ i j, dK.adjoint (pairEO u v i j) ≫ pairEO u v i j =
      (dK.adjoint (u i) ≫ u i) ⊗ₘ (dK.adjoint (v j) ≫ v j) := fun i j => by
    rw [key (λ_ fK).inv (u i ⊗ₘ v j) (by rw [hlam, Iso.hom_inv_id]) (pairEO u v i j) rfl,
      SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, tensorHom_comp_tensorHom]
  have hOE : ∀ i j, dK.adjoint (pairOE u v i j) ≫ pairOE u v i j =
      (dK.adjoint (v i) ≫ v i) ⊗ₘ (dK.adjoint (u j) ≫ u j) := fun i j => by
    rw [key (ρ_ fK).inv (v i ⊗ₘ u j) (by rw [hrho, Iso.hom_inv_id]) (pairOE u v i j) rfl,
      SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, tensorHom_comp_tensorHom]
  simp only [hEE, hOO, hEO, hOE]
  rw [← id_tensorHom_id, ← htot, MonoidalPreadditive.add_tensor, MonoidalPreadditive.tensor_add,
    MonoidalPreadditive.tensor_add, sum_tensor, sum_tensor, sum_tensor, sum_tensor]
  simp only [tensor_sum]
  abel

section Coefficients

variable {mK : N ⊗ N ⟶ N}

/-- Pairing with an orthonormal family of points reads the coefficients. -/
theorem comp_adjoint_point_coeff {S : K} {n : ℕ} {x : Fin n → (S ⟶ N)}
    (hx : ∀ i i', x i' ≫ dK.adjoint (x i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    {p : S ⟶ N ⊗ N} {c : Fin n → ℂ} (hp : p ≫ mK = ∑ l, c l • x l) (k : Fin n) :
    p ≫ mK ≫ dK.adjoint (x k) = c k • 𝟙 _ := by
  rw [← Category.assoc, hp, Preadditive.sum_comp]
  simp only [Linear.smul_comp, hx, smul_smul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single k (fun l _ hl => by rw [ite_eq_right (Ne.symm hl), zero_smul])
    (fun h => absurd (Finset.mem_univ k) h), ite_eq_left rfl]

/-- The dagger of `c` times the identity is `star c` times the identity. -/
theorem dagger_smul_id (c : ℂ) (X : K) : dK.adjoint (c • 𝟙 X) = star c • 𝟙 X := by
  rw [map_smulₛₗ, dK.adjoint_id, starRingEnd_apply]

/-- The term of a pair point in the special law, at points of the source of the pair point. -/
theorem special_term {S : K} {n : ℕ} {x : Fin n → (S ⟶ N)}
    (hx : ∀ i i', x i' ≫ dK.adjoint (x i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    {p : S ⟶ N ⊗ N} {c : Fin n → ℂ} (hp : p ≫ mK = ∑ l, c l • x l) (k k' : Fin n) :
    x k' ≫ dK.adjoint mK ≫ dK.adjoint p ≫ p ≫ mK ≫ dK.adjoint (x k) = (c k * star (c k')) • 𝟙 _ := by
  have h1 : x k' ≫ dK.adjoint mK ≫ dK.adjoint p = star (c k') • 𝟙 _ := by
    rw [← dK.adjoint_adjoint (x k'), ← dK.adjoint_comp, ← dK.adjoint_comp, Category.assoc,
      comp_adjoint_point_coeff hx hp k', dagger_smul_id]
  rw [← Category.assoc, ← Category.assoc, Category.assoc (x k'), h1, comp_adjoint_point_coeff hx hp k,
    Linear.smul_comp, Category.id_comp, smul_smul, mul_comm]

/-- A term of a pair point between different sources vanishes. -/
theorem special_term_zero {S T : K} (hz : ∀ g : S ⟶ T, g = 0) (a : T ⟶ N) (b : T ⟶ N) (p : S ⟶ N ⊗ N) :
    a ≫ dK.adjoint mK ≫ dK.adjoint p ≫ p ≫ mK ≫ dK.adjoint b = 0 := by
  rw [hz (p ≫ mK ≫ dK.adjoint b), Limits.comp_zero, Limits.comp_zero, Limits.comp_zero]

include dK in
/-- **The special law at the even coordinates** (Section 17): when `m_K† m_K = 1`, the coefficients of the products
of two even and of two odd points on the even points satisfy `Σ M(i, j, k) conj M(i, j, k') = δ_(k k')`. -/
theorem coord_special_even (h1 : 𝟙 (𝟙_ K) ≠ 0)
    (htot : ∑ i, dK.adjoint (u i) ≫ u i + ∑ j, dK.adjoint (v j) ≫ v j = 𝟙 N)
    (hεK : dK.adjoint εK.hom = εK.inv)
    (hu : ∀ i i', u i' ≫ dK.adjoint (u i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hf₁ : ∀ g : fK ⟶ 𝟙_ K, g = 0) {Mee : Fin m → Fin m → Fin m → ℂ} {Moo : Fin m' → Fin m' → Fin m → ℂ}
    (hee : ∀ i j, pairEE u i j ≫ mK = ∑ k, Mee i j k • u k)
    (hoo : ∀ i j, pairOO v εK i j ≫ mK = ∑ k, Moo i j k • u k)
    (hsp : dK.adjoint mK ≫ mK = 𝟙 N) (k k' : Fin m) :
    ∑ i, ∑ j, Mee i j k * star (Mee i j k') + ∑ i, ∑ j, Moo i j k * star (Moo i j k') =
      if k = k' then 1 else 0 := by
  have hA : u k' ≫ dK.adjoint mK ≫ mK ≫ dK.adjoint (u k) = (if k = k' then (1 : ℂ) else 0) • 𝟙 _ := by
    rw [← Category.assoc (dK.adjoint mK), hsp, Category.id_comp, hu]
  rw [← Category.id_comp (mK ≫ dK.adjoint (u k)), ← pair_total (dK := dK) htot hεK] at hA
  simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp, Preadditive.comp_sum,
    Category.assoc, special_term hu (hee _ _), special_term hu (hoo _ _), special_term_zero hf₁, Finset.sum_const_zero,
    add_zero] at hA
  simp only [← Finset.sum_smul, ← add_smul] at hA
  exact smul_left_injective ℂ h1 hA

include dK in
/-- **The special law at the odd coordinates** (Section 17). -/
theorem coord_special_odd (hf1 : 𝟙 fK ≠ 0)
    (htot : ∑ i, dK.adjoint (u i) ≫ u i + ∑ j, dK.adjoint (v j) ≫ v j = 𝟙 N)
    (hεK : dK.adjoint εK.hom = εK.inv)
    (hv : ∀ j j', v j' ≫ dK.adjoint (v j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 _)
    (h₁f : ∀ g : 𝟙_ K ⟶ fK, g = 0) {Meo : Fin m → Fin m' → Fin m' → ℂ} {Moe : Fin m' → Fin m → Fin m' → ℂ}
    (heo : ∀ i j, pairEO u v i j ≫ mK = ∑ k, Meo i j k • v k)
    (hoe : ∀ i j, pairOE u v i j ≫ mK = ∑ k, Moe i j k • v k)
    (hsp : dK.adjoint mK ≫ mK = 𝟙 N) (k k' : Fin m') :
    ∑ i, ∑ j, Meo i j k * star (Meo i j k') + ∑ i, ∑ j, Moe i j k * star (Moe i j k') =
      if k = k' then 1 else 0 := by
  have hA : v k' ≫ dK.adjoint mK ≫ mK ≫ dK.adjoint (v k) = (if k = k' then (1 : ℂ) else 0) • 𝟙 _ := by
    rw [← Category.assoc (dK.adjoint mK), hsp, Category.id_comp, hv]
  rw [← Category.id_comp (mK ≫ dK.adjoint (v k)), ← pair_total (dK := dK) htot hεK] at hA
  simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp, Preadditive.comp_sum,
    Category.assoc, special_term hv (heo _ _), special_term hv (hoe _ _), special_term_zero h₁f, Finset.sum_const_zero,
    zero_add] at hA
  simp only [← Finset.sum_smul, ← add_smul] at hA
  exact smul_left_injective ℂ hf1 hA

/-! ## The unit laws -/

/-- The coefficients of a point in orthonormal points are the Kronecker coefficients. -/
theorem coeff_eq_of_sum {S : K} {n : ℕ} {x : Fin n → (S ⟶ N)} (h1 : 𝟙 S ≠ 0)
    (hx : ∀ i i', x i' ≫ dK.adjoint (x i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _) {c : Fin n → ℂ} {j : Fin n}
    (h : ∑ l, c l • x l = x j) (k : Fin n) : c k = if j = k then 1 else 0 := by
  have e0 : (∑ l, c l • x l) ≫ dK.adjoint (x k) = x j ≫ dK.adjoint (x k) := by rw [h]
  simp only [Preadditive.sum_comp, Linear.smul_comp, hx, smul_smul, mul_ite, mul_one, mul_zero] at e0
  rw [Finset.sum_eq_single k (fun l _ hl => by rw [ite_eq_right (Ne.symm hl), zero_smul])
    (fun h => absurd (Finset.mem_univ k) h), ite_eq_left rfl] at e0
  refine smul_left_injective ℂ h1 (e0.trans ?_)
  change (if k = j then (1 : ℂ) else 0) • 𝟙 S = (if j = k then (1 : ℂ) else 0) • 𝟙 S
  simp only [eq_comm]

variable {ηK : 𝟙_ K ⟶ N}

/-- Under the left unit law, multiplying a point on the left by the unit gives the point. -/
theorem left_unit_point (hηL : (ηK ▷ N) ≫ mK = (λ_ N).hom) {S : K} (x : S ⟶ N) :
    (λ_ S).inv ≫ (ηK ⊗ₘ x) ≫ mK = x := by
  rw [MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]
  rw [← Category.assoc ((λ_ S).inv), ← leftUnitor_inv_naturality, Category.assoc, hηL, Iso.inv_hom_id,
    Category.comp_id]

/-- Under the right unit law, multiplying a point on the right by the unit gives the point. -/
theorem right_unit_point (hηR : (N ◁ ηK) ≫ mK = (ρ_ N).hom) {S : K} (x : S ⟶ N) :
    (ρ_ S).inv ≫ (x ⊗ₘ ηK) ≫ mK = x := by
  rw [MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]
  rw [← Category.assoc ((ρ_ S).inv), ← rightUnitor_inv_naturality, Category.assoc, hηR, Iso.inv_hom_id,
    Category.comp_id]

/-- The tensor product of a linear combination with a fixed arrow is the linear combination of the
    tensor products. -/
theorem tensor_sum_smul_left {S T : K} {n : ℕ} (c : Fin n → ℂ) (a : Fin n → (S ⟶ N)) (b : T ⟶ N) :
    (∑ i, c i • a i) ⊗ₘ b = ∑ i, c i • (a i ⊗ₘ b) := by
  rw [sum_tensor]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    MonoidalCategory.tensorHom_def]

/-- The tensor product of a fixed arrow with a linear combination is the linear combination of the
    tensor products. -/
theorem tensor_sum_smul_right {S T : K} {n : ℕ} (c : Fin n → ℂ) (a : S ⟶ N) (b : Fin n → (T ⟶ N)) :
    a ⊗ₘ (∑ i, c i • b i) = ∑ i, c i • (a ⊗ₘ b i) := by
  rw [tensor_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
    MonoidalCategory.tensorHom_def]

include dK in
/-- **The left unit law in coordinates** (on even and on odd points): `Σ_i e_i M(i, j, k) = δ_(j k)`. -/
theorem coord_unitL {S : K} (h1 : 𝟙 S ≠ 0) {n : ℕ} {x : Fin n → (S ⟶ N)}
    (hx : ∀ i i', x i' ≫ dK.adjoint (x i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hηL : (ηK ▷ N) ≫ mK = (λ_ N).hom) {e : Fin m → ℂ} (he : ηK = ∑ i, e i • u i)
    {M : Fin m → Fin n → Fin n → ℂ} (hM : ∀ i j, (λ_ S).inv ≫ (u i ⊗ₘ x j) ≫ mK = ∑ k, M i j k • x k)
    (j k : Fin n) : ∑ i, e i * M i j k = if j = k then 1 else 0 := by
  have h := left_unit_point hηL (x j)
  rw [he, tensor_sum_smul_left] at h
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, hM,
    Finset.smul_sum, smul_smul] at h
  rw [Finset.sum_comm] at h
  simp only [← Finset.sum_smul] at h
  exact coeff_eq_of_sum h1 hx h k

include dK in
/-- **The right unit law in coordinates** (on even and on odd points): `Σ_i e_i M(j, i, k) = δ_(j k)`. -/
theorem coord_unitR {S : K} (h1 : 𝟙 S ≠ 0) {n : ℕ} {x : Fin n → (S ⟶ N)}
    (hx : ∀ i i', x i' ≫ dK.adjoint (x i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hηR : (N ◁ ηK) ≫ mK = (ρ_ N).hom) {e : Fin m → ℂ} (he : ηK = ∑ i, e i • u i)
    {M : Fin n → Fin m → Fin n → ℂ} (hM : ∀ j i, (ρ_ S).inv ≫ (x j ⊗ₘ u i) ≫ mK = ∑ k, M j i k • x k)
    (j k : Fin n) : ∑ i, e i * M j i k = if j = k then 1 else 0 := by
  have h := right_unit_point hηR (x j)
  rw [he, tensor_sum_smul_right] at h
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, hM,
    Finset.smul_sum, smul_smul] at h
  rw [Finset.sum_comm] at h
  simp only [← Finset.sum_smul] at h
  exact coeff_eq_of_sum h1 hx h k

/-! ## The associativity law -/

/-- A composite of right whiskerings of tensor arrows equals the tensor of the composites. -/
theorem whiskerRight_tensor_whiskerRight {A B C : K} (f : A ⟶ B) (g : B ⟶ N ⊗ N) (h : C ⟶ N)
    (k : N ⊗ N ⟶ N) : (f ▷ C) ≫ (g ⊗ₘ h) ≫ (k ▷ N) = (f ≫ g ≫ k) ⊗ₘ h := by
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
    Category.comp_id]

/-- A composite of left whiskerings of tensor arrows equals the tensor of the composites. -/
theorem whiskerLeft_tensor_whiskerLeft {A B C : K} (f : B ⟶ C) (g : C ⟶ N ⊗ N) (h : A ⟶ N)
    (k : N ⊗ N ⟶ N) : (A ◁ f) ≫ (h ⊗ₘ g) ≫ (N ◁ k) = h ⊗ₘ (f ≫ g ≫ k) := by
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
    Category.comp_id]

include dK in
/-- **The associativity law at three points**, in coefficients: when the two bracketings of the sources agree
through the associator, the products of the coefficients along the two bracketings give the same combination of the
target points. -/
theorem assoc_coeff (hassoc : (mK ▷ N) ≫ mK = (α_ N N N).hom ≫ (N ◁ mK) ≫ mK) {A B C D E S : K}
    (xa : A ⟶ N) (xb : B ⟶ N) (xc : C ⟶ N) (σ0 : D ⟶ A ⊗ B) (σ1 : S ⟶ D ⊗ C) (τ0 : E ⟶ B ⊗ C)
    (τ1 : S ⟶ A ⊗ E) (hστ : σ1 ≫ (σ0 ▷ C) ≫ (α_ A B C).hom = τ1 ≫ (A ◁ τ0)) {n n' n'' : ℕ}
    {y : Fin n → (D ⟶ N)} {y' : Fin n' → (E ⟶ N)} {z : Fin n'' → (S ⟶ N)} {c : Fin n → ℂ} {c' : Fin n' → ℂ}
    {e : Fin n → Fin n'' → ℂ} {e' : Fin n' → Fin n'' → ℂ}
    (hc : σ0 ≫ (xa ⊗ₘ xb) ≫ mK = ∑ k, c k • y k) (he : ∀ k, σ1 ≫ (y k ⊗ₘ xc) ≫ mK = ∑ l, e k l • z l)
    (hc' : τ0 ≫ (xb ⊗ₘ xc) ≫ mK = ∑ k, c' k • y' k) (he' : ∀ k, τ1 ≫ (xa ⊗ₘ y' k) ≫ mK = ∑ l, e' k l • z l) :
    ∑ l, (∑ k, c k * e k l) • z l = ∑ l, (∑ k, c' k * e' k l) • z l := by
  have hL : σ1 ≫ (σ0 ▷ C) ≫ ((xa ⊗ₘ xb) ⊗ₘ xc) ≫ (mK ▷ N) ≫ mK = ∑ l, (∑ k, c k * e k l) • z l := by
    rw [← Category.assoc ((xa ⊗ₘ xb) ⊗ₘ xc), ← Category.assoc (σ0 ▷ C),
      whiskerRight_tensor_whiskerRight, hc, tensor_sum_smul_left, Preadditive.sum_comp, Preadditive.comp_sum]
    simp only [Linear.smul_comp, Linear.comp_smul, he, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_smul]
  have hR : τ1 ≫ (A ◁ τ0) ≫ (xa ⊗ₘ (xb ⊗ₘ xc)) ≫ (N ◁ mK) ≫ mK = ∑ l, (∑ k, c' k * e' k l) • z l := by
    rw [← Category.assoc (xa ⊗ₘ (xb ⊗ₘ xc)), ← Category.assoc (A ◁ τ0),
      whiskerLeft_tensor_whiskerLeft, hc', tensor_sum_smul_right, Preadditive.sum_comp, Preadditive.comp_sum]
    simp only [Linear.smul_comp, Linear.comp_smul, he', Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_smul]
  rw [← hL, ← hR, hassoc, ← Category.assoc (τ1), ← hστ]
  simp only [Category.assoc]
  rw [← associator_naturality_assoc]

/-- Two combinations of orthonormal points are equal only with equal coefficients. -/
theorem coeffs_eq_of_sum {S : K} {n : ℕ} {z : Fin n → (S ⟶ N)} (h1 : 𝟙 S ≠ 0)
    (hz : ∀ i i', z i' ≫ dK.adjoint (z i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _) {a b : Fin n → ℂ}
    (h : ∑ l, a l • z l = ∑ l, b l • z l) (l : Fin n) : a l = b l := by
  have key : ∀ c : Fin n → ℂ, (∑ k, c k • z k) ≫ dK.adjoint (z l) = c l • 𝟙 _ := fun c => by
    simp only [Preadditive.sum_comp, Linear.smul_comp, hz, smul_smul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single l (fun k _ hk => by rw [ite_eq_right (Ne.symm hk), zero_smul])
      (fun h => absurd (Finset.mem_univ l) h), ite_eq_left rfl]
  have e := congrArg (· ≫ dK.adjoint (z l)) h
  simp only [key] at e
  exact smul_left_injective ℂ h1 e

variable {Mee : Fin m → Fin m → Fin m → ℂ} {Meo : Fin m → Fin m' → Fin m' → ℂ} {Moe : Fin m' → Fin m → Fin m' → ℂ}
  {Moo : Fin m' → Fin m' → Fin m → ℂ}

include dK in
/-- Associativity on three even points. -/
theorem assoc_eee (h1 : 𝟙 (𝟙_ K) ≠ 0)
    (hun : ∀ i i', u i' ≫ dK.adjoint (u i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hassoc : (mK ▷ N) ≫ mK = (α_ N N N).hom ≫ (N ◁ mK) ≫ mK)
    (hee : ∀ i j, (λ_ (𝟙_ K)).inv ≫ (u i ⊗ₘ u j) ≫ mK = ∑ k, Mee i j k • u k)
    (i : Fin m) (j : Fin m) (k : Fin m) (l : Fin m) :
    ∑ t, Mee i j t * Mee t k l = ∑ t, Mee j k t * Mee i t l :=
  coeffs_eq_of_sum h1 hun (assoc_coeff (dK := dK) hassoc (u i) (u j) (u k)
    (λ_ (𝟙_ K)).inv (λ_ (𝟙_ K)).inv (λ_ (𝟙_ K)).inv (λ_ (𝟙_ K)).inv
    (by monoidal) (hee i j) (fun t => hee t k) (hee j k) (fun t => hee i t)) l

include dK in
/-- Associativity on two even points and an odd point. -/
theorem assoc_eeo (h1 : 𝟙 (fK) ≠ 0)
    (hvn : ∀ i i', v i' ≫ dK.adjoint (v i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hassoc : (mK ▷ N) ≫ mK = (α_ N N N).hom ≫ (N ◁ mK) ≫ mK)
    (hee : ∀ i j, (λ_ (𝟙_ K)).inv ≫ (u i ⊗ₘ u j) ≫ mK = ∑ k, Mee i j k • u k)
    (heo : ∀ i j, (λ_ fK).inv ≫ (u i ⊗ₘ v j) ≫ mK = ∑ k, Meo i j k • v k)
    (i : Fin m) (j : Fin m) (k : Fin m') (l : Fin m') :
    ∑ t, Mee i j t * Meo t k l = ∑ t, Meo j k t * Meo i t l :=
  coeffs_eq_of_sum h1 hvn (assoc_coeff (dK := dK) hassoc (u i) (u j) (v k)
    (λ_ (𝟙_ K)).inv (λ_ fK).inv (λ_ fK).inv (λ_ fK).inv
    (by monoidal) (hee i j) (fun t => heo t k) (heo j k) (fun t => heo i t)) l

include dK in
/-- Associativity on an even, an odd and an even point. -/
theorem assoc_eoe (h1 : 𝟙 (fK) ≠ 0)
    (hvn : ∀ i i', v i' ≫ dK.adjoint (v i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hassoc : (mK ▷ N) ≫ mK = (α_ N N N).hom ≫ (N ◁ mK) ≫ mK)
    (heo : ∀ i j, (λ_ fK).inv ≫ (u i ⊗ₘ v j) ≫ mK = ∑ k, Meo i j k • v k)
    (hoe : ∀ i j, (ρ_ fK).inv ≫ (v i ⊗ₘ u j) ≫ mK = ∑ k, Moe i j k • v k)
    (i : Fin m) (j : Fin m') (k : Fin m) (l : Fin m') :
    ∑ t, Meo i j t * Moe t k l = ∑ t, Moe j k t * Meo i t l :=
  coeffs_eq_of_sum h1 hvn (assoc_coeff (dK := dK) hassoc (u i) (v j) (u k)
    (λ_ fK).inv (ρ_ fK).inv (ρ_ fK).inv (λ_ fK).inv
    (by monoidal) (heo i j) (fun t => hoe t k) (hoe j k) (fun t => heo i t)) l

include dK in
/-- Associativity on an even point and two odd points. -/
theorem assoc_eoo (h1 : 𝟙 (𝟙_ K) ≠ 0)
    (hun : ∀ i i', u i' ≫ dK.adjoint (u i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hassoc : (mK ▷ N) ≫ mK = (α_ N N N).hom ≫ (N ◁ mK) ≫ mK)
    (hee : ∀ i j, (λ_ (𝟙_ K)).inv ≫ (u i ⊗ₘ u j) ≫ mK = ∑ k, Mee i j k • u k)
    (heo : ∀ i j, (λ_ fK).inv ≫ (u i ⊗ₘ v j) ≫ mK = ∑ k, Meo i j k • v k)
    (hoo : ∀ i j, εK.inv ≫ (v i ⊗ₘ v j) ≫ mK = ∑ k, Moo i j k • u k)
    (i : Fin m) (j : Fin m') (k : Fin m') (l : Fin m) :
    ∑ t, Meo i j t * Moo t k l = ∑ t, Moo j k t * Mee i t l :=
  coeffs_eq_of_sum h1 hun (assoc_coeff (dK := dK) hassoc (u i) (v j) (v k)
    (λ_ fK).inv εK.inv εK.inv (λ_ (𝟙_ K)).inv
    (by monoidal) (heo i j) (fun t => hoo t k) (hoo j k) (fun t => hee i t)) l

include dK in
/-- Associativity on an odd point and two even points. -/
theorem assoc_oee (h1 : 𝟙 (fK) ≠ 0)
    (hvn : ∀ i i', v i' ≫ dK.adjoint (v i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hassoc : (mK ▷ N) ≫ mK = (α_ N N N).hom ≫ (N ◁ mK) ≫ mK)
    (hee : ∀ i j, (λ_ (𝟙_ K)).inv ≫ (u i ⊗ₘ u j) ≫ mK = ∑ k, Mee i j k • u k)
    (hoe : ∀ i j, (ρ_ fK).inv ≫ (v i ⊗ₘ u j) ≫ mK = ∑ k, Moe i j k • v k)
    (i : Fin m') (j : Fin m) (k : Fin m) (l : Fin m') :
    ∑ t, Moe i j t * Moe t k l = ∑ t, Mee j k t * Moe i t l :=
  coeffs_eq_of_sum h1 hvn (assoc_coeff (dK := dK) hassoc (v i) (u j) (u k)
    (ρ_ fK).inv (ρ_ fK).inv (λ_ (𝟙_ K)).inv (ρ_ fK).inv
    (by monoidal) (hoe i j) (fun t => hoe t k) (hee j k) (fun t => hoe i t)) l

include dK in
/-- Associativity on an odd, an even and an odd point. -/
theorem assoc_oeo (h1 : 𝟙 (𝟙_ K) ≠ 0)
    (hun : ∀ i i', u i' ≫ dK.adjoint (u i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hassoc : (mK ▷ N) ≫ mK = (α_ N N N).hom ≫ (N ◁ mK) ≫ mK)
    (heo : ∀ i j, (λ_ fK).inv ≫ (u i ⊗ₘ v j) ≫ mK = ∑ k, Meo i j k • v k)
    (hoe : ∀ i j, (ρ_ fK).inv ≫ (v i ⊗ₘ u j) ≫ mK = ∑ k, Moe i j k • v k)
    (hoo : ∀ i j, εK.inv ≫ (v i ⊗ₘ v j) ≫ mK = ∑ k, Moo i j k • u k)
    (i : Fin m') (j : Fin m) (k : Fin m') (l : Fin m) :
    ∑ t, Moe i j t * Moo t k l = ∑ t, Meo j k t * Moo i t l :=
  coeffs_eq_of_sum h1 hun (assoc_coeff (dK := dK) hassoc (v i) (u j) (v k)
    (ρ_ fK).inv εK.inv (λ_ fK).inv εK.inv
    (by monoidal) (hoe i j) (fun t => hoo t k) (heo j k) (fun t => hoo i t)) l

include dK in
/-- Associativity on two odd points and an even point. -/
theorem assoc_ooe (h1 : 𝟙 (𝟙_ K) ≠ 0)
    (hun : ∀ i i', u i' ≫ dK.adjoint (u i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hassoc : (mK ▷ N) ≫ mK = (α_ N N N).hom ≫ (N ◁ mK) ≫ mK)
    (hee : ∀ i j, (λ_ (𝟙_ K)).inv ≫ (u i ⊗ₘ u j) ≫ mK = ∑ k, Mee i j k • u k)
    (hoe : ∀ i j, (ρ_ fK).inv ≫ (v i ⊗ₘ u j) ≫ mK = ∑ k, Moe i j k • v k)
    (hoo : ∀ i j, εK.inv ≫ (v i ⊗ₘ v j) ≫ mK = ∑ k, Moo i j k • u k)
    (i : Fin m') (j : Fin m') (k : Fin m) (l : Fin m) :
    ∑ t, Moo i j t * Mee t k l = ∑ t, Moe j k t * Moo i t l :=
  coeffs_eq_of_sum h1 hun (assoc_coeff (dK := dK) hassoc (v i) (v j) (u k)
    εK.inv (λ_ (𝟙_ K)).inv (ρ_ fK).inv εK.inv
    (by monoidal) (hoo i j) (fun t => hee t k) (hoe j k) (fun t => hoo i t)) l

include dK in
/-- Associativity on three odd points. -/
theorem assoc_ooo (h1 : 𝟙 (fK) ≠ 0)
    (hvn : ∀ i i', v i' ≫ dK.adjoint (v i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hassoc : (mK ▷ N) ≫ mK = (α_ N N N).hom ≫ (N ◁ mK) ≫ mK)
    (hεc : (λ_ fK).inv ≫ (εK.inv ▷ fK) ≫ (α_ fK fK fK).hom = (ρ_ fK).inv ≫ (fK ◁ εK.inv))
    (heo : ∀ i j, (λ_ fK).inv ≫ (u i ⊗ₘ v j) ≫ mK = ∑ k, Meo i j k • v k)
    (hoe : ∀ i j, (ρ_ fK).inv ≫ (v i ⊗ₘ u j) ≫ mK = ∑ k, Moe i j k • v k)
    (hoo : ∀ i j, εK.inv ≫ (v i ⊗ₘ v j) ≫ mK = ∑ k, Moo i j k • u k)
    (i : Fin m') (j : Fin m') (k : Fin m') (l : Fin m') :
    ∑ t, Moo i j t * Meo t k l = ∑ t, Moo j k t * Moe i t l :=
  coeffs_eq_of_sum h1 hvn (assoc_coeff (dK := dK) hassoc (v i) (v j) (v k)
    εK.inv (λ_ fK).inv εK.inv (ρ_ fK).inv
    (by exact hεc) (hoo i j) (fun t => heo t k) (hoo j k) (fun t => hoe i t)) l

end Coefficients

end SymPlGH.Evaluation.Symmetric
