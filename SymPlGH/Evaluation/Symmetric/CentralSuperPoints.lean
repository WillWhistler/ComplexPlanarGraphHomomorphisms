module

public import SymPlGH.Evaluation.Symmetric.FermionSuperPoints
public import SymPlGH.Evaluation.Symmetric.CentreConjugationProducts
public import SymPlGH.Evaluation.Symmetric.HalfBraidingCentralHom
public import SymPlGH.Evaluation.Symmetric.FermionNeutralFrame
public import SymPlGH.Literature.CompactOpeningInvertibleUnitAction
public import SymPlGH.Decision.Spaces.Pair.UnitAction

/-!
# Central super points from their restrictions to a unit point

See Lemma 17.16: `N^+ = 1^(+m)` and `N^- = f^(+m')` in `Z(C_2)`, `End_(Z(C_2))(1) = k`, `Hom_(Z(C_2))(1, N^+) = k^m`,
and the component map is a bijection. Let the transparent
endomorphisms of the unit be scalars and let `o` be a nonzero self-adjoint idempotent of the unit. A central
endomorphism of the unit is transparent (`transparent_of_centralUnit`), and a central endomorphism of an object `f` with
a tensor square is the left action of a transparent one (`central_fermionEnd_scalar`); so both are scalars. A central
point of a half-braided object `N` vanishing after `o` vanishes, for a dagger without nonzero arrows of zero square
(`central_eq_zero_of_corner`). Hence, when every point of `N` is a sum of central points composed after endomorphisms
of the unit, and every arrow from a fermion `f` a sum of central arrows composed after endomorphisms of `f`, an
orthonormal family of points of the part of `N` after `o` spanning it lifts to orthonormal central points of `N`, and so
for arrows from `f`; on the range of an isometry `ι` absorbing a product and a unit with central restrictions these are
super points, read through `ι` (`exists_centralSuperPoints`), which pass every map restricting along `ι` to the
half-braiding of `N`, and whose matrix coefficients of a central endomorphism are scalars.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory SymPlGH.CompactOpening

universe u v

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K] [MonoidalPreadditive K]
  [MonoidalLinear ℂ K]

section Central

variable {X Y : K}

/-- **The adjoint of a central arrow** between unitarily half-braided objects is central. -/
theorem centralHom_adjoint {dK : MonoidalDagger K} {b : HalfBraiding X} {b' : HalfBraiding Y}
    (hb : ∀ U, dK.adjoint (b.β U).hom = (b.β U).inv) (hb' : ∀ U, dK.adjoint (b'.β U).hom = (b'.β U).inv)
    {g : X ⟶ Y} (h : CentralHom b b' g) : CentralHom b' b (dK.adjoint g) := fun U => by
  have e := congrArg dK.adjoint (h U)
  rw [dK.adjoint_comp, dK.adjoint_comp, hb', hb, dK.adjoint_whiskerRight, dK.adjoint_whiskerLeft] at e
  calc (dK.adjoint g ▷ U) ≫ (b.β U).hom
      = (b'.β U).hom ≫ ((b'.β U).inv ≫ (dK.adjoint g ▷ U)) ≫ (b.β U).hom := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = (b'.β U).hom ≫ (U ◁ dK.adjoint g) := by rw [e, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The inverse of a central isomorphism is central.** -/
theorem centralHom_inv {b : HalfBraiding X} {b' : HalfBraiding Y} (i : X ≅ Y) (h : CentralHom b b' i.hom) :
    CentralHom b' b i.inv := fun U => by
  calc (i.inv ▷ U) ≫ (b.β U).hom
      = (i.inv ▷ U) ≫ (b.β U).hom ≫ (U ◁ i.hom) ≫ (U ◁ i.inv) := by
        rw [← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    _ = (b'.β U).hom ≫ (U ◁ i.inv) := by
        rw [← reassoc_of% (h U), ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- **A tensor product of central arrows is central.** -/
theorem centralHom_tensor {X₁ X₂ Y₁ Y₂ : K} {b₁ : HalfBraiding X₁} {b₂ : HalfBraiding X₂} {c₁ : HalfBraiding Y₁}
    {c₂ : HalfBraiding Y₂} {g₁ : X₁ ⟶ Y₁} {g₂ : X₂ ⟶ Y₂} (h₁ : CentralHom b₁ c₁ g₁) (h₂ : CentralHom b₂ c₂ g₂) :
    CentralHom (tensorHB b₁ b₂) (tensorHB c₁ c₂) (g₁ ⊗ₘ g₂) := fun U =>
  (Center.tensorHom (X₁ := ⟨X₁, b₁⟩) (Y₁ := ⟨Y₁, c₁⟩) (X₂ := ⟨X₂, b₂⟩) (Y₂ := ⟨Y₂, c₂⟩) ⟨g₁, h₁⟩ ⟨g₂, h₂⟩).comm U

/-- The inverse left unitor is central. -/
theorem leftUnitor_inv_centralHom (b : HalfBraiding X) : CentralHom b (tensorHB unitHB b) (λ_ X).inv :=
  centralHom_inv (λ_ X) (fun U => (Center.leftUnitor (⟨X, b⟩ : Center K)).hom.comm U)

/-- The inverse right unitor is central. -/
theorem rightUnitor_inv_centralHom (b : HalfBraiding X) : CentralHom b (tensorHB b unitHB) (ρ_ X).inv :=
  centralHom_inv (ρ_ X) (fun U => (Center.rightUnitor (⟨X, b⟩ : Center K)).hom.comm U)

/-- Central maps are closed under differences. -/
theorem centralHom_sub {b : HalfBraiding X} {b' : HalfBraiding Y} {g g' : X ⟶ Y} (h : CentralHom b b' g)
    (h' : CentralHom b b' g') : CentralHom b b' (g - g') := by
  have e : g - g' = g + (-1 : ℂ) • g' := by rw [neg_one_smul, sub_eq_add_neg]
  rw [e]
  exact h.add (h'.smul (-1))

/-- Central maps are closed under linear combinations. -/
theorem centralHom_sum_smul {b : HalfBraiding X} {b' : HalfBraiding Y} {n : ℕ} (a : Fin n → ℂ)
    {g : Fin n → (X ⟶ Y)} (h : ∀ k, CentralHom b b' (g k)) : CentralHom b b' (∑ k, a k • g k) :=
  CentralHom.sum _ fun k _ => (h k).smul (a k)

/-- The half-braiding of the unit is unitary. -/
theorem unitHB_unitary (dK : MonoidalDagger K) (U : K) :
    dK.adjoint ((unitHB (Q := K)).β U).hom = ((unitHB (Q := K)).β U).inv := by
  have hr : dK.adjoint (ρ_ U).inv = (ρ_ U).hom := by rw [← dK.adjoint_rightUnitor, dK.adjoint_adjoint]
  change dK.adjoint ((λ_ U).hom ≫ (ρ_ U).inv) = (ρ_ U).hom ≫ (λ_ U).inv
  rw [dK.adjoint_comp, hr, dK.adjoint_leftUnitor]

end Central

section Scalars

/-- **A central endomorphism of the unit is transparent.** -/
theorem transparent_of_centralUnit {t : 𝟙_ K ⟶ 𝟙_ K} (h : CentralHom unitHB unitHB t) (X : K) :
    (λ_ X).inv ≫ (t ▷ X) ≫ (λ_ X).hom = (ρ_ X).inv ≫ (X ◁ t) ≫ (ρ_ X).hom := by
  have e : (t ▷ X) ≫ (λ_ X).hom ≫ (ρ_ X).inv = ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (X ◁ t) := h X
  calc (λ_ X).inv ≫ (t ▷ X) ≫ (λ_ X).hom
      = (λ_ X).inv ≫ ((t ▷ X) ≫ (λ_ X).hom ≫ (ρ_ X).inv) ≫ (ρ_ X).hom := by
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = _ := by rw [e]; simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- **Tensoring with an object with a tensor square is faithful.** -/
theorem whiskerRight_cancel_of_square {f : K} (ε : f ⊗ f ≅ 𝟙_ K) {X Y : K} {a b : X ⟶ Y} (h : a ▷ f = b ▷ f) :
    a = b := by
  have key : ∀ c : X ⟶ Y, c = (ρ_ X).inv ≫ (X ◁ ε.inv) ≫ (α_ X f f).inv ≫ ((c ▷ f) ▷ f) ≫ (α_ Y f f).hom ≫
      (Y ◁ ε.hom) ≫ (ρ_ Y).hom := fun c => by
    calc c = (ρ_ X).inv ≫ (c ▷ 𝟙_ K) ≫ (ρ_ Y).hom := by rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]
      _ = (ρ_ X).inv ≫ (X ◁ ε.inv) ≫ (c ▷ (f ⊗ f)) ≫ (Y ◁ ε.hom) ≫ (ρ_ Y).hom := by
          rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
            MonoidalCategory.whiskerLeft_id, Category.id_comp]
      _ = _ := by rw [whiskerRight_tensor]; simp only [Category.assoc]
  calc a = _ := key a
    _ = _ := by rw [h]
    _ = b := (key b).symm

/-- The left unit action of zero is zero. -/
theorem leftUnitEnd_zero (X : K) : leftUnitEnd X (0 : 𝟙_ K ⟶ 𝟙_ K) = 0 := by
  simp only [leftUnitEnd, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]

/-- The left unit action of an idempotent scalar is idempotent. -/
theorem leftUnitEnd_idem {o : 𝟙_ K ⟶ 𝟙_ K} (hoo : o ≫ o = o) (X : K) :
    leftUnitEnd X o ≫ leftUnitEnd X o = leftUnitEnd X o :=
  (SymPlGH.Decision.Spaces.Pair.lact_comp o o X).trans (by rw [hoo]; rfl)

variable (hTZ : ∀ t : 𝟙_ K ⟶ 𝟙_ K,
  (∀ X : K, (λ_ X).inv ≫ (t ▷ X) ≫ (λ_ X).hom = (ρ_ X).inv ≫ (X ◁ t) ≫ (ρ_ X).hom) → ∃ c : ℂ, t = c • 𝟙 _)

include hTZ in
/-- **A central endomorphism of an object with a tensor square is a scalar** (Lemma 17.16: `End_(Z(C_2))(f) =
End_(Z(C_2))(1) = k`), when the transparent endomorphisms of the unit are scalars. -/
theorem central_fermionEnd_scalar {f : K} (ε : f ⊗ f ≅ 𝟙_ K) (b : HalfBraiding f) {g : f ⟶ f}
    (h : CentralHom b b g) : ∃ c : ℂ, g = c • 𝟙 f := by
  obtain ⟨s, rfl⟩ := (leftUnitEnd_bijective (⟨f, ε, ε⟩ : TensorInverse f)).2 g
  have ht : ∀ X : K, (λ_ X).inv ≫ (s ▷ X) ≫ (λ_ X).hom = (ρ_ X).inv ≫ (X ◁ s) ≫ (ρ_ X).hom := fun X => by
    have e := h X
    rw [rightWhisker_leftUnitEnd, leftUnitEnd_natural, ← rightUnitEnd_rightWhisker] at e
    rw [← rightWhisker_leftUnitEnd, cancel_epi] at e
    exact whiskerRight_cancel_of_square ε e
  obtain ⟨c, rfl⟩ := hTZ s ht
  exact ⟨c, by simp only [leftUnitEnd, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]⟩

include hTZ in
/-- A central endomorphism of the unit is a scalar. -/
theorem central_unitEnd_scalar {t : 𝟙_ K ⟶ 𝟙_ K} (h : CentralHom unitHB unitHB t) : ∃ c : ℂ, t = c • 𝟙 _ :=
  hTZ t (transparent_of_centralUnit h)

/-- Scalar multiples of a nonzero map determine the scalar. -/
theorem smul_cancel_of_ne_zero {X Y : K} {g : X ⟶ Y} (hg : g ≠ 0) {a b : ℂ} (h : a • g = b • g) : a = b := by
  by_contra hab
  apply hg
  have e : (a - b) • g = 0 := by rw [sub_smul, h, sub_self]
  rw [← one_smul ℂ g, ← inv_mul_cancel₀ (sub_ne_zero.mpr hab), mul_smul, e, smul_zero]

/-- The left unit action of a nonzero scalar on an invertible-square object is nonzero. -/
theorem leftUnitEnd_ne_zero {f : K} (ε : f ⊗ f ≅ 𝟙_ K) {o : 𝟙_ K ⟶ 𝟙_ K} (ho : o ≠ 0) : leftUnitEnd f o ≠ 0 :=
  fun h => ho ((leftUnitEnd_bijective (⟨f, ε, ε⟩ : TensorInverse f)).1 (h.trans (leftUnitEnd_zero f).symm))

end Scalars

section Corner

variable {dK : MonoidalDagger K}
  (hTZ : ∀ t : 𝟙_ K ⟶ 𝟙_ K,
    (∀ X : K, (λ_ X).inv ≫ (t ▷ X) ≫ (λ_ X).hom = (ρ_ X).inv ≫ (X ◁ t) ≫ (ρ_ X).hom) → ∃ c : ℂ, t = c • 𝟙 _)
  (hfa : ∀ {Y Z : K} (g : Y ⟶ Z), g ≫ dK.adjoint g = 0 → g = 0)
  {o : 𝟙_ K ⟶ 𝟙_ K} (ho : o ≠ 0) (hoo : o ≫ o = o)
  {Nn : K} {bN : HalfBraiding Nn} (hbN : ∀ U, dK.adjoint (bN.β U).hom = (bN.β U).inv)
  {f : K} (ε : f ⊗ f ≅ 𝟙_ K) {bf : HalfBraiding f} (hbf : ∀ U, dK.adjoint (bf.β U).hom = (bf.β U).inv)

include hTZ hfa ho hbN in
/-- **A central point vanishing after `o` vanishes.** -/
theorem central_eq_zero_of_corner {x : 𝟙_ K ⟶ Nn} (hx : CentralHom unitHB bN x) (h0 : o ≫ x = 0) : x = 0 := by
  have hc : CentralHom unitHB unitHB (x ≫ dK.adjoint x) := hx.comp (centralHom_adjoint (unitHB_unitary dK) hbN hx)
  obtain ⟨c, hc'⟩ := central_unitEnd_scalar hTZ hc
  have e : o ≫ x ≫ dK.adjoint x = 0 := by rw [← Category.assoc, h0, Limits.zero_comp]
  rw [hc', Linear.comp_smul, Category.comp_id] at e
  have hc0 : c = 0 := smul_cancel_of_ne_zero ho (by rw [e, zero_smul])
  exact hfa x (by rw [hc', hc0, zero_smul])

include hTZ hfa ho hbN ε hbf in
/-- **A central arrow from a fermion vanishing after the action of `o` vanishes.** -/
theorem central_eq_zero_of_corner_odd {y : f ⟶ Nn} (hy : CentralHom bf bN y) (h0 : leftUnitEnd f o ≫ y = 0) :
    y = 0 := by
  have hc : CentralHom bf bf (y ≫ dK.adjoint y) := hy.comp (centralHom_adjoint hbf hbN hy)
  obtain ⟨c, hc'⟩ := central_fermionEnd_scalar hTZ ε bf hc
  have e : leftUnitEnd f o ≫ y ≫ dK.adjoint y = 0 := by rw [← Category.assoc, h0, Limits.zero_comp]
  rw [hc', Linear.comp_smul, Category.comp_id] at e
  have hc0 : c = 0 := smul_cancel_of_ne_zero (leftUnitEnd_ne_zero ε ho) (by rw [e, zero_smul])
  exact hfa y (by rw [hc', hc0, zero_smul])

include hTZ hfa ho hbN hoo in
/-- **A central point is the combination of a central family whose restrictions after `o` span the points there.** -/
theorem central_expand {m : ℕ} {U : Fin m → (𝟙_ K ⟶ Nn)} (hU : ∀ k, CentralHom unitHB bN (U k))
    (hsp : ∀ y : 𝟙_ K ⟶ Nn, o ≫ y = y → ∃ a : Fin m → ℂ, y = ∑ k, a k • (o ≫ U k))
    {x : 𝟙_ K ⟶ Nn} (hx : CentralHom unitHB bN x) : ∃ a : Fin m → ℂ, x = ∑ k, a k • U k := by
  obtain ⟨a, ha⟩ := hsp (o ≫ x) (by rw [← Category.assoc, hoo])
  refine ⟨a, sub_eq_zero.mp (central_eq_zero_of_corner hTZ hfa ho hbN
    (centralHom_sub hx (centralHom_sum_smul a hU)) ?_)⟩
  rw [Preadditive.comp_sub, Preadditive.comp_sum, ha]
  simp only [Linear.comp_smul, sub_self]

include hTZ hfa ho hbN ε hbf hoo in
/-- **A central arrow from a fermion is the combination of a central family whose restrictions after the action of
`o` span the arrows there.** -/
theorem central_expand_odd {m : ℕ} {V : Fin m → (f ⟶ Nn)} (hV : ∀ k, CentralHom bf bN (V k))
    (hsp : ∀ y : f ⟶ Nn, leftUnitEnd f o ≫ y = y → ∃ a : Fin m → ℂ, y = ∑ k, a k • (leftUnitEnd f o ≫ V k))
    {x : f ⟶ Nn} (hx : CentralHom bf bN x) : ∃ a : Fin m → ℂ, x = ∑ k, a k • V k := by
  obtain ⟨a, ha⟩ := hsp (leftUnitEnd f o ≫ x) (by rw [← Category.assoc, leftUnitEnd_idem hoo])
  refine ⟨a, sub_eq_zero.mp (central_eq_zero_of_corner_odd hTZ hfa ho hbN ε hbf
    (centralHom_sub hx (centralHom_sum_smul a hV)) ?_)⟩
  rw [Preadditive.comp_sub, Preadditive.comp_sum, ha]
  simp only [Linear.comp_smul, sub_self]

end Corner

section Points

variable {dK : MonoidalDagger K}
  (hTZ : ∀ t : 𝟙_ K ⟶ 𝟙_ K,
    (∀ X : K, (λ_ X).inv ≫ (t ▷ X) ≫ (λ_ X).hom = (ρ_ X).inv ≫ (X ◁ t) ≫ (ρ_ X).hom) → ∃ c : ℂ, t = c • 𝟙 _)
  (hfa : ∀ {Y Z : K} (g : Y ⟶ Z), g ≫ dK.adjoint g = 0 → g = 0)
  {o : 𝟙_ K ⟶ 𝟙_ K} (ho : o ≠ 0) (hoo : o ≫ o = o) (hosa : dK.adjoint o = o)
  (hsc : ∀ w : 𝟙_ K ⟶ 𝟙_ K, ∃ s : ℂ, o ≫ w = s • o)
  {Nn : K} {bN : HalfBraiding Nn} (hbN : ∀ U, dK.adjoint (bN.β U).hom = (bN.β U).inv)
  {f : K} (ε : f ⊗ f ≅ 𝟙_ K)

include hsc in
/-- **A point lifts, after `o`, to a central point** when the points are spanned by central points over the
endomorphisms of the unit. -/
theorem exists_central_lift {n : ℕ} {c : Fin n → (𝟙_ K ⟶ Nn)} (hc : ∀ l, CentralHom unitHB bN (c l))
    (hsp : ∀ x : 𝟙_ K ⟶ Nn, ∃ w : Fin n → (𝟙_ K ⟶ 𝟙_ K), x = ∑ l, w l ≫ c l) (x : 𝟙_ K ⟶ Nn) :
    ∃ X : 𝟙_ K ⟶ Nn, CentralHom unitHB bN X ∧ o ≫ X = o ≫ x := by
  obtain ⟨w, rfl⟩ := hsp x
  choose s hs using fun l => hsc (w l)
  refine ⟨∑ l, s l • c l, centralHom_sum_smul s hc, ?_⟩
  simp only [Preadditive.comp_sum, Linear.comp_smul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Category.assoc, hs, Linear.smul_comp]

include hsc ε in
/-- **An arrow from a fermion lifts, after the action of `o`, to a central arrow** when the arrows are spanned by
central arrows over the endomorphisms of the fermion. -/
theorem exists_central_lift_odd {bf : HalfBraiding f} {n : ℕ} {c : Fin n → (f ⟶ Nn)}
    (hc : ∀ l, CentralHom bf bN (c l)) (hsp : ∀ y : f ⟶ Nn, ∃ w : Fin n → (f ⟶ f), y = ∑ l, w l ≫ c l)
    (y : f ⟶ Nn) : ∃ Y : f ⟶ Nn, CentralHom bf bN Y ∧ leftUnitEnd f o ≫ Y = leftUnitEnd f o ≫ y := by
  have hscf : ∀ w : f ⟶ f, ∃ s : ℂ, leftUnitEnd f o ≫ w = s • leftUnitEnd f o := fun w => by
    obtain ⟨t, rfl⟩ := (leftUnitEnd_bijective (⟨f, ε, ε⟩ : TensorInverse f)).2 w
    obtain ⟨s, hs⟩ := hsc t
    refine ⟨s, ?_⟩
    have e := SymPlGH.Decision.Spaces.Pair.lact_comp o t f
    change leftUnitEnd f o ≫ leftUnitEnd f t = leftUnitEnd f (o ≫ t) at e
    rw [e, hs]
    simp only [leftUnitEnd, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  obtain ⟨w, rfl⟩ := hsp y
  choose s hs using fun l => hscf (w l)
  refine ⟨∑ l, s l • c l, centralHom_sum_smul s hc, ?_⟩
  simp only [Preadditive.comp_sum, Linear.comp_smul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Category.assoc, hs, Linear.smul_comp]

include hTZ hfa ho hoo hosa hsc hbN in
/-- **Central super points from orthonormal points after a unit point** (Lemma 17.16): let the
points of `N` be spanned by central points over the endomorphisms of the unit and the arrows from the fermion `f` by
central arrows over the endomorphisms of `f`, let `u` be orthonormal points after `o` spanning the points there and
`v` orthonormal arrows after the action of `o` on `f` spanning the arrows there, and let `N` be resolved by `f` and
the unit. Then, for an isometry `ι` of `N` into `W` absorbing a product and a unit whose restrictions are central, there
are super points of `W` resolving the range projection of `ι`; they pass every map restricting along `ι` to the
half-braiding of `N`, and their matrix coefficients of an endomorphism with central restriction are scalars. -/
theorem exists_centralSuperPoints (B : FermionBraiding dK f ε) (hf1 : ∀ g : 𝟙_ K ⟶ f, g = 0)
    (rN : FiniteResolution (fun b : Bool => if b then f else 𝟙_ K) Nn)
    (hspanU : ∃ (n : ℕ) (c : Fin n → (𝟙_ K ⟶ Nn)), (∀ l, CentralHom unitHB bN (c l)) ∧
      ∀ x : 𝟙_ K ⟶ Nn, ∃ w : Fin n → (𝟙_ K ⟶ 𝟙_ K), x = ∑ l, w l ≫ c l)
    (hspanV : ∃ (n : ℕ) (c : Fin n → (f ⟶ Nn)), (∀ l, CentralHom B.toHalfBraiding bN (c l)) ∧
      ∀ y : f ⟶ Nn, ∃ w : Fin n → (f ⟶ f), y = ∑ l, w l ≫ c l)
    {m m' : ℕ} (u : Fin m → (𝟙_ K ⟶ Nn)) (hu : ∀ i, o ≫ u i = u i)
    (huo : ∀ i i', u i' ≫ dK.adjoint (u i) = (if i = i' then (1 : ℂ) else 0) • o)
    (hus : ∀ y : 𝟙_ K ⟶ Nn, o ≫ y = y → ∃ a : Fin m → ℂ, y = ∑ k, a k • u k)
    (v : Fin m' → (f ⟶ Nn)) (hv : ∀ j, leftUnitEnd f o ≫ v j = v j)
    (hvo : ∀ j j', v j' ≫ dK.adjoint (v j) = (if j = j' then (1 : ℂ) else 0) • leftUnitEnd f o)
    (hvs : ∀ y : f ⟶ Nn, leftUnitEnd f o ≫ y = y → ∃ a : Fin m' → ℂ, y = ∑ k, a k • v k)
    {W : K} (ι : Nn ⟶ W) (hι : ι ≫ dK.adjoint ι = 𝟙 Nn) (μ : W ⊗ W ⟶ W) (η : 𝟙_ K ⟶ W)
    (hmul : (ι ⊗ₘ ι) ≫ μ ≫ dK.adjoint ι ≫ ι = (ι ⊗ₘ ι) ≫ μ) (hunit : η ≫ dK.adjoint ι ≫ ι = η)
    (hμ : CentralHom (tensorHB bN bN) bN ((ι ⊗ₘ ι) ≫ μ ≫ dK.adjoint ι))
    (hη : CentralHom unitHB bN (η ≫ dK.adjoint ι)) :
    ∃ (U : Fin m → (𝟙_ K ⟶ W)) (V : Fin m' → (f ⟶ W))
      (M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ) (e : Fin m ⊕ Fin m' → ℂ),
      SuperPoints dK ε (dK.adjoint ι ≫ ι) U V μ η M e ∧
      (∀ (i : Fin m) (Y : K) (c : W ⊗ Y ⟶ Y ⊗ W), (ι ▷ Y) ≫ c = (bN.β Y).hom ≫ (Y ◁ ι) →
        (U i ▷ Y) ≫ c = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ U i)) ∧
      (∀ (j : Fin m') (Y : K) (c : W ⊗ Y ⟶ Y ⊗ W), (ι ▷ Y) ≫ c = (bN.β Y).hom ≫ (Y ◁ ι) →
        (V j ▷ Y) ≫ c = (B.β Y).hom ≫ (Y ◁ V j)) ∧
      (∀ g : W ⟶ W, CentralHom bN bN (ι ≫ g ≫ dK.adjoint ι) →
        ∀ i k, ∃ t : ℂ, U i ≫ g ≫ dK.adjoint (U k) = t • 𝟙 _) ∧
      (∀ g : W ⟶ W, CentralHom bN bN (ι ≫ g ≫ dK.adjoint ι) →
        ∀ j l, ∃ t : ℂ, V j ≫ g ≫ dK.adjoint (V l) = t • 𝟙 f) := by
  obtain ⟨nU, cU, hcU, hspU⟩ := hspanU
  obtain ⟨nV, cV, hcV, hspV⟩ := hspanV
  have hbf := B.unitary
  have hu1 := unitHB_unitary dK
  -- central lifts
  choose Uc hUc hUo using fun i => exists_central_lift hsc hcU hspU (u i)
  have hUo' : ∀ i, o ≫ Uc i = u i := fun i => (hUo i).trans (hu i)
  choose Vc hVc hVo using fun j => exists_central_lift_odd hsc ε hcV hspV (v j)
  have hVo' : ∀ j, leftUnitEnd f o ≫ Vc j = v j := fun j => (hVo j).trans (hv j)
  have hLsa : dK.adjoint (leftUnitEnd f o) = leftUnitEnd f o := by rw [leftUnitEnd_adjoint, hosa]
  have hLL : leftUnitEnd f o ≫ leftUnitEnd f o = leftUnitEnd f o := leftUnitEnd_idem hoo f
  -- orthonormality
  have horthU : ∀ i i', Uc i' ≫ dK.adjoint (Uc i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _ := by
    intro i i'
    obtain ⟨t, ht⟩ := central_unitEnd_scalar hTZ ((hUc i').comp (centralHom_adjoint hu1 hbN (hUc i)))
    have e : u i' ≫ dK.adjoint (u i) = t • o := by
      rw [← hUo' i', ← hUo' i, dK.adjoint_comp, hosa, Category.assoc, ← Category.assoc (Uc i'), ht,
        Linear.smul_comp, Category.id_comp, Linear.comp_smul, hoo]
    rw [huo i i'] at e
    rw [ht, ← smul_cancel_of_ne_zero ho e]
  have horthV : ∀ j j', Vc j' ≫ dK.adjoint (Vc j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 f := by
    intro j j'
    obtain ⟨t, ht⟩ := central_fermionEnd_scalar hTZ ε B.toHalfBraiding
      ((hVc j').comp (centralHom_adjoint hbf hbN (hVc j)))
    have e : v j' ≫ dK.adjoint (v j) = t • leftUnitEnd f o := by
      rw [← hVo' j', ← hVo' j, dK.adjoint_comp, hLsa, Category.assoc, ← Category.assoc (Vc j'), ht,
        Linear.smul_comp, Category.id_comp, Linear.comp_smul, hLL]
    rw [hvo j j'] at e
    rw [ht, ← smul_cancel_of_ne_zero (leftUnitEnd_ne_zero ε ho) e]
  have hUV : ∀ i j, Uc i ≫ dK.adjoint (Vc j) = 0 := fun i j => hf1 _
  have hVU : ∀ i j, Vc j ≫ dK.adjoint (Uc i) = 0 := fun i j => by
    have e := congrArg dK.adjoint (hUV i j)
    rw [dK.adjoint_comp, dK.adjoint_adjoint, map_zero] at e
    exact e
  -- expansions of central points and arrows
  have hexpU : ∀ {x : 𝟙_ K ⟶ Nn}, CentralHom unitHB bN x → ∃ a : Fin m → ℂ, x = ∑ k, a k • Uc k :=
    fun hx => central_expand (hTZ := hTZ) (hfa := hfa) (ho := ho) (hoo := hoo) (hbN := hbN) hUc
      (fun y hy => by simpa only [hUo'] using hus y hy) hx
  have hexpV : ∀ {x : f ⟶ Nn}, CentralHom B.toHalfBraiding bN x → ∃ a : Fin m' → ℂ, x = ∑ k, a k • Vc k :=
    fun hx => central_expand_odd (hTZ := hTZ) (hfa := hfa) (ho := ho) (hoo := hoo) (hbN := hbN) (ε := ε)
      (hbf := hbf) hVc (fun y hy => by simpa only [hVo'] using hvs y hy) hx
  -- the total
  have hUP : ∀ k, Uc k ≫ (∑ i, dK.adjoint (Uc i) ≫ Uc i + ∑ j, dK.adjoint (Vc j) ≫ Vc j) = Uc k := fun k => by
    rw [Preadditive.comp_add, Preadditive.comp_sum, Preadditive.comp_sum]
    simp only [← Category.assoc, horthU, hUV, Limits.zero_comp, Finset.sum_const_zero, add_zero, Linear.smul_comp,
      Category.id_comp]
    rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ k) h)]
    simp
  have hVP : ∀ k, Vc k ≫ (∑ i, dK.adjoint (Uc i) ≫ Uc i + ∑ j, dK.adjoint (Vc j) ≫ Vc j) = Vc k := fun k => by
    rw [Preadditive.comp_add, Preadditive.comp_sum, Preadditive.comp_sum]
    simp only [← Category.assoc, horthV, hVU, Limits.zero_comp, Finset.sum_const_zero, zero_add, Linear.smul_comp,
      Category.id_comp]
    rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ k) h)]
    simp
  have hxP : ∀ x : 𝟙_ K ⟶ Nn,
      x ≫ (∑ i, dK.adjoint (Uc i) ≫ Uc i + ∑ j, dK.adjoint (Vc j) ≫ Vc j) = x := by
    intro x
    obtain ⟨w, rfl⟩ := hspU x
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun l _ => ?_
    obtain ⟨a, ha⟩ := hexpU (hcU l)
    rw [Category.assoc, ha, Preadditive.sum_comp]
    simp only [Linear.smul_comp, hUP]
  have hyP : ∀ y : f ⟶ Nn,
      y ≫ (∑ i, dK.adjoint (Uc i) ≫ Uc i + ∑ j, dK.adjoint (Vc j) ≫ Vc j) = y := by
    intro y
    obtain ⟨w, rfl⟩ := hspV y
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun l _ => ?_
    obtain ⟨a, ha⟩ := hexpV (hcV l)
    rw [Category.assoc, ha, Preadditive.sum_comp]
    simp only [Linear.smul_comp, hVP]
  have hT : ∑ i, dK.adjoint (Uc i) ≫ Uc i + ∑ j, dK.adjoint (Vc j) ≫ Vc j = 𝟙 Nn := by
    obtain ⟨nr, jr, pr, er, htot⟩ := rN
    have hz : ∀ (b : Bool) (z : (if b then f else 𝟙_ K) ⟶ Nn),
        z ≫ (∑ i, dK.adjoint (Uc i) ≫ Uc i + ∑ j, dK.adjoint (Vc j) ≫ Vc j) = z := by
      intro b z
      cases b
      · exact hxP z
      · exact hyP z
    calc _ = 𝟙 Nn ≫ (∑ i, dK.adjoint (Uc i) ≫ Uc i + ∑ j, dK.adjoint (Vc j) ≫ Vc j) := (Category.id_comp _).symm
      _ = 𝟙 Nn := by
        rw [← htot, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, hz (jr i) (er i)]
  -- products and unit
  have hεc : CentralHom unitHB (tensorHB B.toHalfBraiding B.toHalfBraiding) ε.inv :=
    centralHom_inv ε ((centreCondition_iff_comm B.toHalfBraiding ε.hom).1 B.centre)
  have hee : ∀ i j, ∃ a : Fin m → ℂ,
      (λ_ (𝟙_ K)).inv ≫ (Uc i ⊗ₘ Uc j) ≫ ((ι ⊗ₘ ι) ≫ μ ≫ dK.adjoint ι) = ∑ k, a k • Uc k :=
    fun i j => hexpU ((leftUnitor_inv_centralHom unitHB).comp ((centralHom_tensor (hUc i) (hUc j)).comp hμ))
  have heo : ∀ i j, ∃ a : Fin m' → ℂ,
      (λ_ f).inv ≫ (Uc i ⊗ₘ Vc j) ≫ ((ι ⊗ₘ ι) ≫ μ ≫ dK.adjoint ι) = ∑ k, a k • Vc k :=
    fun i j => hexpV ((leftUnitor_inv_centralHom B.toHalfBraiding).comp
      ((centralHom_tensor (hUc i) (hVc j)).comp hμ))
  have hoe : ∀ i j, ∃ a : Fin m' → ℂ,
      (ρ_ f).inv ≫ (Vc i ⊗ₘ Uc j) ≫ ((ι ⊗ₘ ι) ≫ μ ≫ dK.adjoint ι) = ∑ k, a k • Vc k :=
    fun i j => hexpV ((rightUnitor_inv_centralHom B.toHalfBraiding).comp
      ((centralHom_tensor (hVc i) (hUc j)).comp hμ))
  have hoo' : ∀ i j, ∃ a : Fin m → ℂ,
      ε.inv ≫ (Vc i ⊗ₘ Vc j) ≫ ((ι ⊗ₘ ι) ≫ μ ≫ dK.adjoint ι) = ∑ k, a k • Uc k :=
    fun i j => hexpU (hεc.comp ((centralHom_tensor (hVc i) (hVc j)).comp hμ))
  choose Mee hMee using hee
  choose Meo hMeo using heo
  choose Moe hMoe using hoe
  choose Moo hMoo using hoo'
  obtain ⟨eU, heU⟩ := hexpU hη
  have hprod : ∀ {Z A A' : K} (r : Z ⟶ A ⊗ A') (x : A ⟶ Nn) (y : A' ⟶ Nn),
      r ≫ ((x ≫ ι) ⊗ₘ (y ≫ ι)) ≫ μ = (r ≫ (x ⊗ₘ y) ≫ ((ι ⊗ₘ ι) ≫ μ ≫ dK.adjoint ι)) ≫ ι := by
    intro Z A A' r x y
    rw [← tensorHom_comp_tensorHom]
    simp only [Category.assoc]
    rw [hmul]
  have hsumι : ∀ {A : K} {n : ℕ} (a : Fin n → ℂ) (x : Fin n → (A ⟶ Nn)),
      (∑ k, a k • x k) ≫ ι = ∑ k, a k • (x k ≫ ι) := by
    intro A n a x
    simp only [Preadditive.sum_comp, Linear.smul_comp]
  refine ⟨fun i => Uc i ≫ ι, fun j => Vc j ≫ ι, GeneratedReading.frameM Mee Meo Moe Moo, Sum.elim eU 0,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro i i'
    rw [dK.adjoint_comp, Category.assoc, ← Category.assoc ι, hι, Category.id_comp, horthU]
  · intro j j'
    rw [dK.adjoint_comp, Category.assoc, ← Category.assoc ι, hι, Category.id_comp, horthV]
  · calc dK.adjoint ι ≫ ι
        = dK.adjoint ι ≫ (∑ i, dK.adjoint (Uc i) ≫ Uc i + ∑ j, dK.adjoint (Vc j) ≫ Vc j) ≫ ι := by
          rw [hT, Category.id_comp]
      _ = _ := by
          simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp, Preadditive.comp_sum,
            dK.adjoint_comp, Category.assoc]
  · intro i j
    change (λ_ (𝟙_ K)).inv ≫ ((Uc i ≫ ι) ⊗ₘ (Uc j ≫ ι)) ≫ μ = ∑ k, Mee i j k • (Uc k ≫ ι)
    rw [hprod, hMee i j, hsumι]
  · intro i j
    change (λ_ f).inv ≫ ((Uc i ≫ ι) ⊗ₘ (Vc j ≫ ι)) ≫ μ = ∑ k, Meo i j k • (Vc k ≫ ι)
    rw [hprod, hMeo i j, hsumι]
  · intro i j
    change (ρ_ f).inv ≫ ((Vc i ≫ ι) ⊗ₘ (Uc j ≫ ι)) ≫ μ = ∑ k, Moe i j k • (Vc k ≫ ι)
    rw [hprod, hMoe i j, hsumι]
  · intro i j
    change ε.inv ≫ ((Vc i ≫ ι) ⊗ₘ (Vc j ≫ ι)) ≫ μ = ∑ k, Moo i j k • (Uc k ≫ ι)
    rw [hprod, hMoo i j, hsumι]
  · change η = ∑ k, eU k • (Uc k ≫ ι)
    calc η = (η ≫ dK.adjoint ι) ≫ ι := by rw [Category.assoc, hunit]
      _ = _ := by rw [heU, hsumι]
  · intro i Y c hc
    calc ((Uc i ≫ ι) ▷ Y) ≫ c = (Uc i ▷ Y) ≫ (ι ▷ Y) ≫ c := by rw [comp_whiskerRight, Category.assoc]
      _ = (Uc i ▷ Y) ≫ (bN.β Y).hom ≫ (Y ◁ ι) := by rw [hc]
      _ = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ Uc i) ≫ (Y ◁ ι) := by
          rw [reassoc_of% (hUc i Y), unitHB_β_hom, Category.assoc]
      _ = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ (Uc i ≫ ι)) := by rw [MonoidalCategory.whiskerLeft_comp]
  · intro j Y c hc
    calc ((Vc j ≫ ι) ▷ Y) ≫ c = (Vc j ▷ Y) ≫ (ι ▷ Y) ≫ c := by rw [comp_whiskerRight, Category.assoc]
      _ = (Vc j ▷ Y) ≫ (bN.β Y).hom ≫ (Y ◁ ι) := by rw [hc]
      _ = (B.β Y).hom ≫ (Y ◁ Vc j) ≫ (Y ◁ ι) := by rw [reassoc_of% (hVc j Y)]
      _ = (B.β Y).hom ≫ (Y ◁ (Vc j ≫ ι)) := by rw [MonoidalCategory.whiskerLeft_comp]
  · intro g hg i k
    obtain ⟨t, ht⟩ := central_unitEnd_scalar hTZ
      ((hUc i).comp (hg.comp (centralHom_adjoint hu1 hbN (hUc k))))
    refine ⟨t, ?_⟩
    change (Uc i ≫ ι) ≫ g ≫ dK.adjoint (Uc k ≫ ι) = _
    rw [dK.adjoint_comp]
    simp only [Category.assoc] at ht ⊢
    exact ht
  · intro g hg j l
    obtain ⟨t, ht⟩ := central_fermionEnd_scalar hTZ ε B.toHalfBraiding
      ((hVc j).comp (hg.comp (centralHom_adjoint hbf hbN (hVc l))))
    refine ⟨t, ?_⟩
    change (Vc j ≫ ι) ≫ g ≫ dK.adjoint (Vc l ≫ ι) = _
    rw [dK.adjoint_comp]
    simp only [Category.assoc] at ht ⊢
    exact ht

end Points

end SymPlGH.Evaluation.Symmetric
