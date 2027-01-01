module

public import SymPlGH.Decision.Spaces.Pair.ColumnTable
public import SymPlGH.Decision.GroupBound.Idempotent
public import SymPlGH.Core.ProjectiveFrame
public import SymPlGH.Evaluation.Odd.Chains.BimHostIso

@[expose] public section

attribute [local simp] Function.swap

/-!
# The normalized passage tuples of the columns of a table (Section 43)

Section 44 (`t_X(u) = (u^* 1_X) r^X_T (1_X u)`, with a map `ξ_X : K → X` with invertible
Gram, passing each carrier literally, and `t_X(u)(ξ_X 1_{L_g}) = h ξ_X`; the projection equation and
unitarity give `T_u^*T_u = e` and `T_uT_u^* = f`, here `t_X(u)^* t_X(u) = 1_X h` and `t_X(u) t_X(u)^* = h 1_X`, so
at `g, h` the products act unitarily on a common support and fix the nonzero insertion pointwise).

For a detector `X` (`DetectorPassage`) and a map `u : L → T` from a line with Gram `u u^* = c h` (diagrammatic order
`u ≫ u^*`), `c` real and nonzero, `h` idempotent, and the range projection `u^* u` natural for the passage of `X`, the
normalized tuple `τ = c⁻¹ t_X(u)` (`DetectorPassage.lineTuple`) satisfies

* `τ τ^* = 1_X h` and `τ^* τ = h 1_X` (`smul_lineTuple_comp_adjoint`, `adjoint_comp_smul_lineTuple`);
* for an insertion `ξ : 1 → X` passing `T` literally, `(ξ 1_L) τ = h (1_L ξ)` up to the unitors
  (`insert_comp_smul_lineTuple`);
* for two such maps on the same line with the same `h`, the product `τ_u τ_{u₀}^*` fixes the insertion `h (ξ 1_L)`
  (`insert_comp_tuple_product`), and `τ_u` is recovered from it, `(τ_u τ_{u₀}^*) τ_{u₀} = τ_u`
  (`tuple_product_comp`).

Each of these is proved at one unitary passage `p` of `X` through `T` (`passTuple_adjoint`,
`smul_passTuple_comp_adjoint`, `adjoint_comp_smul_passTuple`, `insert_comp_smul_passTuple`,
`insert_comp_passTuple_product`, `passTuple_product_comp`), so that it holds for the passages of a detector and for the
passages through the words of a table alike.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd (Structure.Passage Detectors.PassNatural)

universe u v

section PassMap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {Xo : C}
  {L T : C} {p : Structure.Passage d Xo T} {u : L ⟶ T} {h : L ⟶ L} {c : ℂ}

/-- The adjoint of the normalized tuple through a passage, `c` real. -/
theorem passTuple_adjoint (hcr : (starRingEnd ℂ) c = c) :
    d.adjoint (c⁻¹ • passTuple d p u) = c⁻¹ • (u ▷ Xo ≫ d.adjoint p.map ≫ Xo ◁ d.adjoint u) := by
  unfold passTuple
  rw [LinearMap.map_smulₛₗ, d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
    d.adjoint_adjoint, map_inv₀, hcr]
  simp only [Category.assoc]

variable (hu : u ≫ d.adjoint u = c • h) (hhh : h ≫ h = h) (hc : c ≠ 0) (hcr : (starRingEnd ℂ) c = c)
  (hn : Detectors.PassNatural p p (d.adjoint u ≫ u))
include hu hhh hc hcr hn

/-- **`τ τ^* = 1_X h`** (Lemma 42.3, by the projection equation and the unitarity of the passage). -/
theorem smul_passTuple_comp_adjoint :
    (c⁻¹ • passTuple d p u) ≫ d.adjoint (c⁻¹ • passTuple d p u) = Xo ◁ h := by
  unfold Detectors.PassNatural at hn
  have e : passTuple d p u ≫ (u ▷ Xo ≫ d.adjoint p.map ≫ Xo ◁ d.adjoint u) = (c * c) • Xo ◁ h := by
    unfold passTuple
    calc (Xo ◁ u ≫ p.map ≫ d.adjoint u ▷ Xo) ≫ (u ▷ Xo ≫ d.adjoint p.map ≫ Xo ◁ d.adjoint u)
        = Xo ◁ u ≫ (p.map ≫ (d.adjoint u ≫ u) ▷ Xo) ≫ d.adjoint p.map ≫ Xo ◁ d.adjoint u := by
          simp only [comp_whiskerRight, Category.assoc]
      _ = Xo ◁ u ≫ Xo ◁ (d.adjoint u ≫ u) ≫ (p.map ≫ d.adjoint p.map) ≫ Xo ◁ d.adjoint u := by
          rw [← hn]; simp only [Category.assoc]
      _ = Xo ◁ ((u ≫ d.adjoint u) ≫ (u ≫ d.adjoint u)) := by
          rw [p.unitary_left, Category.id_comp]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = (c * c) • Xo ◁ h := by
          rw [hu, Linear.smul_comp, Linear.comp_smul, hhh, smul_smul, MonoidalLinear.whiskerLeft_smul]
  rw [passTuple_adjoint hcr, Linear.smul_comp, Linear.comp_smul, e, smul_smul, smul_smul,
    show c⁻¹ * c⁻¹ * (c * c) = (1 : ℂ) by field_simp, one_smul]

/-- **`τ^* τ = h 1_X`** (Lemma 42.3). -/
theorem adjoint_comp_smul_passTuple :
    d.adjoint (c⁻¹ • passTuple d p u) ≫ (c⁻¹ • passTuple d p u) = h ▷ Xo := by
  unfold Detectors.PassNatural at hn
  have e : (u ▷ Xo ≫ d.adjoint p.map ≫ Xo ◁ d.adjoint u) ≫ passTuple d p u = (c * c) • h ▷ Xo := by
    unfold passTuple
    calc (u ▷ Xo ≫ d.adjoint p.map ≫ Xo ◁ d.adjoint u) ≫ (Xo ◁ u ≫ p.map ≫ d.adjoint u ▷ Xo)
        = u ▷ Xo ≫ d.adjoint p.map ≫ (Xo ◁ (d.adjoint u ≫ u) ≫ p.map) ≫ d.adjoint u ▷ Xo := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = u ▷ Xo ≫ (d.adjoint p.map ≫ p.map) ≫ (d.adjoint u ≫ u) ▷ Xo ≫ d.adjoint u ▷ Xo := by
          rw [hn]; simp only [Category.assoc]
      _ = ((u ≫ d.adjoint u) ≫ (u ≫ d.adjoint u)) ▷ Xo := by
          rw [p.unitary_right, Category.id_comp]; simp only [comp_whiskerRight, Category.assoc]
      _ = (c * c) • h ▷ Xo := by
          rw [hu, Linear.smul_comp, Linear.comp_smul, hhh, smul_smul, MonoidalLinear.smul_whiskerRight]
  rw [passTuple_adjoint hcr, Linear.smul_comp, Linear.comp_smul, e, smul_smul, smul_smul,
    show c⁻¹ * c⁻¹ * (c * c) = (1 : ℂ) by field_simp, one_smul]

omit hhh hcr hn in
/-- **The insertion through the tuple** (Section 44): for `ξ : 1 → X` passing `T` literally,
`(ξ 1_L) τ = h (1_L ξ)` up to the unitors. -/
theorem insert_comp_smul_passTuple {ξ : 𝟙_ C ⟶ Xo}
    (hξ : ξ ▷ T ≫ p.map = (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ ξ) :
    (λ_ L).inv ≫ ξ ▷ L ≫ (c⁻¹ • passTuple d p u) = h ≫ (ρ_ L).inv ≫ L ◁ ξ := by
  have e : (λ_ L).inv ≫ ξ ▷ L ≫ passTuple d p u = (u ≫ d.adjoint u) ≫ (ρ_ L).inv ≫ L ◁ ξ := by
    unfold passTuple
    calc (λ_ L).inv ≫ ξ ▷ L ≫ Xo ◁ u ≫ p.map ≫ d.adjoint u ▷ Xo
        = (λ_ L).inv ≫ 𝟙_ C ◁ u ≫ (ξ ▷ T ≫ p.map) ≫ d.adjoint u ▷ Xo := by
          rw [← whisker_exchange_assoc]; simp only [Category.assoc]
      _ = (λ_ L).inv ≫ 𝟙_ C ◁ u ≫ (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ ξ ≫ d.adjoint u ▷ Xo := by
          rw [hξ]; simp only [Category.assoc]
      _ = (u ≫ d.adjoint u) ≫ (ρ_ L).inv ≫ L ◁ ξ := by
          rw [whisker_exchange, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc,
            ← rightUnitor_inv_naturality_assoc]
          simp only [Category.assoc]
  rw [Linear.comp_smul, Linear.comp_smul, e, hu, Linear.smul_comp, smul_smul, inv_mul_cancel₀ hc, one_smul]

omit hn in
/-- **The products of the tuples fix the insertion** (Lemma 42.3): for two maps on the same line with the same `h`, the
product `τ_u τ_{u₀}^*` fixes `h (ξ 1_L)`. -/
theorem insert_comp_passTuple_product {T₀ : C} {p₀ : Structure.Passage d Xo T₀} {u₀ : L ⟶ T₀} {c₀ : ℂ}
    (hu₀ : u₀ ≫ d.adjoint u₀ = c₀ • h) (hc₀ : c₀ ≠ 0) (hcr₀ : (starRingEnd ℂ) c₀ = c₀)
    (hn₀ : Detectors.PassNatural p₀ p₀ (d.adjoint u₀ ≫ u₀)) {ξ : 𝟙_ C ⟶ Xo}
    (hξ : ξ ▷ T ≫ p.map = (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ ξ)
    (hξ₀ : ξ ▷ T₀ ≫ p₀.map = (λ_ T₀).hom ≫ (ρ_ T₀).inv ≫ T₀ ◁ ξ) :
    (h ≫ (λ_ L).inv ≫ ξ ▷ L) ≫ (c⁻¹ • passTuple d p u) ≫ d.adjoint (c₀⁻¹ • passTuple d p₀ u₀) =
      h ≫ (λ_ L).inv ≫ ξ ▷ L := by
  have h1 := insert_comp_smul_passTuple (p := p) hu hc hξ
  have h0 := insert_comp_smul_passTuple (p := p₀) hu₀ hc₀ hξ₀
  calc (h ≫ (λ_ L).inv ≫ ξ ▷ L) ≫ (c⁻¹ • passTuple d p u) ≫ d.adjoint (c₀⁻¹ • passTuple d p₀ u₀)
      = h ≫ ((λ_ L).inv ≫ ξ ▷ L ≫ (c⁻¹ • passTuple d p u)) ≫ d.adjoint (c₀⁻¹ • passTuple d p₀ u₀) := by
        simp only [Category.assoc]
    _ = (h ≫ h) ≫ (ρ_ L).inv ≫ L ◁ ξ ≫ d.adjoint (c₀⁻¹ • passTuple d p₀ u₀) := by
        rw [h1]; simp only [Category.assoc]
    _ = h ≫ ((λ_ L).inv ≫ ξ ▷ L ≫ (c₀⁻¹ • passTuple d p₀ u₀)) ≫ d.adjoint (c₀⁻¹ • passTuple d p₀ u₀) := by
        rw [h0]; simp only [Category.assoc]
    _ = h ≫ (λ_ L).inv ≫ ξ ▷ L ≫ Xo ◁ h := by
        simp only [Category.assoc]
        rw [smul_passTuple_comp_adjoint hu₀ hhh hc₀ hcr₀ hn₀]
    _ = h ≫ (λ_ L).inv ≫ 𝟙_ C ◁ h ≫ ξ ▷ L := by rw [whisker_exchange]
    _ = (h ≫ h) ≫ (λ_ L).inv ≫ ξ ▷ L := by
        rw [← leftUnitor_inv_naturality_assoc]; simp only [Category.assoc]
    _ = h ≫ (λ_ L).inv ≫ ξ ▷ L := by rw [hhh]

omit hu hhh hc hcr hn in
/-- **The tuple is recovered from the product** (Lemma 42.3): `(τ_u τ_{u₀}^*) τ_{u₀} = τ_u` when
`τ_{u₀}^* τ_{u₀} = h 1_X`
and `u^* h = u^*`. -/
theorem passTuple_product_comp {T₀ : C} {p₀ : Structure.Passage d Xo T₀} {u₀ : L ⟶ T₀} {c₀ : ℂ}
    (hadj₀ : d.adjoint (c₀⁻¹ • passTuple d p₀ u₀) ≫ (c₀⁻¹ • passTuple d p₀ u₀) = h ▷ Xo) (hh : h ≫ u = u)
    (hsa : d.adjoint h = h) :
    ((c⁻¹ • passTuple d p u) ≫ d.adjoint (c₀⁻¹ • passTuple d p₀ u₀)) ≫ (c₀⁻¹ • passTuple d p₀ u₀) =
      c⁻¹ • passTuple d p u := by
  have hu' : d.adjoint u ≫ h = d.adjoint u := by rw [← hsa, ← d.adjoint_comp, hh]
  rw [Category.assoc, hadj₀, Linear.smul_comp]
  congr 1
  unfold passTuple
  simp only [Category.assoc]
  rw [← comp_whiskerRight, hu']

end PassMap

namespace DetectorPassage

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {X : DetectorPassage d}
  {L T : C} {u : L ⟶ T} {h : L ⟶ L} {c : ℂ}

variable (hu : u ≫ d.adjoint u = c • h) (hhh : h ≫ h = h) (hc : c ≠ 0) (hcr : (starRingEnd ℂ) c = c)
  (hn : X.Natural (d.adjoint u ≫ u))
include hu hhh hc hcr hn

/-- **`τ τ^* = 1_X h`** (Lemma 42.3, by the projection equation and the unitarity of the passage). -/
theorem smul_lineTuple_comp_adjoint : (c⁻¹ • X.lineTuple u) ≫ d.adjoint (c⁻¹ • X.lineTuple u) = X.obj ◁ h :=
  smul_passTuple_comp_adjoint (p := X.passageAt T) hu hhh hc hcr hn

/-- **`τ^* τ = h 1_X`** (Lemma 42.3). -/
theorem adjoint_comp_smul_lineTuple : d.adjoint (c⁻¹ • X.lineTuple u) ≫ (c⁻¹ • X.lineTuple u) = h ▷ X.obj :=
  adjoint_comp_smul_passTuple (p := X.passageAt T) hu hhh hc hcr hn

end DetectorPassage

end SymPlGH.Decision.Spaces.Pair

namespace SymPlGH.Decision.GroupBound

open Module

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  {K₀ : Type*} [Field K₀] [Algebra ℚ K₀] [FiniteDimensional ℚ K₀]

/-- **A family of matrices fixing a nonzero matrix and lying on finitely many rays is finite**: fixing pins the
scalar on each ray. -/
theorem finite_of_fixed_rays {S : Set (Matrix n n ℂ)} (hfin : (projectiveRay ℂ '' S).Finite)
    {V : Matrix n m ℂ} (hV : V ≠ 0) (hfix : ∀ x ∈ S, x * V = V) : S.Finite := by
  have hinj : Set.InjOn (projectiveRay ℂ) S := by
    intro x hx x' hx' hray
    obtain ⟨c, hc⟩ := (projectiveRay_eq_iff ℂ x x').1 hray
    have h1 : (c : ℂ) • V = V := by
      have h2 := hfix x' hx'
      rw [← hc, Units.smul_def, Matrix.smul_mul, hfix x hx] at h2
      exact h2
    have hc1 : (c : ℂ) = 1 := by
      by_contra hne
      have h3 : ((c : ℂ) - 1) • V = 0 := by rw [sub_smul, h1, one_smul, sub_self]
      exact hV ((smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hne))
    rw [← hc, Units.smul_def, hc1, one_smul]
  exact Set.Finite.of_finite_image hfin hinj

/-- **The finite group bound for a multiplicative family fixing a nonzero matrix** (Section 44 and Lemma 42.3):
a set of complex `t × t` matrices, closed under products, with a two-sided identity `e` in it and right inverses
relative to `e`, whose members fix a nonzero matrix `V` and lie on finitely many rays, each ray having a
representative over a number field `K₀` of degree `b` (through `φ : K₀ → ℂ`), with `V` itself a
multiple of a matrix over `K₀`, has at most
`3 ^ (b t²)` members: fixing `V` pins the scalar on each ray, so the members are finitely many and have entries in
`K₀`, and the finite group bound applies over `K₀` (`card_le_of_idempotent`). -/
theorem card_le_of_fixed_rays (φ : K₀ →+* ℂ) {S : Set (Matrix n n ℂ)} {e : Matrix n n ℂ} (he : e ∈ S)
    (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (hleft : ∀ x ∈ S, e * x = x) (hright : ∀ x ∈ S, x * e = x)
    (hinv : ∀ x ∈ S, ∃ y ∈ S, x * y = e) (hfin : (projectiveRay ℂ '' S).Finite)
    {V : Matrix n m ℂ} (hV : V ≠ 0) (hfix : ∀ x ∈ S, x * V = V)
    (hrep : ∀ x ∈ S, ∃ (y : Matrix n n K₀) (c : ℂ), x = c • y.map φ)
    {W : Matrix n m K₀} {μ : ℂ} (hVW : V = μ • W.map φ) :
    Nat.card S ≤ 3 ^ (finrank ℚ K₀ * Fintype.card n ^ 2) := by
  classical
  have hS : S.Finite := finite_of_fixed_rays hfin hV hfix
  -- every member has entries in the field
  have hμ : μ ≠ 0 := by
    rintro rfl
    exact hV (by rw [hVW, zero_smul])
  obtain ⟨i, j, hij⟩ : ∃ i j, W i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hV (by rw [hVW]; ext a b; simp [h a b])
  have hmem : ∀ x ∈ S, ∃ y : Matrix n n K₀, x = y.map φ := by
    intro x hx
    obtain ⟨y, c, rfl⟩ := hrep x hx
    have hfx := hfix _ hx
    rw [hVW, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul] at hfx
    have hent := congrFun (congrFun hfx i) j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hent
    have hent' : c * φ ((y * W) i j) = φ (W i j) := by
      have := hent
      rw [mul_comm c μ, mul_assoc] at this
      exact mul_left_cancel₀ hμ this
    have hyW : (y * W) i j ≠ 0 := by
      intro h0
      rw [h0, map_zero, mul_zero] at hent'
      exact hij (φ.injective (by rw [map_zero, ← hent']))
    have hc : c = φ (W i j / (y * W) i j) := by
      rw [map_div₀, ← hent', mul_div_assoc, div_self (by rwa [ne_eq, map_eq_zero]), mul_one]
    refine ⟨(W i j / (y * W) i j) • y, ?_⟩
    ext a b
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, hc]
  -- transport to matrices over the field
  set S' : Set (Matrix n n K₀) := {y | y.map φ ∈ S} with hS'
  have hφinj : Function.Injective (fun y : Matrix n n K₀ => y.map φ) := Matrix.map_injective φ.injective
  have himage : (fun y : Matrix n n K₀ => y.map φ) '' S' = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      obtain ⟨y, rfl⟩ := hmem x hx
      exact ⟨y, hx, rfl⟩
  obtain ⟨e', rfl⟩ := hmem e he
  have hS'fin : S'.Finite := hS.preimage hφinj.injOn
  have hcard : Nat.card S = Nat.card S' := by
    rw [← himage]
    exact Nat.card_image_of_injective hφinj S'
  rw [hcard]
  refine card_le_of_idempotent hS'fin (e := e') he ?_ ?_ ?_ ?_
  · intro x hx y hy
    show (x * y).map φ ∈ S
    rw [Matrix.map_mul]
    exact hmul _ hx _ hy
  · intro x hx
    apply hφinj
    show (e' * x).map φ = x.map φ
    rw [Matrix.map_mul]
    exact hleft _ hx
  · intro x hx
    apply hφinj
    show (x * e').map φ = x.map φ
    rw [Matrix.map_mul]
    exact hright _ hx
  · intro x hx
    obtain ⟨z, hz, hxz⟩ := hinv _ hx
    obtain ⟨z', rfl⟩ := hmem z hz
    refine ⟨z', hz, hφinj ?_⟩
    show (x * z').map φ = e'.map φ
    rw [Matrix.map_mul]
    exact hxz

end SymPlGH.Decision.GroupBound

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory Module SymPlGH.Decision.GroupBound
open scoped Matrix

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {K₀ : Type*} [Field K₀] [Algebra ℚ K₀] [FiniteDimensional ℚ K₀]

/-- The matrices of the products `τ ≫ τ'^*` of a family of maps. -/
def tupleProducts {A B : BimCat F} (𝒯 : Set (A ⟶ B)) : Set (Matrix A.bim.ι A.bim.ι ℂ) :=
  {x | ∃ τ ∈ 𝒯, ∃ τ' ∈ 𝒯, x = mat (τ ≫ adj τ')}

/-- **The normalized tuples at one line, one projection and one detector are at most `3 ^ (b t²)`** (Lemma 42.3): a
family `𝒯` of maps `A → B` with `τ τ^* = e`, `τ^* τ = f`, `e τ = τ = τ f`, whose products `τ τ'^*` fix a nonzero
insertion `ι` and generate a semigroup of matrices on finitely many rays with representatives over a number field `K₀`
of degree `b`, `ι` itself a multiple of a matrix over `K₀`, is finite with at most `3 ^ (b t²)` members,
`t = dim A`: the products form a finite group with identity `e` (`card_le_of_fixed_rays`), and `τ ↦ τ τ₀^*` is
injective since `(τ τ₀^*) τ₀ = τ f = τ`. -/
theorem ncard_le_of_tuples (φ : K₀ →+* ℂ) {A B I : BimCat F} (𝒯 : Set (A ⟶ B)) (e : A ⟶ A) (f : B ⟶ B)
    (he : ∀ τ ∈ 𝒯, τ ≫ adj τ = e) (hf : ∀ τ ∈ 𝒯, adj τ ≫ τ = f) (hτf : ∀ τ ∈ 𝒯, τ ≫ f = τ)
    (heτ : ∀ τ ∈ 𝒯, e ≫ τ = τ) (ι : I ⟶ A) (hι : ∀ τ ∈ 𝒯, ∀ τ' ∈ 𝒯, ι ≫ τ ≫ adj τ' = ι) (hι0 : ι ≠ 0)
    (hfin : (projectiveRay ℂ '' (Subsemigroup.closure (tupleProducts 𝒯) : Set (Matrix A.bim.ι A.bim.ι ℂ))).Finite)
    (hrep : ∀ x ∈ Subsemigroup.closure (tupleProducts 𝒯), ∃ (y : Matrix A.bim.ι A.bim.ι K₀) (c : ℂ),
      x = c • y.map φ)
    {W : Matrix A.bim.ι I.bim.ι K₀} {μ : ℂ} (hιW : mat ι = μ • W.map φ) :
    𝒯.Finite ∧ 𝒯.ncard ≤ 3 ^ (finrank ℚ K₀ * Fintype.card A.bim.ι ^ 2) := by
  classical
  rcases Set.eq_empty_or_nonempty 𝒯 with h0 | ⟨τ₀, hτ₀⟩
  · rw [h0, Set.ncard_empty]
    exact ⟨Set.finite_empty, Nat.zero_le _⟩
  set S := (Subsemigroup.closure (tupleProducts 𝒯) : Set (Matrix A.bim.ι A.bim.ι ℂ)) with hSdef
  have hadj_e : adj e = e := by rw [← he τ₀ hτ₀, adj_comp_bim', adj_adj_host]
  have hτe : ∀ τ ∈ 𝒯, adj τ ≫ e = adj τ := by
    intro τ hτ
    rw [← hadj_e, ← adj_comp_bim', heτ τ hτ]
  have hgen : ∀ τ ∈ 𝒯, ∀ τ' ∈ 𝒯, mat (τ ≫ adj τ') ∈ S := fun τ hτ τ' hτ' =>
    Subsemigroup.subset_closure ⟨τ, hτ, τ', hτ', rfl⟩
  have hmulS : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := fun x hx y hy => Subsemigroup.mul_mem _ hx hy
  -- identities, fixing, adjoints and inverses on the semigroup
  have hleft : ∀ x ∈ S, mat e * x = x := by
    intro x hx
    induction hx using Subsemigroup.closure_induction with
    | mem x hx =>
      obtain ⟨τ, hτ, τ', hτ', rfl⟩ := hx
      rw [← mat_comp, Category.assoc, hτe τ' hτ']
    | mul x y _ _ hx hy => rw [← Matrix.mul_assoc, hx]
  have hright : ∀ x ∈ S, x * mat e = x := by
    intro x hx
    induction hx using Subsemigroup.closure_induction with
    | mem x hx =>
      obtain ⟨τ, hτ, τ', hτ', rfl⟩ := hx
      rw [← mat_comp, ← Category.assoc, heτ τ hτ]
    | mul x y _ _ hx hy => rw [Matrix.mul_assoc, hy]
  have hfix : ∀ x ∈ S, x * mat ι = mat ι := by
    intro x hx
    induction hx using Subsemigroup.closure_induction with
    | mem x hx =>
      obtain ⟨τ, hτ, τ', hτ', rfl⟩ := hx
      rw [← mat_comp, hι τ hτ τ' hτ']
    | mul x y _ _ hx hy => rw [Matrix.mul_assoc, hy, hx]
  have hstar : ∀ x ∈ S, xᴴ ∈ S ∧ x * xᴴ = mat e := by
    intro x hx
    induction hx using Subsemigroup.closure_induction with
    | mem x hx =>
      obtain ⟨τ, hτ, τ', hτ', rfl⟩ := hx
      refine ⟨?_, ?_⟩
      · rw [← mat_adj, adj_comp_bim', adj_adj_host]
        exact hgen τ' hτ' τ hτ
      · rw [← mat_adj, ← mat_comp, adj_comp_bim', adj_adj_host]
        rw [Category.assoc, ← Category.assoc (adj τ), hf τ hτ, ← Category.assoc, hτf τ' hτ', he τ' hτ']
    | mul x y hx' hy' hx hy =>
      refine ⟨?_, ?_⟩
      · rw [Matrix.conjTranspose_mul]
        exact hmulS _ hy.1 _ hx.1
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc y, hy.2, ← Matrix.mul_assoc,
          hright x hx', hx.2]
  have heS : mat e ∈ S := by
    rw [← he τ₀ hτ₀]
    exact hgen τ₀ hτ₀ τ₀ hτ₀
  have hι0' : mat ι ≠ 0 := fun h => hι0 (mat_injective (by rw [h, mat_zero]))
  have hSfin : S.Finite := finite_of_fixed_rays hfin hι0' hfix
  have hcard := card_le_of_fixed_rays φ heS hmulS hleft hright
    (fun x hx => ⟨xᴴ, (hstar x hx).1, (hstar x hx).2⟩) hfin hι0' hfix hrep hιW
  rw [Nat.card_coe_set_eq] at hcard
  have hinj : Set.InjOn (fun τ => mat (τ ≫ adj τ₀)) 𝒯 := by
    intro τ hτ τ' hτ' h
    have h' : τ ≫ adj τ₀ = τ' ≫ adj τ₀ := mat_injective h
    have h2 := congrArg (· ≫ τ₀) h'
    simp only [Category.assoc, hf τ₀ hτ₀, hτf τ hτ, hτf τ' hτ'] at h2
    exact h2
  refine ⟨Set.Finite.of_finite_image (hSfin.subset ?_) hinj, le_trans (Set.ncard_le_ncard_of_injOn
    (fun τ => mat (τ ≫ adj τ₀)) (fun τ hτ => hgen τ hτ τ₀ hτ₀) hinj hSfin) hcard⟩
  rintro _ ⟨τ, hτ, rfl⟩
  exact hgen τ hτ τ₀ hτ₀

end SymPlGH.Evaluation.Odd.Chains.BimCat
