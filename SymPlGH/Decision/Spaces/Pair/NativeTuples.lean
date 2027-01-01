module

public import SymPlGH.Decision.Spaces.Pair.EmbeddedReference
public import SymPlGH.Decision.Spaces.Pair.LineSupports
public import SymPlGH.Decision.GroupBound.SubfieldMatrices

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tuple bound on twisted lines from native coordinates (Lemma 42.3 and Theorem 44.4)

See Lemma 42.3 (the tuple bound from the joins with one reference and the insertion) and Theorem 44.4
(`T_0^*T_u` is drawn by joining the full maps at their common output support; the single joins and the
insertion have representatives over `ℚ(ζ_h)`).

For a table on twisted lines over a chain datum realized by `G`, at the realized passages of objects `X` through the
words, when the passages and the products of two expressions on one line are realized actual maps (up to scale), the
actual maps have finitely many rays, and the realization has native coordinates in which every actual map reads as a
multiple of a matrix over a subfield `T`:

* `BimFunctor.beside`: the reading `(X ◁ U) μ` of a map `U` from a line into a realized object `Y` beside a realized
  object `X`, into the realization of `X ⊗ Y`;
* `BimFunctor.join_eq`: **the join of two passage tuples is the reading beside `X` of a realized actual map**,
  `t(U) t(U₀)^* = s (X ◁ U₀) μ G(Φ) μ^* (X ◁ U₀^*)`, when `U₀ U₀^* = c₀ h`, `h U = U` and the products `U₀^* U`,
  `U^* U₀` are realized actual maps up to scale;
* `BimFunctor.besideSet`: the readings beside `X` of the actual endomorphisms of `X ⊗ Y₀`, up to scale: closed under
  products when `U₀^* U₀` is a realized actual map up to scale (`besideSet_mul`), on finitely many rays
  (`besideSet_rays_finite`), with native representatives through `E = N (X ◁ U₀) μ` (`besideSet_rep`);
* `TwistLines.refRowData_of_native`: **the data of every row of the table from one reference**: the matrix `E`
  isometric up to the Gram scalar of the reference on the range of `X ◁ h`, the one-reference words on finitely many
  rays, the joins and one column of the insertion of the unit of `X` as multiples of matrices over `T`;
* `TwistLines.lineTuples_of_native`: **the tuple bound `a · 2^k · (3^(b t²))^j`** of the table at these passages, `b`
  the degree of `T`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Module SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.GroupBound
open SymPlGH.Evaluation.Odd (Structure.Passage)
open scoped Matrix ComplexOrder

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

private theorem adjWL (X : BimCat F) {Y Z : BimCat F} (f : Y ⟶ Z) : adj (X ◁ f) = X ◁ adj f :=
  bimMonoidalDagger.adjoint_whiskerLeft X f

private theorem adjWR {Y Z : BimCat F} (f : Y ⟶ Z) (X : BimCat F) : adj (f ▷ X) = adj f ▷ X :=
  bimMonoidalDagger.adjoint_whiskerRight f X

private theorem adjSmul {X Y : BimCat F} (a : ℂ) (f : X ⟶ Y) : adj (a • f) = (starRingEnd ℂ a) • adj f :=
  map_smulₛₗ (bimMonoidalDagger (F := F)).adjoint a f

private theorem adjZero {X Y : BimCat F} : adj (0 : X ⟶ Y) = 0 :=
  map_zero (bimMonoidalDagger (F := F)).adjoint

private theorem eq_zero_of_adj_comp {X Y : BimCat F} {U : X ⟶ Y} (h : adj U ≫ U = 0) : U = 0 := by
  have e := congrArg mat h
  rw [mat_comp, mat_adj, mat_zero] at e
  exact mat_injective ((Matrix.self_mul_conjTranspose_eq_zero.mp e).trans mat_zero.symm)

private theorem adj_mu_inv (G : BimFunctor d F) (X Y : C) : adj (G.μ X Y).inv = (G.μ X Y).hom := by
  rw [← G.μ_unitary, adj_adj_host]

namespace BimFunctor

variable (G : BimFunctor d F)

/-- The bimodule functor sends `f ▷ Z` to `G f ▷ G Z` conjugated by the tensor structure maps. -/
theorem map_whiskerRight_eq {X Y : C} (f : X ⟶ Y) (Z : C) :
    G.map f ▷ G.obj Z = (G.μ X Z).hom ≫ G.map (f ▷ Z) ≫ (G.μ Y Z).inv := by
  rw [G.map_whiskerRight']
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The image of an inverse left unitor is the inverse left unitor followed by the unit and the
    tensorator. -/
theorem map_leftUnitor_inv_eq (X : C) :
    G.map (λ_ X).inv = (λ_ (G.obj X)).inv ≫ G.ε.hom ▷ G.obj X ≫ (G.μ (𝟙_ C) X).hom :=
  (Functor.LaxMonoidal.left_unitality_inv (F := G.toFunctor) X).symm

/-- The image of an inverse right unitor is the inverse right unitor followed by the unit and the
    tensorator. -/
theorem map_rightUnitor_inv_eq (X : C) :
    G.map (ρ_ X).inv = (ρ_ (G.obj X)).inv ≫ G.obj X ◁ G.ε.hom ≫ (G.μ X (𝟙_ C)).hom :=
  (Functor.LaxMonoidal.right_unitality_inv (F := G.toFunctor) X).symm

/-- **The realized unit of an object passes a realized passage** when the unit passes the passage: `ξ ▷ W` then the
passage is `W ◁ ξ`, between the unitors. -/
theorem realize_insert {Xo W : C} (p : Structure.Passage d Xo W) (ξ₀ : 𝟙_ C ⟶ Xo)
    (h : ξ₀ ▷ W ≫ p.map = (λ_ W).hom ≫ (ρ_ W).inv ≫ W ◁ ξ₀) :
    (G.ε.hom ≫ G.map ξ₀) ▷ G.obj W ≫ (G.realizePassage p).map =
      (λ_ (G.obj W)).hom ≫ (ρ_ (G.obj W)).inv ≫ G.obj W ◁ (G.ε.hom ≫ G.map ξ₀) := by
  have hm := congrArg G.map h
  rw [G.map_comp, G.map_comp, G.map_comp, G.map_whiskerRight', G.map_whiskerLeft', G.map_leftUnitor,
    G.map_rightUnitor_inv_eq] at hm
  have key : G.map ξ₀ ▷ G.obj W ≫ (G.μ Xo W).hom ≫ G.map p.map =
      G.ε.inv ▷ G.obj W ≫ (λ_ (G.obj W)).hom ≫ (ρ_ (G.obj W)).inv ≫ G.obj W ◁ G.ε.hom ≫
        G.obj W ◁ G.map ξ₀ ≫ (G.μ W Xo).hom := by
    have e := congrArg (fun t => (G.μ (𝟙_ C) W).hom ≫ t) hm
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using e
  change (G.ε.hom ≫ G.map ξ₀) ▷ G.obj W ≫ (G.μ Xo W).hom ≫ G.map p.map ≫ (G.μ W Xo).inv = _
  rw [comp_whiskerRight, Category.assoc, reassoc_of% key]
  simp only [Iso.hom_inv_id, Category.comp_id, hom_inv_whiskerRight_assoc, MonoidalCategory.whiskerLeft_comp]

/-- **The reading of a map beside a realized object**: a map `U` from `L` into the realization of `Y`, beside the
realization of `Xo`, then the tensorator, into the realization of `Xo ⊗ Y`. -/
def beside (Xo : C) {L : BimCat F} {Y : C} (U : L ⟶ G.obj Y) : G.obj Xo ⊗ L ⟶ G.obj (Xo ⊗ Y) :=
  G.obj Xo ◁ U ≫ (G.μ Xo Y).hom

/-- The adjoint of a map placed beside `Xo` is the inverse tensorator followed by the whiskered
    adjoint. -/
theorem adj_beside (Xo : C) {L : BimCat F} {Y : C} (U : L ⟶ G.obj Y) :
    adj (G.beside Xo U) = (G.μ Xo Y).inv ≫ G.obj Xo ◁ adj U := by
  rw [beside, adj_comp_bim', G.μ_unitary, adjWL]

/-- A map placed beside `Xo` times its adjoint is the whiskered Gram map. -/
theorem beside_comp_adj (Xo : C) {L : BimCat F} {Y : C} (U : L ⟶ G.obj Y) :
    G.beside Xo U ≫ adj (G.beside Xo U) = G.obj Xo ◁ (U ≫ adj U) := by
  rw [adj_beside, beside, Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.whiskerLeft_comp]

/-- The mixed product of two maps placed beside `Xo` is the image of the whiskered mixed product. -/
theorem adj_comp_beside (Xo : C) {L : BimCat F} {Y Y' : C} (U : L ⟶ G.obj Y) (U' : L ⟶ G.obj Y')
    {A : Y ⟶ Y'} {a : ℂ} (hA : adj U ≫ U' = a • G.map A) :
    adj (G.beside Xo U) ≫ G.beside Xo U' = a • G.map (Xo ◁ A) := by
  rw [adj_beside, beside, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hA,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, G.map_whiskerLeft']

/-- **The join of two passage tuples is the reading beside the object of a realized map** (Lemma 42.3 and
Theorem 44.4, `T_0^*T_u` drawn by joining the full maps at their common output support): when `U₀ U₀^* = c₀ h`,
`h U = U` and `U₀^* U = a₁ G(A₁)`, `U^* U₀ = a₂ G(A₂)`, the join `t(U) t(U₀)^*` of the passage tuples at realized
passages `p`, `p₀` is `c₀⁻¹ a₁ a₂` times the reading beside the object of `(X ◁ A₁) p (A₂ ▷ X) p₀^*`. -/
theorem join_eq {Xo Y Y₀ : C} {L : BimCat F} (p : Structure.Passage d Xo Y) (p₀ : Structure.Passage d Xo Y₀)
    (U : L ⟶ G.obj Y) (U₀ : L ⟶ G.obj Y₀) {h : L ⟶ L} {c₀ : ℂ} (hU₀ : U₀ ≫ adj U₀ = c₀ • h) (hc₀ : c₀ ≠ 0)
    (hh : h ≫ U = U) {A₁ : Y₀ ⟶ Y} {a₁ : ℂ} (hA₁ : adj U₀ ≫ U = a₁ • G.map A₁)
    {A₂ : Y ⟶ Y₀} {a₂ : ℂ} (hA₂ : adj U ≫ U₀ = a₂ • G.map A₂) :
    passTuple bimMonoidalDagger (G.realizePassage p) U ≫ adj (passTuple bimMonoidalDagger (G.realizePassage p₀) U₀) =
      (c₀⁻¹ * (a₁ * a₂)) • (G.beside Xo U₀ ≫ G.map (Xo ◁ A₁ ≫ p.map ≫ A₂ ▷ Xo ≫ d.adjoint p₀.map) ≫
        adj (G.beside Xo U₀)) := by
  have hh' : h = c₀⁻¹ • (U₀ ≫ adj U₀) := by rw [hU₀, smul_smul, inv_mul_cancel₀ hc₀, one_smul]
  have hXU : G.obj Xo ◁ U = (c₀⁻¹ * a₁) • (G.obj Xo ◁ U₀ ≫ G.obj Xo ◁ G.map A₁) := by
    conv_lhs => rw [← hh, hh']
    rw [Linear.smul_comp, Category.assoc, hA₁, Linear.comp_smul, smul_smul, MonoidalLinear.whiskerLeft_smul,
      MonoidalCategory.whiskerLeft_comp]
  have hinner : G.obj Xo ◁ G.map A₁ ≫ (G.realizePassage p).map ≫ G.map A₂ ▷ G.obj Xo ≫
      adj (G.realizePassage p₀).map =
      (G.μ Xo Y₀).hom ≫ G.map (Xo ◁ A₁ ≫ p.map ≫ A₂ ▷ Xo ≫ d.adjoint p₀.map) ≫ (G.μ Xo Y₀).inv := by
    change G.obj Xo ◁ G.map A₁ ≫ ((G.μ Xo Y).hom ≫ G.map p.map ≫ (G.μ Y Xo).inv) ≫ G.map A₂ ▷ G.obj Xo ≫
      adj ((G.μ Xo Y₀).hom ≫ G.map p₀.map ≫ (G.μ Y₀ Xo).inv) = _
    rw [G.map_comp, G.map_comp, G.map_comp, G.map_whiskerLeft', G.map_whiskerRight', G.map_adjoint,
      adj_comp_bim', adj_comp_bim', adj_mu_inv G, G.μ_unitary]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  calc passTuple bimMonoidalDagger (G.realizePassage p) U ≫
        adj (passTuple bimMonoidalDagger (G.realizePassage p₀) U₀)
      = G.obj Xo ◁ U ≫ (G.realizePassage p).map ≫ (adj U ≫ U₀) ▷ G.obj Xo ≫ adj (G.realizePassage p₀).map ≫
          G.obj Xo ◁ adj U₀ := by
        simp only [passTuple, bimMonoidalDagger_adjoint, adj_comp_bim', adjWL, adjWR, adj_adj_host, Category.assoc,
          comp_whiskerRight]
    _ = (c₀⁻¹ * (a₁ * a₂)) • (G.obj Xo ◁ U₀ ≫ (G.obj Xo ◁ G.map A₁ ≫ (G.realizePassage p).map ≫
          G.map A₂ ▷ G.obj Xo ≫ adj (G.realizePassage p₀).map) ≫ G.obj Xo ◁ adj U₀) := by
        rw [hXU, hA₂, MonoidalLinear.smul_whiskerRight]
        simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc]
        first | refine congrArg (fun t => t • _) ?_ | congr 1
        ring
    _ = _ := by
        rw [hinner, adj_beside, beside]
        simp only [Category.assoc]

/-- **The join of two passage tuples vanishes** when `U^* U₀` does. -/
theorem join_zero {Xo Y Y₀ : C} {L : BimCat F} (p : Structure.Passage d Xo Y) (p₀ : Structure.Passage d Xo Y₀)
    (U : L ⟶ G.obj Y) (U₀ : L ⟶ G.obj Y₀) (hz : adj U ≫ U₀ = 0) :
    passTuple bimMonoidalDagger (G.realizePassage p) U ≫ adj (passTuple bimMonoidalDagger (G.realizePassage p₀) U₀) =
      0 := by
  simp only [passTuple, bimMonoidalDagger_adjoint, adj_comp_bim', adjWL, adjWR, adj_adj_host, Category.assoc]
  rw [← comp_whiskerRight_assoc, hz, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero,
    Limits.comp_zero]

variable (act) in
/-- **The readings beside an object of its actual endomorphisms**, up to scale: the matrices
`s (X ◁ U₀) μ G(Ψ) μ^* (X ◁ U₀^*)` for actual `Ψ` of `Xo ⊗ Y₀`. -/
def besideSet (Xo : C) {L : BimCat F} {Y₀ : C} (U₀ : L ⟶ G.obj Y₀) :
    Set (Matrix (G.obj Xo ⊗ L).bim.ι (G.obj Xo ⊗ L).bim.ι ℂ) :=
  {y | ∃ (s : ℂ) (Ψ : Xo ⊗ Y₀ ⟶ Xo ⊗ Y₀), Ψ ∈ act.actual ∧
    y = s • mat (G.beside Xo U₀ ≫ G.map Ψ ≫ adj (G.beside Xo U₀))}

/-- The readings beside an object are closed under products when `U₀^* U₀` is a realized actual map up to scale. -/
theorem besideSet_mul (Xo : C) {L : BimCat F} {Y₀ : C} (U₀ : L ⟶ G.obj Y₀) {A₃ : Y₀ ⟶ Y₀} {a₃ : ℂ}
    (hA₃ : adj U₀ ≫ U₀ = a₃ • G.map A₃) (hA₃a : A₃ ∈ act.actual) {x y : Matrix (G.obj Xo ⊗ L).bim.ι
      (G.obj Xo ⊗ L).bim.ι ℂ} (hx : x ∈ G.besideSet act Xo U₀) (hy : y ∈ G.besideSet act Xo U₀) :
    x * y ∈ G.besideSet act Xo U₀ := by
  obtain ⟨s₁, Ψ₁, hΨ₁, rfl⟩ := hx
  obtain ⟨s₂, Ψ₂, hΨ₂, rfl⟩ := hy
  refine ⟨s₁ * s₂ * a₃, Ψ₂ ≫ Xo ◁ A₃ ≫ Ψ₁,
    act.comp_mem hΨ₂ (act.comp_mem (act.whiskerLeft_mem Xo hA₃a) hΨ₁), ?_⟩
  have e := G.adj_comp_beside Xo U₀ U₀ hA₃
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mat_comp]
  have e2 : (G.beside Xo U₀ ≫ G.map Ψ₂ ≫ adj (G.beside Xo U₀)) ≫ G.beside Xo U₀ ≫ G.map Ψ₁ ≫
      adj (G.beside Xo U₀) = a₃ • (G.beside Xo U₀ ≫ G.map (Ψ₂ ≫ Xo ◁ A₃ ≫ Ψ₁) ≫ adj (G.beside Xo U₀)) := by
    simp only [Category.assoc]
    rw [← Category.assoc (adj (G.beside Xo U₀)), e, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
      G.map_comp, G.map_comp]
    simp only [Category.assoc]
  rw [e2, mat_smul, smul_smul]

/-- The readings beside an object lie on finitely many rays when the actual maps do. -/
theorem besideSet_rays_finite (hfin : ActualFiniteRays act) (Xo : C) {L : BimCat F} {Y₀ : C}
    (U₀ : L ⟶ G.obj Y₀) : (projectiveRay ℂ '' G.besideSet act Xo U₀).Finite := by
  let Φ : (Xo ⊗ Y₀ ⟶ Xo ⊗ Y₀) →ₗ[ℂ] Matrix (G.obj Xo ⊗ L).bim.ι (G.obj Xo ⊗ L).bim.ι ℂ :=
    { toFun := fun f => mat (G.beside Xo U₀ ≫ G.map f ≫ adj (G.beside Xo U₀))
      map_add' := fun f f' => by
        simp only [map_add, Preadditive.add_comp, Preadditive.comp_add, mat_add]
      map_smul' := fun a f => by
        simp only [map_smul, Linear.smul_comp, Linear.comp_smul, mat_smul, RingHom.id_apply] }
  refine (((hfin _ _).image (Submodule.map Φ)).union (Set.finite_singleton ⊥)).subset ?_
  rintro _ ⟨y, ⟨s, Ψ, hΨ, rfl⟩, rfl⟩
  by_cases hs : s = 0
  · right
    rw [hs, zero_smul, SymPlGH.projectiveRay_zero]
    rfl
  · rw [SymPlGH.projectiveRay_smul_nonzero ℂ _ hs]
    by_cases hf : Ψ = 0
    · right
      rw [hf, map_zero, Limits.zero_comp, Limits.comp_zero, mat_zero, SymPlGH.projectiveRay_zero]
      rfl
    · left
      exact ⟨ℂ ∙ Ψ, ⟨Ψ, hΨ, hf, rfl⟩, by
        rw [Submodule.map_span, Set.image_singleton]
        rfl⟩

/-- **The readings beside an object have native representatives** through `E = N (X ◁ U₀) μ`, `N` native coordinates
of `Xo ⊗ Y₀`, when `U₀^* U₀` is a realized actual map up to scale and the actual class is native. -/
theorem besideSet_rep {T : IntermediateField ℚ ℂ} {pins : Type} [Fintype pins] (Xo : C) {L : BimCat F} {Y₀ : C}
    (U₀ : L ⟶ G.obj Y₀) {A₃ : Y₀ ⟶ Y₀} {a₃ : ℂ} (hA₃ : adj U₀ ≫ U₀ = a₃ • G.map A₃) (hA₃a : A₃ ∈ act.actual)
    (N : Matrix pins (G.obj (Xo ⊗ Y₀)).bim.ι ℂ)
    (hN : ∀ Ψ : Xo ⊗ Y₀ ⟶ Xo ⊗ Y₀, Ψ ∈ act.actual → ScaledIn T (N * mat (G.map Ψ) * Nᴴ))
    {y : Matrix (G.obj Xo ⊗ L).bim.ι (G.obj Xo ⊗ L).bim.ι ℂ} (hy : y ∈ G.besideSet act Xo U₀) :
    ScaledIn T (N * mat (G.beside Xo U₀) * y * (N * mat (G.beside Xo U₀))ᴴ) := by
  obtain ⟨s, Ψ, hΨ, rfl⟩ := hy
  have e := G.adj_comp_beside Xo U₀ U₀ hA₃
  have e2 : adj (G.beside Xo U₀) ≫ (G.beside Xo U₀ ≫ G.map Ψ ≫ adj (G.beside Xo U₀)) ≫ G.beside Xo U₀ =
      (a₃ * a₃) • G.map (Xo ◁ A₃ ≫ Ψ ≫ Xo ◁ A₃) := by
    simp only [Category.assoc]
    rw [← Category.assoc (adj (G.beside Xo U₀)) (G.beside Xo U₀), e, Linear.smul_comp, Linear.comp_smul,
      Linear.comp_smul, smul_smul, G.map_comp, G.map_comp]
  have e3 : N * mat (G.beside Xo U₀) * (s • mat (G.beside Xo U₀ ≫ G.map Ψ ≫ adj (G.beside Xo U₀))) *
      (N * mat (G.beside Xo U₀))ᴴ = (s * (a₃ * a₃)) • (N * mat (G.map (Xo ◁ A₃ ≫ Ψ ≫ Xo ◁ A₃)) * Nᴴ) := by
    rw [Matrix.conjTranspose_mul, ← mat_adj, Matrix.mul_smul, Matrix.smul_mul]
    rw [show N * mat (G.beside Xo U₀) * mat (G.beside Xo U₀ ≫ G.map Ψ ≫ adj (G.beside Xo U₀)) *
        (mat (adj (G.beside Xo U₀)) * Nᴴ) =
        N * mat (adj (G.beside Xo U₀) ≫ (G.beside Xo U₀ ≫ G.map Ψ ≫ adj (G.beside Xo U₀)) ≫ G.beside Xo U₀) * Nᴴ by
      simp only [mat_comp, Matrix.mul_assoc]]
    rw [e2, mat_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [e3]
  exact (hN _ (act.comp_mem (act.whiskerLeft_mem Xo hA₃a) (act.comp_mem hΨ (act.whiskerLeft_mem Xo hA₃a)))).smul _

/-- **Native coordinates of a realization**: an isometry of the realization of every object into coordinates of its
own. -/
structure NativeCoords where
  /-- The native coordinates of an object. -/
  pins : C → Type
  [fin : ∀ Y, Fintype (pins Y)]
  /-- The isometry of the realization of an object into its native coordinates. -/
  N : ∀ Y, Matrix (pins Y) (G.obj Y).bim.ι ℂ
  iso : ∀ Y, (N Y)ᴴ * N Y = 1

attribute [instance] NativeCoords.fin

variable {G}

/-- **An actual class is native for coordinates of a realization**: every actual map, read through the coordinates of
its two objects, is a multiple of a matrix over `T`. -/
def NativeCoords.Native (Nc : G.NativeCoords) (T : IntermediateField ℚ ℂ) (act : ActualClass d) : Prop :=
  ∀ {Y Y' : C} (f : Y ⟶ Y'), f ∈ act.actual → ScaledIn T (Nc.N Y' * mat (G.map f) * (Nc.N Y)ᴴ)

end BimFunctor

namespace TwistLines

variable {D : ChainData d act} {G : BimFunctor d F} (Tl : TwistLines D G)
  {m : ℕ} {ll : Fin m → Tl.Gl} {lw : Fin m → List Bool}
  {lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ G.obj (D.wordObj (lw i))}

/-- **The products of two expressions on one line are realized actual maps up to scale** (Theorem 44.4). -/
def RealMixed : Prop :=
  ∀ (g : Tl.Gl) (e e' : LineExpr (Tl.lineData m ll lw lst) g), adj e'.ev ≫ e.ev = 0 ∨
    ∃ (A : D.wordObj e'.wd ⟶ D.wordObj e.wd) (c : ℂ), A ∈ act.actual ∧ adj e'.ev ≫ e.ev = c • G.map A

variable {Ξ : Type} {Xo : Ξ → C}

/-- **The data of every row of the table from one reference** (Lemma 42.3 and Theorem 44.4), at the realized passages of
objects through the words: at a nonzero supporting projection `h` with an expression `U₀`, `U₀ U₀^* = c₀ h`, the
reference tuple of `U₀`, the matrix `E = N (X ◁ U₀) μ` through the native coordinates of `X ⊗ w₀` (isometric up to
`c₀` on the range of `X ◁ h`), the one-reference words on finitely many rays (`besideSet_rays_finite`), the joins with
the reference and one column of the insertion of the realized unit of `X` as multiples of matrices over `T`. -/
theorem refRowData_of_native {T : IntermediateField ℚ ℂ} [FiniteDimensional ℚ T] (Nc : G.NativeCoords)
    (hN : Nc.Native T act) (hfin : ActualFiniteRays act)
    (hmix : Tl.RealMixed (m := m) (ll := ll) (lw := lw) (lst := lst))
    (r : ∀ x w, Structure.Passage d (Xo x) (D.wordObj w)) (hr : ∀ x w, (r x w).map ∈ act.actual)
    (ξ₀ : ∀ x, 𝟙_ C ⟶ Xo x) (hξa : ∀ x, ξ₀ x ∈ act.actual) (ρu : ∀ x, Xo x ⟶ 𝟙_ C)
    (hρu : ∀ x, ξ₀ x ≫ ρu x = 𝟙 _) (g : Tl.Gl) (h : lineObj F (Tl.aut g) ⟶ lineObj F (Tl.aut g)) (x : Ξ)
    (hs : LineSupport (Tl.lineData m ll lw lst) g h) (h0 : h ≠ 0) :
    WordPassages.RefRowData (Xs := fun x => Tl.wordPassages (lst := lst) (r x)) (algebraMap T ℂ) g h x
      (G.ε.hom ≫ G.map (ξ₀ x)) := by
  classical
  obtain ⟨e₀, c₀, hU₀, hh₀, -, hc₀⟩ := hs
  obtain ⟨A₃, a₃, hA₃a, hA₃⟩ := (hmix g e₀ e₀).resolve_left fun h1 => h0 (by
    have h6 : c₀ • h = 0 := by rw [← hU₀, eq_zero_of_adj_comp h1, Limits.zero_comp]
    exact (smul_eq_zero.mp h6).resolve_left hc₀)
  set Y₀ : C := Xo x ⊗ D.wordObj e₀.wd with hY₀
  set κ := G.beside (Xo x) e₀.ev with hκ
  set E : Matrix (Nc.pins Y₀) (G.obj (Xo x) ⊗ lineObj F (Tl.aut g)).bim.ι ℂ := Nc.N Y₀ * mat κ with hE
  have hNY : ∀ Ψ : Xo x ⊗ D.wordObj e₀.wd ⟶ Xo x ⊗ D.wordObj e₀.wd, Ψ ∈ act.actual →
      ScaledIn T (Nc.N Y₀ * mat (G.map Ψ) * (Nc.N Y₀)ᴴ) := fun Ψ hΨ => hN Ψ hΨ
  -- the joins with the reference are readings beside the object
  have hjoin : ∀ t ∈ WordPassages.rowTuples (fun x => Tl.wordPassages (lst := lst) (r x)) g h x,
      mat (t ≫ adj (c₀⁻¹ • WordPassages.lineTuple (Tl.wordPassages (lst := lst) (r x)) e₀.ev)) ∈
        G.besideSet act (Xo x) e₀.ev := by
    rintro _ ⟨e, c, -, hh, -, rfl⟩
    by_cases hz : adj e.ev ≫ e₀.ev = 0
    · refine ⟨0, 𝟙 _, act.id_mem _, ?_⟩
      change mat ((c⁻¹ • passTuple bimMonoidalDagger (G.realizePassage (r x e.wd)) e.ev) ≫
        adj (c₀⁻¹ • passTuple bimMonoidalDagger (G.realizePassage (r x e₀.wd)) e₀.ev)) = _
      rw [Linear.smul_comp, adjSmul, Linear.comp_smul, G.join_zero (r x e.wd) (r x e₀.wd) e.ev e₀.ev hz, smul_zero,
        smul_zero, zero_smul, mat_zero]
    obtain ⟨A₁, a₁, hA₁a, hA₁⟩ := (hmix g e e₀).resolve_left fun h1 => hz (by
      have h2 := congrArg adj h1
      rwa [adj_comp_bim', adj_adj_host, adjZero] at h2)
    obtain ⟨A₂, a₂, hA₂a, hA₂⟩ := (hmix g e₀ e).resolve_left hz
    have hj := G.join_eq (r x e.wd) (r x e₀.wd) e.ev e₀.ev hU₀ hc₀ hh hA₁ hA₂
    refine ⟨c⁻¹ * (starRingEnd ℂ c₀⁻¹) * (c₀⁻¹ * (a₁ * a₂)), _,
      act.comp_mem (act.whiskerLeft_mem _ hA₁a) (act.comp_mem (hr x e.wd)
        (act.comp_mem (act.whiskerRight_mem _ hA₂a) (act.adjoint_mem (hr x e₀.wd)))), ?_⟩
    change mat ((c⁻¹ • passTuple bimMonoidalDagger (G.realizePassage (r x e.wd)) e.ev) ≫
      adj (c₀⁻¹ • passTuple bimMonoidalDagger (G.realizePassage (r x e₀.wd)) e₀.ev)) = _
    rw [Linear.smul_comp, adjSmul, Linear.comp_smul, hj, smul_smul, smul_smul, mat_smul]
  refine ⟨Nc.pins Y₀, inferInstance, inferInstance, E, c₀, hc₀, ?_,
    c₀⁻¹ • WordPassages.lineTuple (Tl.wordPassages (lst := lst) (r x)) e₀.ev, ⟨e₀, c₀, hU₀, hh₀, hc₀, rfl⟩, ?_, ?_, ?_⟩
  · -- `E` is isometric up to `c₀` on the range of `X ◁ h`
    have hEE : Eᴴ * E = c₀ • mat (G.obj (Xo x) ◁ h) := by
      rw [hE, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Nc.N Y₀)ᴴ, Nc.iso, Matrix.one_mul,
        ← mat_adj, ← mat_comp, hκ, G.beside_comp_adj, hU₀, MonoidalLinear.whiskerLeft_smul, mat_smul]
    change Eᴴ * E * mat (G.obj (Xo x) ◁ h) = c₀ • mat (G.obj (Xo x) ◁ h)
    rw [hEE, Matrix.smul_mul, ← mat_comp, ← MonoidalCategory.whiskerLeft_comp, idem_of_gram hU₀ hh₀ hc₀]
  · -- the one-reference words lie on finitely many rays
    refine (G.besideSet_rays_finite hfin (Xo x) e₀.ev).subset (Set.image_mono ?_)
    let Sb : Subsemigroup (Matrix (G.obj (Xo x) ⊗ lineObj F (Tl.aut g)).bim.ι
        (G.obj (Xo x) ⊗ lineObj F (Tl.aut g)).bim.ι ℂ) :=
      ⟨G.besideSet act (Xo x) e₀.ev, fun hx hy => G.besideSet_mul (Xo x) e₀.ev hA₃ hA₃a hx hy⟩
    have hle : BimCat.referenceWords (WordPassages.rowTuples (fun x => Tl.wordPassages (lst := lst) (r x)) g h x)
        (c₀⁻¹ • WordPassages.lineTuple (Tl.wordPassages (lst := lst) (r x)) e₀.ev) ≤ Sb := by
      refine Subsemigroup.closure_le.mpr ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hjoin t ht
    exact hle
  · -- the joins with the reference have native representatives
    intro t ht
    exact scaledIn_iff_map.mp (G.besideSet_rep (Xo x) e₀.ev hA₃ hA₃a (Nc.N Y₀) hNY (hjoin t ht))
  · -- one column of the insertion has a native representative
    set ξ : 𝟙_ (BimCat F) ⟶ G.obj (Xo x) := G.ε.hom ≫ G.map (ξ₀ x) with hξdef
    set ι : lineObj F (Tl.aut g) ⟶ G.obj (Xo x) ⊗ lineObj F (Tl.aut g) :=
      h ≫ (λ_ (lineObj F (Tl.aut g))).inv ≫ ξ ▷ lineObj F (Tl.aut g) with hι
    obtain ⟨Θ, hΘ⟩ : ∃ Θ : D.wordObj e₀.wd ⟶ Xo x ⊗ D.wordObj e₀.wd,
        Θ = (λ_ (D.wordObj e₀.wd)).inv ≫ ξ₀ x ▷ D.wordObj e₀.wd := ⟨_, rfl⟩
    have hΘa : Θ ∈ act.actual := by
      rw [hΘ]
      refine act.comp_mem ?_ (act.whiskerRight_mem _ (hξa x))
      rw [← d.adjoint_leftUnitor]
      exact act.adjoint_mem (act.leftUnitor_mem _)
    have hικ : ι ≫ κ = e₀.ev ≫ G.map Θ := by
      rw [hι, hκ, BimFunctor.beside, hΘ, G.map_comp, G.map_leftUnitor_inv_eq, G.map_whiskerRight', hξdef]
      simp only [Category.assoc]
      rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, reassoc_of% hh₀, comp_whiskerRight]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have hM : ScaledIn T (E * mat ι * (mat ι)ᴴ * Eᴴ) := by
      have e1 : E * mat ι * (mat ι)ᴴ * Eᴴ = a₃ • (Nc.N Y₀ * mat (G.map (d.adjoint Θ ≫ A₃ ≫ Θ)) * (Nc.N Y₀)ᴴ) := by
        have e2 : adj (ι ≫ κ) ≫ ι ≫ κ = a₃ • G.map (d.adjoint Θ ≫ A₃ ≫ Θ) := by
          rw [hικ, adj_comp_bim', Category.assoc, ← Category.assoc (adj e₀.ev), hA₃, Linear.smul_comp,
            Linear.comp_smul, G.map_comp, G.map_comp, G.map_adjoint]
        rw [hE, Matrix.conjTranspose_mul, ← mat_adj, ← mat_adj]
        rw [show Nc.N Y₀ * mat κ * mat ι * mat (adj ι) * (mat (adj κ) * (Nc.N Y₀)ᴴ) =
            Nc.N Y₀ * mat (adj (ι ≫ κ) ≫ ι ≫ κ) * (Nc.N Y₀)ᴴ by
          rw [adj_comp_bim' ι κ]
          simp only [mat_comp, Matrix.mul_assoc]]
        rw [e2, mat_smul, Matrix.mul_smul, Matrix.smul_mul]
      rw [e1]
      exact (hNY _ (act.comp_mem (act.adjoint_mem hΘa) (act.comp_mem hA₃a hΘa))).smul _
    have hEι : E * mat ι ≠ 0 := by
      intro h1
      have h2 : mat (ι ≫ κ) = 0 := by
        have h3 : (Nc.N Y₀)ᴴ * (Nc.N Y₀ * mat (ι ≫ κ)) = 0 := by
          rw [mat_comp, ← Matrix.mul_assoc (Nc.N Y₀) (mat κ) (mat ι), ← hE, h1, Matrix.mul_zero]
        rwa [← Matrix.mul_assoc, Nc.iso, Matrix.one_mul] at h3
      have h4 : e₀.ev = 0 := by
        have h5 : e₀.ev ≫ G.map (Θ ≫ ρu x ▷ D.wordObj e₀.wd ≫ (λ_ (D.wordObj e₀.wd)).hom) = e₀.ev := by
          rw [hΘ, Category.assoc, ← Category.assoc (ξ₀ x ▷ D.wordObj e₀.wd), ← comp_whiskerRight, hρu,
            id_whiskerRight, Category.id_comp, Iso.inv_hom_id, G.map_id, Category.comp_id]
        rw [← h5, G.map_comp, ← Category.assoc, ← hικ, mat_injective (h2.trans mat_zero.symm),
          Limits.zero_comp]
      apply h0
      have h6 : c₀ • h = 0 := by rw [← hU₀, h4, Limits.zero_comp]
      exact (smul_eq_zero.mp h6).resolve_left hc₀
    obtain ⟨col, hcol0, hcol⟩ := hM.exists_col hEι
    refine ⟨col, fun h1 => hcol0 (by rw [show mat ι * col = 0 from h1, Matrix.mul_zero]), ?_⟩
    exact scaledIn_iff_map.mp hcol

/-- **The tuple bound of the table on twisted lines from native coordinates** (Lemma 42.3 and Theorem 44.4): at the
realized passages of objects `Xo x` through the words, actual maps, whose units are actual with retractions and pass
the passages, when the products of two expressions on one line are realized actual maps up to scale, the actual maps
have finitely many rays and read in native coordinates as multiples of matrices over a subfield `T` of degree `b`,
the projections `U U^†` intertwine the passages, and the lines are at most `a`, the passages at most `j`, the
dimension of the reference at most `k` and the realized `X ⊗ L` of dimension at most `t`, the tuples of the nonzero
expressions lie in a list of length at most `a · 2^k · (3^(b t²))^j`. -/
theorem lineTuples_of_native {T : IntermediateField ℚ ℂ} [FiniteDimensional ℚ T] (Nc : G.NativeCoords)
    (hN : Nc.Native T act) (hfin : ActualFiniteRays act)
    (hmix : Tl.RealMixed (m := m) (ll := ll) (lw := lw) (lst := lst))
    [Fintype Ξ] [Fintype Tl.Gl] (r : ∀ x w, Structure.Passage d (Xo x) (D.wordObj w))
    (hr : ∀ x w, (r x w).map ∈ act.actual) (ξ₀ : ∀ x, 𝟙_ C ⟶ Xo x) (hξa : ∀ x, ξ₀ x ∈ act.actual)
    (ρu : ∀ x, Xo x ⟶ 𝟙_ C) (hρu : ∀ x, ξ₀ x ≫ ρu x = 𝟙 _)
    (hξ : ∀ x w, ξ₀ x ▷ D.wordObj w ≫ (r x w).map = (λ_ (D.wordObj w)).hom ≫ (ρ_ (D.wordObj w)).inv ≫
      D.wordObj w ◁ ξ₀ x)
    (proj : WordPassages.LineProj (fun x => Tl.wordPassages (lst := lst) (r x)))
    {a k j t : ℕ} (ha : Fintype.card Tl.Gl ≤ a) (hk : F.k ≤ k) (hj : Fintype.card Ξ ≤ j)
    (ht : ∀ (g : Tl.Gl) (x : Ξ), Fintype.card (G.obj (Xo x) ⊗ lineObj F (Tl.aut g)).bim.ι ≤ t) :
    WordPassages.LineTuples (fun x => Tl.wordPassages (lst := lst) (r x))
      (a * 2 ^ k * (3 ^ (finrank ℚ T * t ^ 2)) ^ j) :=
  WordPassages.lineTuples_of_supports_ref_emb (algebraMap T ℂ) proj ha hj
    (fun g => ⟨(Tl.lineSupports_finite_ncard g).1,
      (Tl.lineSupports_finite_ncard g).2.trans (Nat.pow_le_pow_right (by norm_num) hk)⟩) ht
    (fun x => G.ε.hom ≫ G.map (ξ₀ x)) (fun x w => G.realize_insert (r x w) (ξ₀ x) (hξ x w))
    (fun g h x hs h0 => Tl.refRowData_of_native Nc hN hfin hmix r hr ξ₀ hξa ρu hρu g h x hs h0)

end TwistLines

end SymPlGH.Decision.Spaces.Pair
