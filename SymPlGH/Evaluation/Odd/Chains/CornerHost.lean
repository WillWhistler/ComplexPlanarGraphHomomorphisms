module

public import SymPlGH.Evaluation.Odd.Chains.PsiCorner

/-!
# The corner chart from a host chart (Lemma 15.16)

See Lemma 15.16 (`F(Z_R)` is the sum over the right positions `j` of the `E_(z^R_j)`; the seed
gauge `u : D → pP`; with `e := l p`, `eP = Pe = e calA` and `eQ = Qe = e calD`; `z_c E_s z_c = Φ_s(calA_c ⊗_K calD_c)`)
and Section 44.

On the inputs of Lemma 15.16, at the position `c₀ = (l, p)` of the two shores (`l = z^L_{c₀.1}`, `p = z^R_{c₀.2}`,
`e = l p`):

* `SupportPairPre.CornerChart.ofHost`: **the corner chart from a host chart**. The data: a unitary `ζ : A ⊗ B → Z`; a map
  `j_P : P → A`, isometric from the corner `pP` onto `pA`, with `p` central in `A`, and a map `j_Q : Q → B`, isometric
  from the corner `lQ` onto a subobject of `B` whose cut by `p` is the corner `e B e`, with `l` central in `A`; both
  carrying the units of the probes to the cut units of `A` and `B`; and for each realization `Y Yᵛ` a partial
  isometry `G : Z → Y Yᵛ` from `pZ` onto the corner `p Y Yᵛ p`, carrying the unit `ζ (u_A ⊗ u_B)` to a nonzero
  multiple of the cut coevaluation. Then `χ = (j_P ⊗ j_Q) ζ G` is unitary from the cut of `P Q` at `c₀` onto the cut
  of `Y Yᵛ` at `c₀`: on `P Q` the cut by `e` is the product of the corners `pP` and `lQ`, all four positions being
  central in both probes, and on `A B` the product of the ranges of `j_P` and `j_Q` is the cut by `e`;
* `WireData.coevRetract`, `WireData.coev_coevRetract`: the coevaluation of `Y Yᵛ` bent along the seed is the seed,
  so the bend followed by the adjoint of the seed is a retraction of the coevaluation.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- A unit endomorphism commuting with `X` acts equally on the left and the right. -/
theorem lact_eq_ract_of {z : 𝟙_ C ⟶ 𝟙_ C} {X : C} (h : UnitCommutes z X) : lact z X = ract z X := h

/-- Composites of unit endomorphisms commuting with `X` commute with `X`. -/
theorem unitCommutes_comp_of {z z' : 𝟙_ C ⟶ 𝟙_ C} {X : C} (h : UnitCommutes z X) (h' : UnitCommutes z' X) :
    UnitCommutes (z ≫ z') X := by
  show lact (z ≫ z') X = ract (z ≫ z') X
  rw [← lact_comp, ← ract_comp, lact_eq_ract_of h, lact_eq_ract_of h']

/-- The two-sided cut by unit endomorphisms is natural. -/
theorem cut2_natural (z z' : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) : cut2 z z' X ≫ f = f ≫ cut2 z z' Y := by
  unfold cut2
  rw [Category.assoc, ract_natural, ← Category.assoc, lact_natural, Category.assoc]

/-- The tensor of two scalars of the unit is their product. -/
theorem leftUnitor_inv_tensorHom_scalar (z z' : 𝟙_ C ⟶ 𝟙_ C) :
    (λ_ (𝟙_ C)).inv ≫ (z ⊗ₘ z') = (z' ≫ z) ≫ (λ_ (𝟙_ C)).inv := by
  rw [MonoidalCategory.tensorHom_def', ← Category.assoc, ← leftUnitor_inv_naturality, Category.assoc,
    unitors_inv_equal, ← rightUnitor_inv_naturality, Category.assoc]

/-- The left unitor carries the product of two scalars after two maps out of the unit to the scalars first. -/
theorem leftUnitor_inv_tensorHom_comp (z z' : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : 𝟙_ C ⟶ X) (g : 𝟙_ C ⟶ Y) :
    (λ_ (𝟙_ C)).inv ≫ ((z ≫ f) ⊗ₘ (z' ≫ g)) = (z' ≫ z) ≫ (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) := by
  rw [← tensorHom_comp_tensorHom, ← Category.assoc, leftUnitor_inv_tensorHom_scalar, Category.assoc]

/-- **The cut of a product by central scalars**: for `z` central in `A`, the product of the left cut by `z` on `A`
with a map `g` of `B` is `g` after the left cut by `z` on `B`. -/
theorem lact_tensorHom_of_central {z : 𝟙_ C ⟶ 𝟙_ C} {A B : C} (hz : UnitCommutes z A) (g : B ⟶ B) :
    lact z A ⊗ₘ g = A ◁ (lact z B ≫ g) := by
  rw [MonoidalCategory.tensorHom_def, lact_eq_ract_of hz, ← whiskerLeft_lact, MonoidalCategory.whiskerLeft_comp]

/-- **The two-sided cut of a product with a central left factor** is the cut of the right factor. -/
theorem whiskerLeft_cut2_of_central {z : 𝟙_ C ⟶ 𝟙_ C} {A B : C} (hz : UnitCommutes z A) :
    A ◁ cut2 z z B = cut2 z z (A ⊗ B) := by
  unfold cut2
  rw [MonoidalCategory.whiskerLeft_comp, whiskerLeft_lact, ← ract_tensor, ← lact_eq_ract_of hz, ← lact_tensor]

/-- **The cut of `P Q` by `e = l p` is the product of the corners `pP` and `lQ`** when the four positions are
central in both factors. -/
theorem lact_tensorHom_corner {l p : 𝟙_ C ⟶ 𝟙_ C} {P Q : C} (hlP : UnitCommutes l P) (hpP : UnitCommutes p P)
    (hlQ : UnitCommutes l Q) (hpQ : UnitCommutes p Q) (hll : l ≫ l = l) (hpp : p ≫ p = p) :
    lact p (P ⊗ Q) ≫ (lact p P ⊗ₘ lact l Q) = cut2 (l ≫ p) (l ≫ p) (P ⊗ Q) := by
  have hcomm : p ≫ l = l ≫ p := ChainData.unit_scalar_comm p l
  have hee : (l ≫ p) ≫ (l ≫ p) = l ≫ p := by
    rw [Category.assoc, ← Category.assoc p l p, hcomm, Category.assoc, hpp, ← Category.assoc, hll]
  have hs : p ≫ (p ≫ l) = l ≫ p := by rw [← Category.assoc, hpp, hcomm]
  have hl : lact p (P ⊗ Q) ≫ (lact p P ⊗ₘ lact l Q) = lact (l ≫ p) P ▷ Q := by
    rw [MonoidalCategory.tensorHom_def, whiskerLeft_lact, ← lact_eq_ract_of hlP, lact_tensor,
      ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight, lact_comp, lact_comp, hs]
  have hr : cut2 (l ≫ p) (l ≫ p) (P ⊗ Q) = lact (l ≫ p) P ▷ Q := by
    unfold cut2
    rw [lact_tensor, ract_tensor, ← lact_eq_ract_of (unitCommutes_comp_of hlQ hpQ), whiskerLeft_lact,
      ← lact_eq_ract_of (unitCommutes_comp_of hlP hpP), ← MonoidalCategory.comp_whiskerRight, lact_comp, hee]
  rw [hl, hr]

/-- **The cut by `p` of the two-sided cut by `l`** of an object on which `p` is central is the two-sided cut by
`e = l p`. -/
theorem lact_cut2_of_central {l p : 𝟙_ C ⟶ 𝟙_ C} {B : C} (hpB : UnitCommutes p B) (hpp : p ≫ p = p) :
    lact p B ≫ cut2 l l B = cut2 (l ≫ p) (l ≫ p) B := by
  have h1 : lact p B ≫ lact l B = lact l B ≫ lact p B := by
    rw [lact_comp, lact_comp, ChainData.unit_scalar_comm p l]
  have h2 : lact p B ≫ ract l B = ract l B ≫ lact p B := lact_natural p (ract l B)
  have h2' : ract l B ≫ lact p B = lact p B ≫ ract l B := h2.symm
  unfold cut2
  calc lact p B ≫ lact l B ≫ ract l B = lact l B ≫ ract l B ≫ lact p B := by
        rw [← Category.assoc, h1, Category.assoc, h2]
    _ = lact l B ≫ ract l B ≫ lact p B ≫ lact p B := by rw [lact_comp, hpp]
    _ = lact l B ≫ lact p B ≫ ract l B ≫ lact p B := by rw [reassoc_of% h2']
    _ = lact (l ≫ p) B ≫ ract (l ≫ p) B := by
        rw [← Category.assoc, lact_comp, ← ract_comp, ← lact_eq_ract_of hpB]

/-- The adjoint of the inverse left unitor is the left unitor. -/
theorem adjoint_leftUnitor_inv_of (X : C) : d.adjoint (λ_ X).inv = (λ_ X).hom := by
  rw [← d.adjoint_leftUnitor X, d.adjoint_adjoint]

/-- The adjoint of the inverse right unitor is the right unitor. -/
theorem adjoint_rightUnitor_inv_of (X : C) : d.adjoint (ρ_ X).inv = (ρ_ X).hom := by
  rw [← d.adjoint_rightUnitor X, d.adjoint_adjoint]

/-- The adjoint of the inverse associator is the associator. -/
theorem adjoint_associator_inv_of (X Y Z : C) : d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := by
  rw [← d.adjoint_associator X Y Z, d.adjoint_adjoint]

namespace EndAlgebra.FrobeniusProbe.WireData

variable (Wi : WireData d)

end EndAlgebra.FrobeniusProbe.WireData

namespace ReadWords

variable {act' : ActualClass d} {I : SupportPairPre d act'}

/-- **The corner chart from a host chart** (Lemma 15.16): at the position `c₀ = (l, p)`,
maps `j_P : P → A`, `j_Q : Q → B` from the corners of the probes, a unitary `ζ : A ⊗ B → Z` and partial isometries
`G : Z → Y Yᵛ` from `pZ` onto the corners `p Y Yᵛ p`, carrying the unit of `Z` to nonzero multiples of the cut
coevaluations, give the chart `χ = (j_P ⊗ j_Q) ζ G`, unitary from the cut of `P Q` onto the cut of `Y Yᵛ`. -/
def SupportPairPre.CornerChart.ofHost (c₀ : Fin I.hL × Fin I.hR) {A B Z : C} (ζ : A ⊗ B ⟶ Z)
    (hζ : ζ ≫ d.adjoint ζ = 𝟙 _) (hζ' : d.adjoint ζ ≫ ζ = 𝟙 _) (uA : 𝟙_ C ⟶ A) (uB : 𝟙_ C ⟶ B)
    (hpA : UnitCommutes (I.zR c₀.2) A) (hlA : UnitCommutes (I.zL c₀.1) A)
    (jProgram : I.left.probe.obj ⟶ A) (hjP : jProgram ≫ d.adjoint jProgram = lact (I.zR c₀.2) _)
    (hjP' : d.adjoint jProgram ≫ jProgram = lact (I.zR c₀.2) _) (hjPu : I.left.probe.unit ≫ jProgram = I.zR c₀.2 ≫ uA)
    (jQ : I.right.probe.obj ⟶ B) (hjQ : jQ ≫ d.adjoint jQ = lact (I.zL c₀.1) _)
    (hjQ' : lact (I.zR c₀.2) _ ≫ d.adjoint jQ ≫ jQ = cut2 (I.pos c₀) (I.pos c₀) _)
    (hjQu : I.right.probe.unit ≫ jQ = I.zL c₀.1 ≫ uB)
    (G : ∀ b : Bool, Z ⟶ I.Wi.letter b ⊗ I.Wi.letter (!b))
    (hG : ∀ b, G b ≫ d.adjoint (G b) = lact (I.zR c₀.2) _)
    (hG' : ∀ b, d.adjoint (G b) ≫ G b = I.Wi.outerCut b (I.zR c₀.2) (I.zR c₀.2))
    (t : Bool → ℂ) (ht : ∀ b, t b ≠ 0)
    (hGu : ∀ b, ((λ_ (𝟙_ C)).inv ≫ (uA ⊗ₘ uB) ≫ ζ) ≫ G b =
      t b • (I.Wi.coev b ≫ I.Wi.outerCut b (I.zR c₀.2) (I.zR c₀.2))) :
    I.CornerChart c₀ where
  χ b := (jProgram ⊗ₘ jQ) ≫ ζ ≫ G b
  κ := 1
  κ_pos := one_pos
  iso_left b := by
    have hll : I.zL c₀.1 ≫ I.zL c₀.1 = I.zL c₀.1 := by rw [I.zL_idem]; simp
    have hpp : I.zR c₀.2 ≫ I.zR c₀.2 = I.zR c₀.2 := by rw [I.zR_idem]; simp
    rw [Complex.ofReal_one, one_smul, d.adjoint_comp, d.adjoint_comp, ReadWords.adjoint_tensorHom']
    simp only [Category.assoc]
    rw [← Category.assoc (G b), hG b, ← Category.assoc ζ, ← lact_natural, Category.assoc,
      ← Category.assoc ζ, hζ, Category.id_comp, ← Category.assoc, ← lact_natural, Category.assoc,
      tensorHom_comp_tensorHom, hjP, hjQ]
    exact lact_tensorHom_corner (I.left.own_commute c₀.1) (I.left.opp_commute c₀.2)
      (I.right.opp_commute c₀.1) (I.right.own_commute c₀.2) hll hpp
  iso_right b := by
    have hpp : I.zR c₀.2 ≫ I.zR c₀.2 = I.zR c₀.2 := by rw [I.zR_idem]; simp
    have hpe : I.zR c₀.2 ≫ I.pos c₀ = I.pos c₀ := by
      show I.zR c₀.2 ≫ I.zL c₀.1 ≫ I.zR c₀.2 = I.zL c₀.1 ≫ I.zR c₀.2
      rw [← Category.assoc, ChainData.unit_scalar_comm (I.zR c₀.2) (I.zL c₀.1), Category.assoc, hpp]
    have hAB : (d.adjoint jProgram ≫ jProgram) ⊗ₘ (d.adjoint jQ ≫ jQ) = cut2 (I.pos c₀) (I.pos c₀) (A ⊗ B) := by
      rw [hjP', lact_tensorHom_of_central hpA, hjQ', whiskerLeft_cut2_of_central (unitCommutes_comp_of hlA hpA)]
    rw [Complex.ofReal_one, one_smul, d.adjoint_comp, d.adjoint_comp, ReadWords.adjoint_tensorHom']
    simp only [Category.assoc]
    rw [← Category.assoc (d.adjoint jProgram ⊗ₘ d.adjoint jQ), tensorHom_comp_tensorHom, hAB,
      ← Category.assoc (cut2 _ _ _), cut2_natural, Category.assoc, ← Category.assoc (d.adjoint ζ), hζ',
      Category.id_comp, cut2_natural, ← Category.assoc, hG' b, wire_outerCut_eq, wire_outerCut_eq, cut2_mul,
      hpe]
  t := t
  t_ne := ht
  unit b := by
    have hpp : I.zR c₀.2 ≫ I.zR c₀.2 = I.zR c₀.2 := by rw [I.zR_idem]; simp
    have hGu' := hGu b
    simp only [Category.assoc] at hGu'
    show ((λ_ (𝟙_ C)).inv ≫ (I.left.probe.unit ⊗ₘ I.right.probe.unit)) ≫ (jProgram ⊗ₘ jQ) ≫ ζ ≫ G b = _
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc, hjPu, hjQu, ← Category.assoc,
      leftUnitor_inv_tensorHom_comp]
    simp only [Category.assoc]
    rw [hGu', Linear.comp_smul, Linear.comp_smul, wire_outerCut_eq, wire_outerCut_eq, comp_cut2_of_unit,
      comp_cut2_of_unit, hpp, I.pos_idem]
    congr 1
    show I.zL c₀.1 ≫ I.zR c₀.2 ≫ I.zR c₀.2 ≫ I.Wi.coev b = (I.zL c₀.1 ≫ I.zR c₀.2) ≫ I.Wi.coev b
    rw [← Category.assoc (I.zR c₀.2), hpp, Category.assoc]

end ReadWords

end SymPlGH.Evaluation.Odd.Chains
