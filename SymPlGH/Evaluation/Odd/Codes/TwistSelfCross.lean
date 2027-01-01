module

public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.Meta.UnusedNames
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite

/-!
# The twisted product of two codes is braided commutative (Section 15)

Lemma 15.17 (the bundle of a lifted maximal code is braided commutative: the product after the
crossing is the product), Section 15 (the grade code is the twisted product of the codes of the two probes).

* `pairCross`, `pairSelfCross`: the crossing of `R ⊗ L` through an object and through itself, factor after factor;
* `twistMul`: the twisted product `(m_R ⊗ m_L)(1 ⊗ τ ⊗ 1)`;
* `twistMul_selfCross`: **the self-crossing followed by the twisted product is the twisted product on the range**,
  from the symmetry `c_RL c_LR = 1` of the mixed crossings and the absorption of the self-crossings of `R` and `L` by
  their products (no naturality of the crossings for the products is used);
* `selfCross_mul_of_twist`: the same for a product agreeing with the twisted product on the range, when the
  self-crossing keeps the range.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] {R L : C}


/-- The crossing of `R ⊗ L` through `Z`, factor after factor: `L` through `Z`, then `R`. -/
def pairCross {Z : C} (cR : R ⊗ Z ⟶ Z ⊗ R) (cL : L ⊗ Z ⟶ Z ⊗ L) : (R ⊗ L) ⊗ Z ⟶ Z ⊗ (R ⊗ L) :=
  (α_ R L Z).hom ≫ (R ◁ cL) ≫ (α_ R Z L).inv ≫ (cR ▷ L) ≫ (α_ Z R L).hom

/-- **The twisted product** `(m_R ⊗ m_L)(1 ⊗ τ ⊗ 1)` on `(R ⊗ L) ⊗ (R ⊗ L)`. -/
def twistMul (cLR : L ⊗ R ⟶ R ⊗ L) (mR : R ⊗ R ⟶ R) (mL : L ⊗ L ⟶ L) : (R ⊗ L) ⊗ (R ⊗ L) ⟶ R ⊗ L :=
  (α_ R L (R ⊗ L)).hom ≫ (R ◁ ((α_ L R L).inv ≫ (cLR ▷ L) ≫ (α_ R L L).hom)) ≫ (α_ R R (L ⊗ L)).inv ≫ (mR ⊗ₘ mL)

/-- **The twisted product is fixed by the self-crossing on the range** (Section 15): when the mixed
crossings are mutually inverse, `τ = c_LR` passes the projections, and the products of `R` and `L` absorb their
self-crossings on the ranges, the cable of the four crossings of `R ⊗ L` through itself followed by the twisted product
is the twisted product on the range of `e_R ⊗ e_L`. Only the symmetry of the mixed crossings enters: the last crossing
`r₁ × l₂` cancels against the twist. -/
theorem twistMul_selfCross (cRR : R ⊗ R ⟶ R ⊗ R) (cLR : L ⊗ R ⟶ R ⊗ L) (cRL : R ⊗ L ⟶ L ⊗ R)
    (cLL : L ⊗ L ⟶ L ⊗ L) (mR : R ⊗ R ⟶ R) (mL : L ⊗ L ⟶ L) (eR : R ⟶ R) (eL : L ⟶ L)
    (hsym : cRL ≫ cLR = 𝟙 _) (hnat : (eL ⊗ₘ eR) ≫ cLR = cLR ≫ (eR ⊗ₘ eL))
    (hR : (eR ⊗ₘ eR) ≫ cRR ≫ mR = (eR ⊗ₘ eR) ≫ mR) (hL : (eL ⊗ₘ eL) ≫ cLL ≫ mL = (eL ⊗ₘ eL) ≫ mL) :
    ((eR ⊗ₘ eL) ⊗ₘ (eR ⊗ₘ eL)) ≫
        ((α_ (R ⊗ L) R L).inv ≫ (pairCross cRR cLR ▷ L) ≫ (α_ R (R ⊗ L) L).hom ≫ (R ◁ pairCross cRL cLL) ≫
          (α_ R L (R ⊗ L)).inv) ≫ twistMul cLR mR mL =
      ((eR ⊗ₘ eL) ⊗ₘ (eR ⊗ₘ eL)) ≫ twistMul cLR mR mL := by
  set G := (α_ R L R).hom ≫ (R ◁ cLR) ≫ (α_ R R L).inv with hG
  set F := (α_ (R ⊗ L) R L).inv ≫ (G ▷ L) ≫ (α_ (R ⊗ R) L L).hom with hF
  have hGe : ((eR ⊗ₘ eL) ⊗ₘ eR) ≫ G = G ≫ ((eR ⊗ₘ eR) ⊗ₘ eL) := by
    rw [hG, associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, hnat,
      ← Category.id_comp eR, ← tensorHom_comp_tensorHom_assoc, associator_inv_naturality, Category.id_comp]
    simp only [Category.assoc]
  have hE : ((eR ⊗ₘ eL) ⊗ₘ (eR ⊗ₘ eL)) ≫ F = F ≫ ((eR ⊗ₘ eR) ⊗ₘ (eL ⊗ₘ eL)) := by
    rw [hF, associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, hGe,
      Category.comp_id, ← Category.id_comp eL, ← tensorHom_comp_tensorHom_assoc, associator_naturality,
      Category.id_comp, tensorHom_id]
    simp only [Category.assoc]
  set Mid := (α_ R R (L ⊗ L)).hom ≫ (R ◁ ((α_ R L L).inv ≫ (cRL ▷ L) ≫ (cLR ▷ L) ≫ (α_ R L L).hom)) ≫
    (α_ R R (L ⊗ L)).inv with hMid
  have h1 : (α_ (R ⊗ L) R L).inv ≫ (pairCross cRR cLR ▷ L) ≫ (α_ R (R ⊗ L) L).hom ≫ (R ◁ pairCross cRL cLL) ≫
      (α_ R L (R ⊗ L)).inv ≫ twistMul cLR mR mL =
      F ≫ (cRR ▷ (L ⊗ L)) ≫ ((R ⊗ R) ◁ cLL) ≫ Mid ≫ (mR ⊗ₘ mL) := by
    rw [hF, hG, hMid]; unfold pairCross twistMul; monoidal
  have h2 : Mid = 𝟙 _ := by
    rw [hMid, ← comp_whiskerRight_assoc, hsym]; simp
  have h3 : twistMul cLR mR mL = F ≫ (mR ⊗ₘ mL) := by
    rw [hF, hG]; unfold twistMul; monoidal
  simp only [Category.assoc] at h1 ⊢
  rw [h1, h2, Category.id_comp, h3, ← Category.assoc (cRR ▷ (L ⊗ L)), ← tensorHom_def]
  calc ((eR ⊗ₘ eL) ⊗ₘ (eR ⊗ₘ eL)) ≫ F ≫ (cRR ⊗ₘ cLL) ≫ (mR ⊗ₘ mL)
      = F ≫ ((eR ⊗ₘ eR) ⊗ₘ (eL ⊗ₘ eL)) ≫ (cRR ⊗ₘ cLL) ≫ (mR ⊗ₘ mL) := by rw [← Category.assoc, hE, Category.assoc]
    _ = F ≫ (((eR ⊗ₘ eR) ≫ cRR ≫ mR) ⊗ₘ ((eL ⊗ₘ eL) ≫ cLL ≫ mL)) := by
      simp only [tensorHom_comp_tensorHom]
    _ = F ≫ (((eR ⊗ₘ eR) ≫ mR) ⊗ₘ ((eL ⊗ₘ eL) ≫ mL)) := by rw [hR, hL]
    _ = ((eR ⊗ₘ eL) ⊗ₘ (eR ⊗ₘ eL)) ≫ F ≫ (mR ⊗ₘ mL) := by
      rw [← tensorHom_comp_tensorHom, ← Category.assoc F, ← hE, Category.assoc]

/-- The cable of the four crossings of `R ⊗ L` through itself. -/
def pairSelfCross (cRR : R ⊗ R ⟶ R ⊗ R) (cLR : L ⊗ R ⟶ R ⊗ L) (cRL : R ⊗ L ⟶ L ⊗ R) (cLL : L ⊗ L ⟶ L ⊗ L) :
    (R ⊗ L) ⊗ (R ⊗ L) ⟶ (R ⊗ L) ⊗ (R ⊗ L) :=
  (α_ (R ⊗ L) R L).inv ≫ (pairCross cRR cLR ▷ L) ≫ (α_ R (R ⊗ L) L).hom ≫ (R ◁ pairCross cRL cLL) ≫
    (α_ R L (R ⊗ L)).inv

/-- **A product agreeing with the twisted product on the range is fixed by the self-crossing on the range**, when the
self-crossing keeps the range. -/
theorem selfCross_mul_of_twist {cRR : R ⊗ R ⟶ R ⊗ R} {cLR : L ⊗ R ⟶ R ⊗ L} {cRL : R ⊗ L ⟶ L ⊗ R}
    {cLL : L ⊗ L ⟶ L ⊗ L} {mR : R ⊗ R ⟶ R} {mL : L ⊗ L ⟶ L} {eR : R ⟶ R} {eL : L ⟶ L}
    (hsym : cRL ≫ cLR = 𝟙 _) (hnat : (eL ⊗ₘ eR) ≫ cLR = cLR ≫ (eR ⊗ₘ eL))
    (hR : (eR ⊗ₘ eR) ≫ cRR ≫ mR = (eR ⊗ₘ eR) ≫ mR) (hL : (eL ⊗ₘ eL) ≫ cLL ≫ mL = (eL ⊗ₘ eL) ≫ mL)
    {μ : (R ⊗ L) ⊗ (R ⊗ L) ⟶ R ⊗ L}
    (hμ : ((eR ⊗ₘ eL) ⊗ₘ (eR ⊗ₘ eL)) ≫ μ = ((eR ⊗ₘ eL) ⊗ₘ (eR ⊗ₘ eL)) ≫ twistMul cLR mR mL)
    (hkeep : ((eR ⊗ₘ eL) ⊗ₘ (eR ⊗ₘ eL)) ≫ pairSelfCross cRR cLR cRL cLL =
      ((eR ⊗ₘ eL) ⊗ₘ (eR ⊗ₘ eL)) ≫ pairSelfCross cRR cLR cRL cLL ≫ ((eR ⊗ₘ eL) ⊗ₘ (eR ⊗ₘ eL))) :
    ((eR ⊗ₘ eL) ⊗ₘ (eR ⊗ₘ eL)) ≫ pairSelfCross cRR cLR cRL cLL ≫ μ = ((eR ⊗ₘ eL) ⊗ₘ (eR ⊗ₘ eL)) ≫ μ := by
  have h := twistMul_selfCross cRR cLR cRL cLL mR mL eR eL hsym hnat hR hL
  calc ((eR ⊗ₘ eL) ⊗ₘ (eR ⊗ₘ eL)) ≫ pairSelfCross cRR cLR cRL cLL ≫ μ
      = ((eR ⊗ₘ eL) ⊗ₘ (eR ⊗ₘ eL)) ≫ pairSelfCross cRR cLR cRL cLL ≫ ((eR ⊗ₘ eL) ⊗ₘ (eR ⊗ₘ eL)) ≫ μ :=
        by rw [← Category.assoc, hkeep, Category.assoc, Category.assoc]
    _ = ((eR ⊗ₘ eL) ⊗ₘ (eR ⊗ₘ eL)) ≫ pairSelfCross cRR cLR cRL cLL ≫ ((eR ⊗ₘ eL) ⊗ₘ (eR ⊗ₘ eL)) ≫
          twistMul cLR mR mL := by rw [hμ]
    _ = ((eR ⊗ₘ eL) ⊗ₘ (eR ⊗ₘ eL)) ≫ pairSelfCross cRR cLR cRL cLL ≫ twistMul cLR mR mL :=
        by conv_rhs => rw [← Category.assoc, hkeep, Category.assoc, Category.assoc]
    _ = ((eR ⊗ₘ eL) ⊗ₘ (eR ⊗ₘ eL)) ≫ twistMul cLR mR mL := by
        unfold pairSelfCross; simpa only [Category.assoc] using h
    _ = ((eR ⊗ₘ eL) ⊗ₘ (eR ⊗ₘ eL)) ≫ μ := hμ.symm

/-- **The crossing of `R ⊗ L` through `Z` passes projections passed by the two crossings.** -/
theorem pairCross_proj {Z : C} {cR : R ⊗ Z ⟶ Z ⊗ R} {cL : L ⊗ Z ⟶ Z ⊗ L} {eR : R ⟶ R} {eL : L ⟶ L} {eZ : Z ⟶ Z}
    (hR : (eR ⊗ₘ eZ) ≫ cR = cR ≫ (eZ ⊗ₘ eR)) (hL : (eL ⊗ₘ eZ) ≫ cL = cL ≫ (eZ ⊗ₘ eL)) :
    ((eR ⊗ₘ eL) ⊗ₘ eZ) ≫ pairCross cR cL = pairCross cR cL ≫ (eZ ⊗ₘ (eR ⊗ₘ eL)) := by
  unfold pairCross
  rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, hL,
    ← Category.id_comp eR, ← tensorHom_comp_tensorHom_assoc, associator_inv_naturality_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, hR, Category.comp_id, ← Category.id_comp eL, ← tensorHom_comp_tensorHom_assoc,
    associator_naturality, Category.id_comp, Category.id_comp]
  simp only [Category.assoc, id_tensorHom, tensorHom_id]

/-- **The self-crossing of `R ⊗ L` passes the projections passed by the four crossings.** -/
theorem pairSelfCross_proj {cRR : R ⊗ R ⟶ R ⊗ R} {cLR : L ⊗ R ⟶ R ⊗ L} {cRL : R ⊗ L ⟶ L ⊗ R}
    {cLL : L ⊗ L ⟶ L ⊗ L} {eR : R ⟶ R} {eL : L ⟶ L}
    (hRR : (eR ⊗ₘ eR) ≫ cRR = cRR ≫ (eR ⊗ₘ eR)) (hLR : (eL ⊗ₘ eR) ≫ cLR = cLR ≫ (eR ⊗ₘ eL))
    (hRL : (eR ⊗ₘ eL) ≫ cRL = cRL ≫ (eL ⊗ₘ eR)) (hLL : (eL ⊗ₘ eL) ≫ cLL = cLL ≫ (eL ⊗ₘ eL)) :
    ((eR ⊗ₘ eL) ⊗ₘ (eR ⊗ₘ eL)) ≫ pairSelfCross cRR cLR cRL cLL =
      pairSelfCross cRR cLR cRL cLL ≫ ((eR ⊗ₘ eL) ⊗ₘ (eR ⊗ₘ eL)) := by
  unfold pairSelfCross
  rw [associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, pairCross_proj hRR hLR,
    Category.comp_id, ← Category.id_comp eL, ← tensorHom_comp_tensorHom_assoc, associator_naturality_assoc,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, pairCross_proj hRL hLL, Category.comp_id,
    ← Category.id_comp eR, ← tensorHom_comp_tensorHom_assoc, associator_inv_naturality, Category.id_comp]
  simp only [Category.assoc, id_tensorHom, tensorHom_id]

/-- A crossing keeping idempotent projections keeps their range. -/
theorem keep_of_proj {X Y : C} {e : X ⟶ X} {e' : Y ⟶ Y} {c : X ⟶ Y} (he : e ≫ e = e) (hc : e ≫ c = c ≫ e') :
    e ≫ c = e ≫ c ≫ e' := by
  rw [← hc, ← Category.assoc, he]

end SymPlGH.Evaluation.Odd.Codes
