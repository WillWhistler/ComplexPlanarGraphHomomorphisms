module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeVacuaSplit
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftCross

/-!
# The crossings of realized vacua from their passages through the letters (Lemma 15.16)

Lemma 15.16 (the crossings of the vacua: supported, unitary and involutive, natural for the
products and the units, with the braid relations, passing the block cuts; the passages of the vacua through the
letters), Lemma 13.19 (the crossing of two vacua is the cable of the passages of the first through the host of
the second).

The crossing of two realized vacua is the cable `rC v w` of the passages of the first through the letters of the host
of the second, cut by the two projections (`rX_cable`), equivalently by the projection of the second on both sides
(`rX_whisker`). The passages of a vacuum being unitary on its range and supported (`LetterLaws`), its cable is unitary
on the range and absorbs the projection. Hence the crossing is supported (`cross_supp_of`), natural for the unit of the
first vacuum (`cross_unit_of`), passes its block cuts (`cross_cut_left_of`), and satisfies the braid relations
(`rC_braid`, a cable of the mixed braid relations of the letters, `cross_braid_of`). When the cable commutes with the
projection of the passed vacuum (positivity), the crossing is unitary (`cross_unitary_of`) and natural for the product
(`cross_mul_of`). With the self-crossing laws of each vacuum, involutivity and the passage of the cuts of the second
vacuum for distinct vacua, this gives the crossing laws (`crossLaws_of_letterLaws`); with involutivity, the passage of
the cuts and positivity at all pairs of vacua, the range laws of the vacua suffice (`RangeSupp`,
`crossLaws_of_ranges`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure (cab twoCable whiskerLeft_twoCable twoCable_comp_whiskerRight
  twoCable_comp_whiskerRight_out)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

section Passing

/-- **A map of the passing objects natural for two passages is natural for their cable.** -/
theorem cab_natural_passing {H H' A B : WordCat laws} (φ : H ⟶ H') {f : H ⊗ A ⟶ A ⊗ H} {f' : H' ⊗ A ⟶ A ⊗ H'}
    {F : H ⊗ B ⟶ B ⊗ H} {F' : H' ⊗ B ⟶ B ⊗ H'} (hf : (φ ▷ A) ≫ f' = f ≫ (A ◁ φ))
    (hF : (φ ▷ B) ≫ F' = F ≫ (B ◁ φ)) :
    (φ ▷ (A ⊗ B)) ≫ cab f' F' = cab f F ≫ ((A ⊗ B) ◁ φ) := by
  unfold cab
  calc (φ ▷ (A ⊗ B)) ≫ (α_ H' A B).inv ≫ (f' ▷ B) ≫ (α_ A H' B).hom ≫ (A ◁ F') ≫ (α_ A B H').inv =
        (α_ H A B).inv ≫ (((φ ▷ A) ≫ f') ▷ B) ≫ (α_ A H' B).hom ≫ (A ◁ F') ≫ (α_ A B H').inv := by monoidal
    _ = (α_ H A B).inv ≫ ((f ≫ (A ◁ φ)) ▷ B) ≫ (α_ A H' B).hom ≫ (A ◁ F') ≫ (α_ A B H').inv := by rw [hf]
    _ = (α_ H A B).inv ≫ (f ▷ B) ≫ (α_ A H B).hom ≫ (A ◁ ((φ ▷ B) ≫ F')) ≫ (α_ A B H').inv := by monoidal
    _ = (α_ H A B).inv ≫ (f ▷ B) ≫ (α_ A H B).hom ≫ (A ◁ (F ≫ (B ◁ φ))) ≫ (α_ A B H').inv := by rw [hF]
    _ = _ := by monoidal

/-- **A map of the passing words natural for the passages through the letters is natural for the cables.** -/
theorem wcable_natural_passing {h h' : WordCat laws} {E : h ⟶ h} {E' : h' ⟶ h'}
    {p : ∀ c, h ⊗ (⟨[c]⟩ : WordCat laws) ⟶ ⟨[c]⟩ ⊗ h} {p' : ∀ c, h' ⊗ (⟨[c]⟩ : WordCat laws) ⟶ ⟨[c]⟩ ⊗ h'}
    (φ : h ⟶ h') (hφ : E ≫ φ = φ ≫ E')
    (hp : ∀ c, (φ ▷ (⟨[c]⟩ : WordCat laws)) ≫ p' c = p c ≫ ((⟨[c]⟩ : WordCat laws) ◁ φ)) :
    ∀ x : List (Fin R.letters),
      (φ ▷ (⟨x⟩ : WordCat laws)) ≫ wcable laws E' p' x = wcable laws E p x ≫ ((⟨x⟩ : WordCat laws) ◁ φ)
  | [] => by
    change (φ ▷ 𝟙_ (WordCat laws)) ≫ (ρ_ h').hom ≫ E' ≫ (λ_ h').inv =
      ((ρ_ h).hom ≫ E ≫ (λ_ h).inv) ≫ (𝟙_ (WordCat laws) ◁ φ)
    rw [MonoidalCategory.rightUnitor_naturality_assoc, ← reassoc_of% hφ, Category.assoc, Category.assoc,
      ← MonoidalCategory.leftUnitor_inv_naturality]
  | c :: x => by
    change (φ ▷ ((⟨[c]⟩ : WordCat laws) ⊗ ⟨x⟩)) ≫ cab (p' c) (wcable laws E' p' x) =
      cab (p c) (wcable laws E p x) ≫ (((⟨[c]⟩ : WordCat laws) ⊗ ⟨x⟩) ◁ φ)
    exact cab_natural_passing φ (hp c) (wcable_natural_passing φ hφ hp x)

end Passing

namespace RecordVacua

/-- The cable of the passages of a vacuum through the letters of the host of another. -/
def rC (X : RecordVacua laws) (v w : X.V) : X.rH v ⊗ X.rH w ⟶ X.rH w ⊗ X.rH v :=
  wcable laws (X.rE v) (fun c => X.rP v c) (X.host w)

variable {X : RecordVacua laws}

/-- **The crossing of two vacua is the cable of the passages of the first through the host of the second**, cut by
the two projections. -/
theorem rX_cable (v w : X.V) : X.rX v w = (X.rE v ⊗ₘ X.rE w) ≫ X.rC v w ≫ (X.rE w ⊗ₘ X.rE v) :=
  wordRd_vcross v w

variable (X) in
/-- **The range laws of a vacuum**: its projection is a self-adjoint idempotent below which lie its product, its unit
and its block cuts, the block cuts self-adjoint. -/
structure RangeSupp (v : X.V) : Prop where
  e_idem : X.rE v ≫ X.rE v = X.rE v
  e_adj : (wordDagger laws).adjoint (X.rE v) = X.rE v
  mul_supp : (X.rE v ⊗ₘ X.rE v) ≫ X.rM v ≫ X.rE v = X.rM v
  unit_supp : X.rU v ≫ X.rE v = X.rU v
  Q_supp : ∀ i, X.rQ v i ≫ X.rE v = X.rQ v i
  Q_adj : ∀ i, (wordDagger laws).adjoint (X.rQ v i) = X.rQ v i

variable (hvac : ∀ v, X.RangeSupp v) (hL : X.LetterLaws)

include hvac hL in
/-- The passage of a vacuum through a letter absorbs the projection of the vacuum. -/
theorem rP_supp (v : X.V) (c : Fin R.letters) :
    (X.rE v ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c = X.rP v c := by
  have e := hL.pass_supp c v
  calc (X.rE v ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c =
        (X.rE v ▷ (⟨[c]⟩ : WordCat laws)) ≫ ((X.rE v ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c ≫
          ((⟨[c]⟩ : WordCat laws) ◁ X.rE v)) := by rw [e]
    _ = X.rP v c := by rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, (hvac v).e_idem, e]

include hvac hL in
/-- **The cable of a vacuum is unitary on the range of its projection.** -/
theorem wc_unitary (v : X.V) (x : List (Fin R.letters)) :
    wcable laws (X.rE v) (fun c => X.rP v c) x ≫ (wordDagger laws).adjoint (wcable laws (X.rE v) (fun c => X.rP v c) x)
      = X.rE v ▷ (⟨x⟩ : WordCat laws) :=
  wcable_unitary (hvac v).e_idem (hvac v).e_adj (fun c => hL.pass_unitary c v) (fun c => hL.pass_unitary' c v)
    (fun c => rP_supp hvac hL v c) x

include hvac hL in
/-- The word cable is a partial isometry whose range projection is the vacuum projection beside the
    word. -/
theorem wc_unitary' (v : X.V) (x : List (Fin R.letters)) :
    (wordDagger laws).adjoint (wcable laws (X.rE v) (fun c => X.rP v c) x) ≫ wcable laws (X.rE v) (fun c => X.rP v c) x
      = (⟨x⟩ : WordCat laws) ◁ X.rE v :=
  wcable_unitary' (hvac v).e_idem (hvac v).e_adj (fun c => hL.pass_unitary' c v) (fun c => rP_supp hvac hL v c) x

include hvac hL in
/-- The word cable absorbs the vacuum projection on the left. -/
theorem wc_supp_left (v : X.V) (x : List (Fin R.letters)) :
    (X.rE v ▷ (⟨x⟩ : WordCat laws)) ≫ wcable laws (X.rE v) (fun c => X.rP v c) x =
      wcable laws (X.rE v) (fun c => X.rP v c) x :=
  wcable_supp (hvac v).e_idem (fun c => rP_supp hvac hL v c) x

include hvac hL in
/-- The word cable absorbs the vacuum projection on the right. -/
theorem wc_supp_right (v : X.V) (x : List (Fin R.letters)) :
    wcable laws (X.rE v) (fun c => X.rP v c) x ≫ ((⟨x⟩ : WordCat laws) ◁ X.rE v) =
      wcable laws (X.rE v) (fun c => X.rP v c) x := by
  rw [← wc_unitary' hvac hL, ← Category.assoc, wc_unitary hvac hL, wc_supp_left hvac hL]

include hvac hL in
/-- The vacuum crossing absorbs the vacuum projection on the left. -/
theorem rC_supp_left (v w : X.V) : (X.rE v ▷ X.rH w) ≫ X.rC v w = X.rC v w :=
  wc_supp_left hvac hL v (X.host w)

include hvac hL in
/-- The vacuum crossing absorbs the vacuum projection on the right. -/
theorem rC_supp_right (v w : X.V) : X.rC v w ≫ (X.rH w ◁ X.rE v) = X.rC v w :=
  wc_supp_right hvac hL v (X.host w)

include hvac hL in
/-- The vacuum crossing is a partial isometry whose source projection is the vacuum projection
    beside the host. -/
theorem rC_unitary (v w : X.V) : X.rC v w ≫ (wordDagger laws).adjoint (X.rC v w) = X.rE v ▷ X.rH w :=
  wc_unitary hvac hL v (X.host w)

include hvac hL in
/-- **A product of a vacuum is natural for its cable** through the host of another. -/
theorem rC_mul (v w : X.V) :
    (X.rM v ▷ X.rH w) ≫ X.rC v w = twoCable (X.rC v w) (X.rC v w) ≫ (X.rH w ◁ X.rM v) := by
  have hME : X.rM v ≫ X.rE v = X.rM v := by
    rw [← (hvac v).mul_supp]
    simp only [Category.assoc, (hvac v).e_idem]
  have hEM : (X.rE v ⊗ₘ X.rE v) ≫ X.rM v = X.rM v := by
    conv_lhs => rw [← (hvac v).mul_supp]
    rw [← Category.assoc, tensorHom_comp_tensorHom, (hvac v).e_idem, (hvac v).mul_supp]
  exact wcable_mul (E := X.rE v) (p := fun c => X.rP v c) hME hEM
    (fun c => (hL.pass_mul c v).trans (by simp only [twoCable, Category.assoc])) (X.host w)

include hvac hL in
/-- **The unit of a vacuum is flipped by its cable** through the host of another. -/
theorem rC_unit (v w : X.V) :
    (X.rU v ▷ X.rH w) ≫ X.rC v w = (λ_ (X.rH w)).hom ≫ (ρ_ (X.rH w)).inv ≫ (X.rH w ◁ X.rU v) :=
  wcable_unit (E := X.rE v) (p := fun c => X.rP v c) (hvac v).unit_supp (fun c => hL.pass_unit c v) (X.host w)

include hvac hL in
/-- **A block cut of a vacuum passes its cable** through the host of another. -/
theorem rC_cut (v w : X.V) (i : X.ι v) :
    (X.rQ v i ▷ X.rH w) ≫ X.rC v w = X.rC v w ≫ (X.rH w ◁ X.rQ v i) := by
  have hEQ : X.rE v ≫ X.rQ v i = X.rQ v i := by
    have h := congrArg (wordDagger laws).adjoint ((hvac v).Q_supp i)
    rwa [(wordDagger laws).adjoint_comp, (hvac v).Q_adj, (hvac v).e_adj] at h
  have hq : X.rQ v i ≫ X.rE v = X.rE v ≫ X.rQ v i := by rw [(hvac v).Q_supp i, hEQ]
  exact wcable_comm_left (E := X.rE v) (p := fun c => X.rP v c) hq (fun c => hL.pass_cut c v i) (X.host w)

include hvac hL in
/-- **The crossing of two vacua is the cable cut by the projection of the second on both sides.** -/
theorem rX_whisker (v w : X.V) : X.rX v w = (X.rH v ◁ X.rE w) ≫ X.rC v w ≫ (X.rE w ▷ X.rH v) := by
  rw [rX_cable, MonoidalCategory.tensorHom_def', MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]
  rw [reassoc_of% (rC_supp_left hvac hL v w), ← Category.assoc (X.rC v w), rC_supp_right hvac hL]

include hvac in
/-- **The crossing of two vacua is supported on their ranges.** -/
theorem cross_supp_of (v w : X.V) :
    (X.rE v ⊗ₘ X.rE w) ≫ X.rX v w ≫ (X.rE w ⊗ₘ X.rE v) = X.rX v w := by
  rw [rX_cable]
  simp only [Category.assoc]
  rw [tensorHom_comp_tensorHom, (hvac w).e_idem, (hvac v).e_idem, ← Category.assoc (X.rE v ⊗ₘ X.rE w),
    tensorHom_comp_tensorHom, (hvac v).e_idem, (hvac w).e_idem]

include hvac hL in
/-- **The crossing of two vacua is natural for the unit of the first.** -/
theorem cross_unit_of (v w : X.V) :
    (X.rU v ▷ X.rH w) ≫ X.rX v w = (λ_ (X.rH w)).hom ≫ X.rE w ≫ (ρ_ (X.rH w)).inv ≫ (X.rH w ◁ X.rU v) := by
  rw [rX_whisker hvac hL, ← MonoidalCategory.whisker_exchange_assoc, reassoc_of% (rC_unit hvac hL v w),
    MonoidalCategory.whisker_exchange, ← MonoidalCategory.rightUnitor_inv_naturality_assoc,
    MonoidalCategory.leftUnitor_naturality_assoc, reassoc_of% (hvac w).e_idem]

include hvac hL in
/-- **The crossing of two vacua passes the block cuts of the first.** -/
theorem cross_cut_left_of (v w : X.V) (i : X.ι v) :
    (X.rQ v i ▷ X.rH w) ≫ X.rX v w = X.rX v w ≫ (X.rH w ◁ X.rQ v i) := by
  rw [rX_whisker hvac hL]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whisker_exchange_assoc, reassoc_of% (rC_cut hvac hL v w i),
    MonoidalCategory.whisker_exchange]

include hvac hL in
/-- **The crossing of two vacua passes the cables of their passages through the host of a third** (the cable of the
mixed braid relations of the letters). -/
theorem rC_braid (x y z : X.V) :
    (X.rX x y ▷ X.rH z) ≫ twoCable (X.rC x z) (X.rC y z) =
      twoCable (X.rC y z) (X.rC x z) ≫ (X.rH z ◁ X.rX x y) := by
  have h1 : twoCable (X.rC x z) (X.rC y z) =
      wcable laws (X.rE y ⊗ₘ X.rE x) (fun c => twoCable (X.rP x c) (X.rP y c)) (X.host z) :=
    (wcable_twoCable laws (X.rE y) (X.rE x) (fun c => X.rP y c) (fun c => X.rP x c) (X.host z)).symm
  have h2 : twoCable (X.rC y z) (X.rC x z) =
      wcable laws (X.rE x ⊗ₘ X.rE y) (fun c => twoCable (X.rP y c) (X.rP x c)) (X.host z) :=
    (wcable_twoCable laws (X.rE x) (X.rE y) (fun c => X.rP x c) (fun c => X.rP y c) (X.host z)).symm
  have hl : (X.rE x ⊗ₘ X.rE y) ≫ X.rX x y = X.rX x y := by
    conv_lhs => rw [← cross_supp_of hvac x y]
    rw [← Category.assoc, tensorHom_comp_tensorHom, (hvac x).e_idem, (hvac y).e_idem, cross_supp_of hvac]
  have hr : X.rX x y ≫ (X.rE y ⊗ₘ X.rE x) = X.rX x y := by
    conv_lhs => rw [← cross_supp_of hvac x y]
    simp only [Category.assoc]
    rw [tensorHom_comp_tensorHom, (hvac x).e_idem, (hvac y).e_idem, cross_supp_of hvac]
  rw [h1, h2]
  exact wcable_natural_passing (X.rX x y) (hl.trans hr.symm) (fun c => hL.pass_braid c x y) (X.host z)

include hvac hL in
/-- **The braid relation of three vacua from the cable form of the two crossings with the third.** -/
theorem cross_braid_of {x y z : X.V}
    (h1 : twoCable (X.rX x z) (X.rX y z) =
      ((X.rH y ⊗ X.rH x) ◁ X.rE z) ≫ twoCable (X.rC x z) (X.rC y z) ≫ (X.rE z ▷ (X.rH y ⊗ X.rH x)))
    (h2 : twoCable (X.rX y z) (X.rX x z) =
      ((X.rH x ⊗ X.rH y) ◁ X.rE z) ≫ twoCable (X.rC y z) (X.rC x z) ≫ (X.rE z ▷ (X.rH x ⊗ X.rH y))) :
    (X.rX x y ▷ X.rH z) ≫ twoCable (X.rX x z) (X.rX y z) =
      twoCable (X.rX y z) (X.rX x z) ≫ (X.rH z ◁ X.rX x y) := by
  rw [h1, h2, ← MonoidalCategory.whisker_exchange_assoc, reassoc_of% (rC_braid hvac hL x y z),
    MonoidalCategory.whisker_exchange]
  simp only [Category.assoc]

section Positive

variable {v w : X.V}
  (hpos : (X.rH v ◁ X.rE w) ≫ X.rC v w = X.rC v w ≫ (X.rE w ▷ X.rH v))

include hvac hL hpos

/-- Under positivity, the crossing is the cable cut by the projection of the second vacuum on the source. -/
theorem rX_src : X.rX v w = (X.rH v ◁ X.rE w) ≫ X.rC v w := by
  rw [rX_whisker hvac hL, ← hpos, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, (hvac w).e_idem]

/-- Under positivity, the crossing is the cable cut by the projection of the second vacuum on the target. -/
theorem rX_tgt : X.rX v w = X.rC v w ≫ (X.rE w ▷ X.rH v) := by
  rw [rX_whisker hvac hL, reassoc_of% hpos, ← MonoidalCategory.comp_whiskerRight, (hvac w).e_idem]

/-- Under positivity, the crossing is the cable cut by the two projections on the source only. -/
theorem rX_cable_src : X.rX v w = (X.rE v ⊗ₘ X.rE w) ≫ X.rC v w := by
  rw [rX_src hvac hL hpos, MonoidalCategory.tensorHom_def', Category.assoc, rC_supp_left hvac hL]

/-- **Under positivity, the crossing of two vacua is unitary on their ranges.** -/
theorem cross_unitary_of : X.rX v w ≫ (wordDagger laws).adjoint (X.rX v w) = X.rE v ⊗ₘ X.rE w := by
  rw [rX_cable_src hvac hL hpos, (wordDagger laws).adjoint_comp, SymPlGH.Tensor.Symmetry.adjoint_tensorHom',
    (hvac v).e_adj, (hvac w).e_adj]
  simp only [Category.assoc]
  rw [reassoc_of% (rC_unitary hvac hL v w), MonoidalCategory.tensorHom_def' (X.rE v) (X.rE w)]
  simp only [Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, (hvac v).e_idem]
  conv_lhs => rw [← Category.assoc, ← MonoidalCategory.tensorHom_def']
  rw [← MonoidalCategory.tensorHom_def', tensorHom_comp_tensorHom, (hvac v).e_idem, (hvac w).e_idem]

/-- **Under positivity, the crossing of two vacua is natural for the product of the first.** -/
theorem cross_mul_of :
    (X.rM v ▷ X.rH w) ≫ X.rX v w = (α_ (X.rH v) (X.rH v) (X.rH w)).hom ≫ (X.rH v ◁ X.rX v w) ≫
      (α_ (X.rH v) (X.rH w) (X.rH v)).inv ≫ (X.rX v w ▷ X.rH v) ≫ (α_ (X.rH w) (X.rH v) (X.rH v)).hom ≫
        (X.rH w ◁ X.rM v) := by
  have hX : X.rX v w ≫ (X.rE w ▷ X.rH v) = X.rX v w := by
    rw [rX_tgt hvac hL hpos, Category.assoc, ← MonoidalCategory.comp_whiskerRight, (hvac w).e_idem]
  have e : twoCable (X.rX v w) (X.rX v w) = twoCable (X.rX v w) (X.rC v w) :=
    calc twoCable (X.rX v w) (X.rX v w) = twoCable (X.rX v w) ((X.rH v ◁ X.rE w) ≫ X.rC v w) := by
          rw [← rX_src hvac hL hpos]
      _ = twoCable (X.rX v w ≫ (X.rE w ▷ X.rH v)) (X.rC v w) := (twoCable_comp_whiskerRight _ _ _).symm
      _ = twoCable (X.rX v w) (X.rC v w) := by rw [hX]
  calc (X.rM v ▷ X.rH w) ≫ X.rX v w = (X.rM v ▷ X.rH w) ≫ (X.rH v ◁ X.rE w) ≫ X.rC v w := by
        rw [rX_src hvac hL hpos]
    _ = ((X.rH v ⊗ X.rH v) ◁ X.rE w) ≫ (X.rM v ▷ X.rH w) ≫ X.rC v w := by
        rw [← MonoidalCategory.whisker_exchange_assoc]
    _ = ((X.rH v ⊗ X.rH v) ◁ X.rE w) ≫ twoCable (X.rC v w) (X.rC v w) ≫ (X.rH w ◁ X.rM v) := by
        rw [rC_mul hvac hL]
    _ = twoCable (X.rX v w) (X.rC v w) ≫ (X.rH w ◁ X.rM v) := by
        rw [← Category.assoc, whiskerLeft_twoCable, ← rX_src hvac hL hpos]
    _ = twoCable (X.rX v w) (X.rX v w) ≫ (X.rH w ◁ X.rM v) := by rw [e]
    _ = _ := by simp only [twoCable, Category.assoc]

end Positive

section PositiveThird

variable {a z : X.V}
  (hpos : (X.rH a ◁ X.rE z) ≫ X.rC a z = X.rC a z ≫ (X.rE z ▷ X.rH a))

include hvac hL hpos

/-- Under positivity of the first vacuum over the third, the two crossings with the third, the first passing first,
are the two cables cut by the projection of the third on the outside. -/
theorem twoCable_rX_of_left (b : X.V) :
    twoCable (X.rX a z) (X.rX b z) =
      ((X.rH b ⊗ X.rH a) ◁ X.rE z) ≫ twoCable (X.rC a z) (X.rC b z) ≫ (X.rE z ▷ (X.rH b ⊗ X.rH a)) := by
  rw [rX_tgt hvac hL hpos, twoCable_comp_whiskerRight, rX_whisker hvac hL b z, ← Category.assoc (X.rH b ◁ X.rE z),
    ← MonoidalCategory.whiskerLeft_comp, (hvac z).e_idem, ← twoCable_comp_whiskerRight, ← rX_tgt hvac hL hpos,
    rX_src hvac hL hpos, ← whiskerLeft_twoCable, ← twoCable_comp_whiskerRight_out]

/-- Under positivity of the first vacuum over the third, the two crossings with the third, the first passing second,
are the two cables cut by the projection of the third on the outside. -/
theorem twoCable_rX_of_right (b : X.V) :
    twoCable (X.rX b z) (X.rX a z) =
      ((X.rH a ⊗ X.rH b) ◁ X.rE z) ≫ twoCable (X.rC b z) (X.rC a z) ≫ (X.rE z ▷ (X.rH a ⊗ X.rH b)) := by
  rw [rX_src hvac hL hpos, ← twoCable_comp_whiskerRight, rX_whisker hvac hL b z, Category.assoc, Category.assoc,
    ← MonoidalCategory.comp_whiskerRight, (hvac z).e_idem, ← Category.assoc (X.rH b ◁ X.rE z),
    twoCable_comp_whiskerRight, hpos, ← whiskerLeft_twoCable, ← twoCable_comp_whiskerRight_out]

end PositiveThird

include hvac hL in
/-- **The crossing laws of realized vacua from the passages through the letters at all pairs of vacua** (Lemma 15.16):
from the range laws of the vacua, involutivity, the passage of the block cuts of the second vacuum and
positivity of the cable of the first over the projection of the second, for all pairs, equal or not. -/
theorem crossLaws_of_ranges
    (hinv : ∀ v w, X.rX v w ≫ X.rX w v = X.rE v ⊗ₘ X.rE w)
    (hcutR : ∀ v w j, (X.rH v ◁ X.rQ w j) ≫ X.rX v w = X.rX v w ≫ (X.rQ w j ▷ X.rH v))
    (hpos : ∀ v w, (X.rH v ◁ X.rE w) ≫ X.rC v w = X.rC v w ≫ (X.rE w ▷ X.rH v)) :
    X.CrossLaws where
  cross_supp := cross_supp_of hvac
  cross_unitary v w := cross_unitary_of hvac hL (hpos v w)
  cross_inv := hinv
  cross_mul v w := cross_mul_of hvac hL (hpos v w)
  cross_unit := cross_unit_of hvac hL
  cross_braid x y z := cross_braid_of hvac hL (twoCable_rX_of_left hvac hL (hpos x z) y)
    (twoCable_rX_of_right hvac hL (hpos x z) y)
  cross_cut_left := cross_cut_left_of hvac hL
  cross_cut_right := hcutR

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
