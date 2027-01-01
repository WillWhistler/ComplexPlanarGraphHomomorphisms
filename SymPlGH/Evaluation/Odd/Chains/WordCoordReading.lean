module

public import SymPlGH.Evaluation.Odd.Chains.ReadWords
public import SymPlGH.Evaluation.Odd.Detectors.PaddingReading
public import SymPlGH.Evaluation.Odd.Chains.WireCancel

/-!
# The coordinate reading of words read as bimodules (Lemma 15.16)

Lemma 15.16 (the padded words `Z_T = M T H` are
`pK`-bimodules, and the passage is an ordinary unitary on their coordinates), Section 15.

The words in letters read as bimodules over the reference (`ReadWords.Words read`, with the dagger
`ReadWords.dagger read bimMonoidalDagger`) are read in coordinates by the coordinate spaces of the
bimodules and the matrices of the intertwiners (`wordCoordReading`): faithful, compositional and
preserving adjoints. With the pads of the padding it gives the padding data of the words
(`PaddingPresentations.toPaddingData`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Detectors
  ReadWords

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
variable {L : Type} (read : L → BimCat F)

/-- **The coordinate reading of the words read as bimodules.** -/
def wordCoordReading : PadCoordReading (dagger read (bimMonoidalDagger (F := F))) where
  obj A := ⟨(SymPlGH.Decision.Spaces.Words.real read A).bim.ι⟩
  map :=
    { toFun := fun f => Coord.ofMat (mat f.hom)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl
  map_adjoint _ := rfl
  map_injective {_ _} f g h := InducedCategory.hom_ext (mat_injective (a₁ := f.hom) (a₂ := g.hom) h)

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Evaluation.Odd.Chains

namespace EndAlgebra

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : SymPlGH.MonoidalDagger C}
  (A : EndAlgebra d)

/-- **Cancellation of the dual wire on the right** (Section 15): with `d d^* = 1`, the map
`f ↦ f ⊗ 1_(Mᵛ)` has the explicit inverse `F ↦ (1 ⊗ d)(F ⊗ 1_M)(1 ⊗ d^*)`. -/
theorem cancel_whiskerRight_md (h : A.EvNorm) {X Y : C} (f : X ⟶ Y) :
    (ρ_ X).inv ≫ X ◁ d.adjoint A.ev ≫ (α_ X A.Md A.M).inv ≫ (f ▷ A.Md) ▷ A.M ≫
      (α_ Y A.Md A.M).hom ≫ Y ◁ A.ev ≫ (ρ_ Y).hom = f := by
  have e : (α_ X A.Md A.M).inv ≫ (f ▷ A.Md) ▷ A.M ≫ (α_ Y A.Md A.M).hom = f ▷ (A.Md ⊗ A.M) := by
    simp
  rw [reassoc_of% e, ← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  unfold EndAlgebra.EvNorm at h
  rw [h, MonoidalCategory.whiskerLeft_id, Category.id_comp, rightUnitor_naturality,
    Iso.inv_hom_id_assoc]

/-- For a normalized evaluation, right whiskering by the dual `Mᵛ` is injective. -/
theorem whiskerRight_md_injective (h : A.EvNorm) {X Y : C} {f g : X ⟶ Y}
    (e : f ▷ A.Md = g ▷ A.Md) : f = g := by
  rw [← A.cancel_whiskerRight_md h f, ← A.cancel_whiskerRight_md h g, e]

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
