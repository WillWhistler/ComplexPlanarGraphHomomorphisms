module

public import SymPlGH.Literature.CompactOpeningBraided

/-!
# Half-braidings transparent to the central image pass to the opening

See Section 17: at the second opening, consider a neutral object `Z` and a symbol `[s,h]_U` of the first
opening. Its naturality square with `Z` is the old square with `s`, with the coefficient `U` passed through `Z` in
the opposite direction on one side. This extra passage cancels the `Z`-passage past `U` (Section
17). Let `Z` be an object of the ambient category with a half-braiding whose value at every
sector leg `I(A)` is inverse to the central passage of `I(A)` past `Z` (transparency). Then the half-braiding of `Z`,
read through the inclusion into the opening, commutes with every arrow of the opening
(`openedHalfBraiding_naturality`): on a pure arrow `[s, x]_A` the left whisker routes the sector leg past `Z` by its
central passage, the half-braiding of `Z` past `I(A) ⊗ X` is the hexagon of its values at `I(A)` and at `X`, and the
first factor cancels the routing. So the inclusion of `Z` carries a half-braiding in the opening
(`openedHalfBraiding`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe uS vS uC vC

section Naturality

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable (J : S ⥤ Center C) {F : S ⥤ ModuleCat.{0} ℂ}
variable [J.OplaxMonoidal] [F.LaxMonoidal] {X Y : C}

/-- **A half-braiding transparent to the central image is natural for the arrows of the opening** (Section 17):
if the central passage of every sector leg past `Z` is inverse to the half-braiding of `Z` past that sector leg,
the half-braiding of `Z`, read through the inclusion, commutes with every arrow of the opening. -/
theorem openedHalfBraiding_naturality {Z : C} (hb : HalfBraiding Z)
    (transparent : ∀ A, (centralPassage J A Z).inv = (hb.β ((centralImage J).obj A)).hom)
    (f : Hom (centralImage J) F X Y) :
    comp (leftWhisker J Z f) (source (hb.β Y).hom) = comp (source (hb.β X).hom) (rightWhisker Z f) := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | pure A s x =>
    simp only [rightWhisker_of, leftWhisker_of, comp_of_source, comp_source_of]
    congr 1
    simp only [leftCoefficient, leftRoute, Category.assoc]
    rw [hb.naturality s, hb.monoidal]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, ← transparent A, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id_assoc]

end Naturality

section HalfBraiding

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [BraidedCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable (J : S ⥤ Center C) [J.Braided] (F : S ⥤ ModuleCat.{0} ℂ) [F.LaxBraided]

/-- The monoidal structure on `Opened (centralImage J) F`. -/
local instance openedHalfBraidingMonoidal : MonoidalCategory (Opened (centralImage J) F) := monoidalOpened J F

/-- **The half-braiding of a transparent ambient object in the opening** (Section 17, the second opening): the
half-braiding of `Z`, read through the inclusion, is a half-braiding of the inclusion of `Z` in the opening, when
the central passage of every sector leg past `Z` is inverse to the half-braiding of `Z` past that sector leg. -/
def openedHalfBraiding {Z : C} (hb : HalfBraiding Z)
    (transparent : ∀ A, (centralPassage J A Z).inv = (hb.β ((centralImage J).obj A)).hom) :
    HalfBraiding ((inclusion (centralImage J) F).obj Z) where
  β U := (inclusion (centralImage J) F).mapIso (hb.β (show C from U))
  monoidal U U' := by
    let u : C := U
    let u' : C := U'
    change source (I := centralImage J) (F := F) (hb.β (u ⊗ u')).hom =
      comp (source (α_ Z u u').inv) (comp (rightWhisker u' (source (hb.β u).hom))
        (comp (source (α_ u Z u').hom) (comp (leftWhisker J u (source (hb.β u').hom)) (source (α_ u u' Z).inv))))
    simp only [rightWhisker_source, leftWhisker_source, source_comp, hb.monoidal]
  naturality {U U'} f := openedHalfBraiding_naturality J hb transparent f

end HalfBraiding

end SymPlGH.CompactOpening
