module

public import SymPlGH.Evaluation.Odd.Record.PaddedFullPassage
public import SymPlGH.Evaluation.Odd.Chains.DescendedAlgebra2
public import SymPlGH.Evaluation.Odd.Chains.MateCable
public import SymPlGH.Evaluation.Odd.Chains.DescentPadding
public import SymPlGH.Evaluation.Odd.Fine.PaddedUnits

/-!
# The padded passage is natural for the product and the unit of the cut (Lemma 15.16)

Lemma 15.16 (the padding: the padded relative crossing, read as the ordinary passage, is natural for the COPY
of `D_L`, the old passage being product-natural, with genuine unitary mates and the unit flip); with Section 15 (the
product and the unit of `P` correspond to those of `D` across the Morita factor `χ`; the mate of `χ` through `Mᵛ`).

* `MoritaDict.wireComp u v`: a dictionary `u` through `M` followed by a dictionary `v` through `N`, a dictionary
  through `M ⊗ N`. Corresponding maps compose along the wire (`MoritaDict.Rel.wireComp`); the two-strand
  dictionary of composites is the composite of the two-strand dictionaries (`MoritaDict.tens_wireComp`), and the
  empty dictionaries compose to the empty one (`MoritaDict.wireComp_unitDict`).
* `MoritaDict.tens_pre`, `MoritaDict.tens_post`, `MoritaDict.tens_passConj`, `MoritaDict.tens_wireConj`: conjugating
  each strand of a two-strand dictionary on the passing objects, or on the wire by an isometry, conjugates the
  two-strand dictionary; hence (`MoritaDict.Rel.transport`, `MoritaDict.transport_unit`) **the COPY square and the
  unit square of a passage `c` transported along isometries `j_D`, `j_Z`** to `T = (j_Dᴴ ⊗ j_Zᴴ) c (j_Z ⊗ j_D)`.
* `MoritaDict.Rel.adjoint_of_right`: a relation of passages to the right of `H` (`(1_H ⊗ g) s₂ = s₁ (f ⊗ 1_H)`)
  is a relation of their adjoints, dictionaries through `H`, when `s₁` is coisometric and `s₂` isometric.
* `padPass_eq_wireComp`: the padded passage is `χ` through `M`, then `r` through `T`, then the inverse of `χ'`
  through `H`; hence (`padPass_rel`) **a map corresponding to itself across `χ`, `r` and the inverse of `χ'`
  corresponds to itself across the padded passage**, and the padded passage of two-strand dictionaries is the
  two-strand dictionary of the padded passages (`padPass_tens`), that of the empty dictionaries the empty one
  (`padPass_unitDict`).
* `padPass_mul`, `padPass_unit`: **the padded passage is natural for the product and the unit of `D`** when `χ`
  carries them to those of `X`, the mate `χ'` carries them back on the right of `H` (unitary), and the passage `r`
  is natural for the product and the unit of `X`; `mulNatural_iff_rel`, `unitFlip_iff_rel` read the
  multiplication square and the unit flip as correspondences.
* `evMate_chi_mul`, `evMate_chi_unit`: the mate `evMate χ` of the Morita factor of a probe carries the product and
  the unit of the cut to those of the descended probe (by the snake of `Mᵛ`).
* `FrobeniusProbe.padPassage`, `FrobeniusProbe.padPassage_mul`, `FrobeniusProbe.padPassage_unit`: at a probe,
  **the padded passage of a passage of the descended probe that is natural for its product and unit is a unitary
  passage of the cut natural for the product and the unit of the cut**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace MoritaDict

/-- **A dictionary through `M` followed by one through `N`**: move `Y` across `M` by `u`, then the result across `N`
by `v`. -/
def wireComp {Y X Z M N : C} (u : Y ⊗ M ⟶ M ⊗ X) (v : X ⊗ N ⟶ N ⊗ Z) : Y ⊗ (M ⊗ N) ⟶ (M ⊗ N) ⊗ Z :=
  (α_ Y M N).inv ≫ (u ▷ N) ≫ (α_ M X N).hom ≫ (M ◁ v) ≫ (α_ M N Z).inv

/-- **Corresponding maps compose along the wire**: if `g` corresponds to `f` through `M` and `f` to `h` through `N`,
then `g` corresponds to `h` through `M ⊗ N`. -/
theorem Rel.wireComp {M N Y₁ X₁ Z₁ Y₂ X₂ Z₂ : C} {u₁ : Y₁ ⊗ M ⟶ M ⊗ X₁} {u₂ : Y₂ ⊗ M ⟶ M ⊗ X₂}
    {v₁ : X₁ ⊗ N ⟶ N ⊗ Z₁} {v₂ : X₂ ⊗ N ⟶ N ⊗ Z₂} {g : Y₁ ⟶ Y₂} {f : X₁ ⟶ X₂} {h : Z₁ ⟶ Z₂}
    (hu : Rel u₁ u₂ g f) (hv : Rel v₁ v₂ f h) :
    Rel (MoritaDict.wireComp u₁ v₁) (MoritaDict.wireComp u₂ v₂) g h := by
  unfold Rel at *
  unfold MoritaDict.wireComp
  simp only [Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hu, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hv,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right]

/-- **Interchange**: the two-strand dictionary of two composites along the wire is the composite of the two-strand
dictionaries. -/
theorem tens_wireComp {M N Y X Z Y' X' Z' : C} (u : Y ⊗ M ⟶ M ⊗ X) (v : X ⊗ N ⟶ N ⊗ Z)
    (u' : Y' ⊗ M ⟶ M ⊗ X') (v' : X' ⊗ N ⟶ N ⊗ Z') :
    tens (MoritaDict.wireComp u v) (MoritaDict.wireComp u' v') =
      MoritaDict.wireComp (tens u u') (tens v v') := by
  unfold tens MoritaDict.wireComp
  calc _ = 𝟙 _ ⊗≫ (Y ◁ u') ▷ N ⊗≫ ((Y ⊗ M) ◁ v' ≫ u ▷ (N ⊗ Z')) ⊗≫ (M ◁ v) ▷ Z' ⊗≫
        𝟙 ((M ⊗ N) ⊗ (Z ⊗ Z')) := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The empty dictionaries compose to the empty dictionary. -/
theorem wireComp_unitDict (M N : C) :
    MoritaDict.wireComp (unitDict M) (unitDict N) = unitDict (M ⊗ N) := by
  unfold MoritaDict.wireComp unitDict
  monoidal

/-- **Pre-composition on the passing objects passes through the two-strand dictionary** (interchange). -/
theorem tens_pre {Z Y₁ Y₂ X₁ X₂ Y₁' Y₂' : C} (a₁ : Y₁' ⟶ Y₁) (u₁ : Y₁ ⊗ Z ⟶ Z ⊗ X₁) (a₂ : Y₂' ⟶ Y₂)
    (u₂ : Y₂ ⊗ Z ⟶ Z ⊗ X₂) :
    tens ((a₁ ▷ Z) ≫ u₁) ((a₂ ▷ Z) ≫ u₂) = ((a₁ ⊗ₘ a₂) ▷ Z) ≫ tens u₁ u₂ := by
  calc tens ((a₁ ▷ Z) ≫ u₁) ((a₂ ▷ Z) ≫ u₂)
      = 𝟙 _ ⊗≫ Y₁' ◁ (a₂ ▷ Z) ⊗≫ (Y₁' ◁ u₂ ≫ a₁ ▷ (Z ⊗ X₂)) ⊗≫ u₁ ▷ X₂ ⊗≫ 𝟙 (Z ⊗ (X₁ ⊗ X₂)) := by
        unfold tens
        monoidal
    _ = 𝟙 _ ⊗≫ (Y₁' ◁ (a₂ ▷ Z) ≫ a₁ ▷ (Y₂ ⊗ Z)) ⊗≫ Y₁ ◁ u₂ ⊗≫ u₁ ▷ X₂ ⊗≫ 𝟙 (Z ⊗ (X₁ ⊗ X₂)) := by
        rw [MonoidalCategory.whisker_exchange a₁ u₂]
        monoidal
    _ = 𝟙 _ ⊗≫ a₁ ▷ (Y₂' ⊗ Z) ⊗≫ Y₁ ◁ (a₂ ▷ Z) ⊗≫ Y₁ ◁ u₂ ⊗≫ u₁ ▷ X₂ ⊗≫ 𝟙 (Z ⊗ (X₁ ⊗ X₂)) := by
        rw [MonoidalCategory.whisker_exchange a₁ (a₂ ▷ Z)]
        monoidal
    _ = ((a₁ ⊗ₘ a₂) ▷ Z) ≫ tens u₁ u₂ := by
        unfold tens
        rw [MonoidalCategory.tensorHom_def]
        monoidal

/-- **Post-composition on the passing objects passes through the two-strand dictionary** (interchange). -/
theorem tens_post {Z Y₁ Y₂ X₁ X₂ X₁' X₂' : C} (u₁ : Y₁ ⊗ Z ⟶ Z ⊗ X₁) (b₁ : X₁ ⟶ X₁') (u₂ : Y₂ ⊗ Z ⟶ Z ⊗ X₂)
    (b₂ : X₂ ⟶ X₂') :
    tens (u₁ ≫ (Z ◁ b₁)) (u₂ ≫ (Z ◁ b₂)) = tens u₁ u₂ ≫ (Z ◁ (b₁ ⊗ₘ b₂)) := by
  calc tens (u₁ ≫ (Z ◁ b₁)) (u₂ ≫ (Z ◁ b₂))
      = 𝟙 _ ⊗≫ Y₁ ◁ u₂ ⊗≫ ((Y₁ ⊗ Z) ◁ b₂ ≫ u₁ ▷ X₂') ⊗≫ (Z ◁ b₁) ▷ X₂' ⊗≫ 𝟙 (Z ⊗ (X₁' ⊗ X₂')) := by
        unfold tens
        monoidal
    _ = 𝟙 _ ⊗≫ Y₁ ◁ u₂ ⊗≫ u₁ ▷ X₂ ⊗≫ ((Z ⊗ X₁) ◁ b₂ ≫ (Z ◁ b₁) ▷ X₂') ⊗≫ 𝟙 (Z ⊗ (X₁' ⊗ X₂')) := by
        rw [MonoidalCategory.whisker_exchange u₁ b₂]
        monoidal
    _ = 𝟙 _ ⊗≫ Y₁ ◁ u₂ ⊗≫ u₁ ▷ X₂ ⊗≫ (Z ◁ b₁) ▷ X₂ ⊗≫ (Z ⊗ X₁') ◁ b₂ ⊗≫ 𝟙 (Z ⊗ (X₁' ⊗ X₂')) := by
        rw [MonoidalCategory.whisker_exchange (Z ◁ b₁) b₂]
        monoidal
    _ = tens u₁ u₂ ≫ (Z ◁ (b₁ ⊗ₘ b₂)) := by
        unfold tens
        rw [MonoidalCategory.tensorHom_def]
        monoidal

/-- **Two-strand dictionaries of dictionaries conjugated on the passing objects** (interchange): conjugating each
strand before and after its dictionary is conjugating the two-strand dictionary. -/
theorem tens_passConj {Z Y₁ Y₂ X₁ X₂ Y₁' Y₂' X₁' X₂' : C} (a₁ : Y₁' ⟶ Y₁) (u₁ : Y₁ ⊗ Z ⟶ Z ⊗ X₁) (b₁ : X₁ ⟶ X₁')
    (a₂ : Y₂' ⟶ Y₂) (u₂ : Y₂ ⊗ Z ⟶ Z ⊗ X₂) (b₂ : X₂ ⟶ X₂') :
    tens ((a₁ ▷ Z) ≫ u₁ ≫ (Z ◁ b₁)) ((a₂ ▷ Z) ≫ u₂ ≫ (Z ◁ b₂)) =
      ((a₁ ⊗ₘ a₂) ▷ Z) ≫ tens u₁ u₂ ≫ (Z ◁ (b₁ ⊗ₘ b₂)) := by
  rw [← Category.assoc (a₁ ▷ Z), ← Category.assoc (a₂ ▷ Z), tens_post, tens_pre, Category.assoc]

/-- **Two-strand dictionaries of dictionaries conjugated on the wire** by an isometry `j`: the inner `j ≫ jᴴ = 1`
cancels. -/
theorem tens_wireConj {d : MonoidalDagger C} {Z Z' Y₁ Y₂ X₁ X₂ : C} (j : Z ⟶ Z') (hj : j ≫ d.adjoint j = 𝟙 Z)
    (u₁ : Y₁ ⊗ Z ⟶ Z ⊗ X₁) (u₂ : Y₂ ⊗ Z ⟶ Z ⊗ X₂) :
    tens ((Y₁ ◁ d.adjoint j) ≫ u₁ ≫ (j ▷ X₁)) ((Y₂ ◁ d.adjoint j) ≫ u₂ ≫ (j ▷ X₂)) =
      ((Y₁ ⊗ Y₂) ◁ d.adjoint j) ≫ tens u₁ u₂ ≫ (j ▷ (X₁ ⊗ X₂)) := by
  unfold tens
  calc _ = 𝟙 _ ⊗≫ Y₁ ◁ Y₂ ◁ d.adjoint j ⊗≫ Y₁ ◁ u₂ ⊗≫ Y₁ ◁ ((j ≫ d.adjoint j) ▷ X₂) ⊗≫ u₁ ▷ X₂ ⊗≫
        j ▷ X₁ ▷ X₂ ⊗≫ 𝟙 (Z' ⊗ (X₁ ⊗ X₂)) := by monoidal
    _ = _ := by
        rw [hj]
        monoidal

/-- **The COPY square transported along isometries**: if `m` corresponds to itself across the two-strand dictionary of
`c` and `c`, then across the transport `T = (jDᴴ ⊗ jZᴴ) c (jZ ⊗ j_d)` the map `m'` corresponds to itself, when `m'` is
carried to `m` by `j_d` in both directions and `jZ` is an isometry. -/
theorem Rel.transport {d : MonoidalDagger C} {D Z D' Z' : C} {c : D ⊗ Z ⟶ Z ⊗ D} {m : D ⊗ D ⟶ D}
    {m' : D' ⊗ D' ⟶ D'} (hc : Rel (tens c c) c m m) (j_d : D ⟶ D') (jZ : Z ⟶ Z') (hZ : jZ ≫ d.adjoint jZ = 𝟙 Z)
    (h1 : m' ≫ d.adjoint j_d = (d.adjoint j_d ⊗ₘ d.adjoint j_d) ≫ m) (h2 : m ≫ j_d = (j_d ⊗ₘ j_d) ≫ m') :
    Rel (tens ((d.adjoint j_d ⊗ₘ d.adjoint jZ) ≫ c ≫ (jZ ⊗ₘ j_d))
      ((d.adjoint j_d ⊗ₘ d.adjoint jZ) ≫ c ≫ (jZ ⊗ₘ j_d))) ((d.adjoint j_d ⊗ₘ d.adjoint jZ) ≫ c ≫ (jZ ⊗ₘ j_d)) m' m' := by
  have eT : (d.adjoint j_d ⊗ₘ d.adjoint jZ) ≫ c ≫ (jZ ⊗ₘ j_d) =
      (d.adjoint j_d ▷ Z') ≫ ((D ◁ d.adjoint jZ) ≫ c ≫ (jZ ▷ D)) ≫ (Z' ◁ j_d) := by
    simp only [MonoidalCategory.tensorHom_def, Category.assoc]
  have hT : tens ((d.adjoint j_d ⊗ₘ d.adjoint jZ) ≫ c ≫ (jZ ⊗ₘ j_d))
      ((d.adjoint j_d ⊗ₘ d.adjoint jZ) ≫ c ≫ (jZ ⊗ₘ j_d)) =
      ((d.adjoint j_d ⊗ₘ d.adjoint j_d) ▷ Z') ≫ ((D ⊗ D) ◁ d.adjoint jZ) ≫ tens c c ≫ (jZ ▷ (D ⊗ D)) ≫
        (Z' ◁ (j_d ⊗ₘ j_d)) := by
    rw [eT, tens_passConj, tens_wireConj jZ hZ]
    simp only [Category.assoc]
  unfold Rel at hc ⊢
  rw [hT]
  calc (m' ▷ Z') ≫ (d.adjoint j_d ⊗ₘ d.adjoint jZ) ≫ c ≫ (jZ ⊗ₘ j_d)
      = (((d.adjoint j_d ⊗ₘ d.adjoint j_d) ≫ m) ▷ Z') ≫ (D ◁ d.adjoint jZ) ≫ c ≫ (jZ ⊗ₘ j_d) := by
        rw [← h1]
        simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = ((d.adjoint j_d ⊗ₘ d.adjoint j_d) ▷ Z') ≫ ((D ⊗ D) ◁ d.adjoint jZ) ≫ ((m ▷ Z) ≫ c) ≫ (jZ ⊗ₘ j_d) := by
        rw [MonoidalCategory.comp_whiskerRight, Category.assoc, ← MonoidalCategory.whisker_exchange_assoc]
        simp only [Category.assoc]
    _ = ((d.adjoint j_d ⊗ₘ d.adjoint j_d) ▷ Z') ≫ ((D ⊗ D) ◁ d.adjoint jZ) ≫ tens c c ≫ (jZ ⊗ₘ (m ≫ j_d)) := by
        rw [hc]
        simp only [Category.assoc, MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp,
          MonoidalCategory.whisker_exchange_assoc]
    _ = _ := by
        rw [h2]
        simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **The unit square transported along isometries**: if `u` corresponds to itself across the empty dictionary and
`c`, then `u'` with `u' jDᴴ = u` passes the transport `T` up to the range projection of `jZ`, when the range of
`Z ⊗ D` is the range of `Z` beside all of `D'` (`(jZᴴ jZ) ⊗ (jDᴴ j_d) = (jZᴴ jZ) ⊗ 1`). -/
theorem transport_unit {d : MonoidalDagger C} {D Z D' Z' : C} {c : D ⊗ Z ⟶ Z ⊗ D} {u : 𝟙_ C ⟶ D}
    {u' : 𝟙_ C ⟶ D'} (hc : Rel (unitDict Z) c u u) (j_d : D ⟶ D') (jZ : Z ⟶ Z')
    (h1 : u' ≫ d.adjoint j_d = u)
    (hR : (d.adjoint jZ ≫ jZ) ⊗ₘ (d.adjoint j_d ≫ j_d) = (d.adjoint jZ ≫ jZ) ▷ D') :
    (u' ▷ Z') ≫ (d.adjoint j_d ⊗ₘ d.adjoint jZ) ≫ c ≫ (jZ ⊗ₘ j_d) =
      (λ_ Z').hom ≫ (ρ_ Z').inv ≫ ((d.adjoint jZ ≫ jZ) ▷ 𝟙_ C) ≫ (Z' ◁ u') := by
  unfold Rel unitDict at hc
  calc (u' ▷ Z') ≫ (d.adjoint j_d ⊗ₘ d.adjoint jZ) ≫ c ≫ (jZ ⊗ₘ j_d)
      = (𝟙_ C ◁ d.adjoint jZ) ≫ ((u ▷ Z) ≫ c) ≫ (jZ ⊗ₘ j_d) := by
        rw [← h1]
        simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight, Category.assoc,
          ← MonoidalCategory.whisker_exchange_assoc]
    _ = (𝟙_ C ◁ d.adjoint jZ) ≫ (λ_ Z).hom ≫ (ρ_ Z).inv ≫ (jZ ⊗ₘ (u ≫ j_d)) := by
        rw [hc]
        simp only [Category.assoc, MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp,
          MonoidalCategory.whisker_exchange_assoc]
    _ = (λ_ Z').hom ≫ (ρ_ Z').inv ≫ ((d.adjoint jZ ≫ jZ) ⊗ₘ (u' ≫ (d.adjoint j_d ≫ j_d))) := by
        rw [← h1]
        simp only [MonoidalCategory.tensorHom_def, Category.assoc]
        monoidal
    _ = (λ_ Z').hom ≫ (ρ_ Z').inv ≫ (Z' ◁ u') ≫ ((d.adjoint jZ ≫ jZ) ⊗ₘ (d.adjoint j_d ≫ j_d)) := by
        simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp,
          MonoidalCategory.whisker_exchange_assoc]
    _ = _ := by
        rw [hR, ← MonoidalCategory.whisker_exchange]

/-- **A relation of passages to the right of `H` is a relation of their adjoints**: if
`(1_H ⊗ g) s₂ = s₁ (f ⊗ 1_H)` with `s₁` coisometric and `s₂` isometric, then `f` corresponds to `g` across the
adjoints, dictionaries through `H`. -/
theorem Rel.adjoint_of_right {d : MonoidalDagger C} {H Y₁ Y₂ X₁ X₂ : C} {s₁ : H ⊗ Y₁ ⟶ X₁ ⊗ H}
    {s₂ : H ⊗ Y₂ ⟶ X₂ ⊗ H} {g : Y₁ ⟶ Y₂} {f : X₁ ⟶ X₂} (h₁ : d.adjoint s₁ ≫ s₁ = 𝟙 _)
    (h₂ : s₂ ≫ d.adjoint s₂ = 𝟙 _) (h : (H ◁ g) ≫ s₂ = s₁ ≫ (f ▷ H)) :
    Rel (d.adjoint s₁) (d.adjoint s₂) f g := by
  unfold Rel
  calc (f ▷ H) ≫ d.adjoint s₂ = (d.adjoint s₁ ≫ s₁) ≫ (f ▷ H) ≫ d.adjoint s₂ := by
        rw [h₁, Category.id_comp]
    _ = d.adjoint s₁ ≫ ((H ◁ g) ≫ s₂) ≫ d.adjoint s₂ := by
        rw [h]; simp only [Category.assoc]
    _ = d.adjoint s₁ ≫ (H ◁ g) := by
        rw [Category.assoc, h₂, Category.comp_id]

end MoritaDict

open MoritaDict

section PadPassNatural

variable {d : MonoidalDagger C}

/-- **The padded passage is a composite along the wire**: `χ` through `M`, then `r` through `T`, then the inverse
of `χ'` through `H`. -/
theorem padPass_eq_wireComp {D M H X T : C} (χ : D ⊗ M ⟶ M ⊗ X) (χ' : H ⊗ D ⟶ X ⊗ H) (r : X ⊗ T ⟶ T ⊗ X) :
    padPass d χ χ' r = MoritaDict.wireComp (MoritaDict.wireComp χ r) (d.adjoint χ') := by
  rw [padPass, adjoint_padLeftMap]
  simp only [MoritaDict.wireComp, padRightMap, comp_whiskerRight, Category.assoc]

/-- **Correspondence across the padded passage**: if `g` corresponds to `f` across `χ`, `f` to itself across `r`,
and `f` to `g` across the inverses of `χ'`, then `g` corresponds to itself across the padded passages. -/
theorem padPass_rel {D₁ D₂ X₁ X₂ M H T : C} {χ₁ : D₁ ⊗ M ⟶ M ⊗ X₁} {χ₂ : D₂ ⊗ M ⟶ M ⊗ X₂}
    {χ₁' : H ⊗ D₁ ⟶ X₁ ⊗ H} {χ₂' : H ⊗ D₂ ⟶ X₂ ⊗ H} {r₁ : X₁ ⊗ T ⟶ T ⊗ X₁} {r₂ : X₂ ⊗ T ⟶ T ⊗ X₂}
    {g : D₁ ⟶ D₂} {f : X₁ ⟶ X₂} (hχ : MoritaDict.Rel χ₁ χ₂ g f)
    (hχ' : MoritaDict.Rel (d.adjoint χ₁') (d.adjoint χ₂') f g) (hr : MoritaDict.Rel r₁ r₂ f f) :
    MoritaDict.Rel (padPass d χ₁ χ₁' r₁) (padPass d χ₂ χ₂' r₂) g g := by
  rw [padPass_eq_wireComp, padPass_eq_wireComp]
  exact (hχ.wireComp hr).wireComp hχ'

/-- **The padded passage of two-strand dictionaries is the two-strand dictionary of the padded passages**. -/
theorem padPass_tens {D₁ D₂ X₁ X₂ M H T : C} (χ₁ : D₁ ⊗ M ⟶ M ⊗ X₁) (χ₂ : D₂ ⊗ M ⟶ M ⊗ X₂)
    (χ₁' : H ⊗ D₁ ⟶ X₁ ⊗ H) (χ₂' : H ⊗ D₂ ⟶ X₂ ⊗ H) (r₁ : X₁ ⊗ T ⟶ T ⊗ X₁) (r₂ : X₂ ⊗ T ⟶ T ⊗ X₂) :
    padPass d (tens χ₁ χ₂) (mateCable χ₁' χ₂') (tens r₁ r₂) =
      tens (padPass d χ₁ χ₁' r₁) (padPass d χ₂ χ₂' r₂) := by
  rw [padPass_eq_wireComp, padPass_eq_wireComp, padPass_eq_wireComp, tens_wireComp, tens_wireComp,
    adjoint_mateCable]
  rfl

/-- The padded passage of the empty dictionaries is the empty dictionary. -/
theorem padPass_unitDict (M H T : C) :
    padPass d (unitDict M) (d.adjoint (unitDict H)) (unitDict T) = unitDict ((M ⊗ T) ⊗ H) := by
  rw [padPass_eq_wireComp, d.adjoint_adjoint, wireComp_unitDict, wireComp_unitDict]

/-- **The padded passage is natural for a product** `m_D` of `D` when `χ` carries it to a product `m_X` of `X`, the
mate `χ'` carries it back on the right of `H` (`(1_H ⊗ m_D) χ' = (χ' ⊗ χ') (m_X ⊗ 1_H)`, `χ'` unitary), and `r` is
natural for `m_X`. -/
theorem padPass_mul {D M H X T : C} {χ : D ⊗ M ⟶ M ⊗ X} {χ' : H ⊗ D ⟶ X ⊗ H} {r : X ⊗ T ⟶ T ⊗ X}
    {mD : D ⊗ D ⟶ D} {mX : X ⊗ X ⟶ X} (hχ : MoritaDict.Rel (tens χ χ) χ mD mX)
    (hχ' : (H ◁ mD) ≫ χ' = mateCable χ' χ' ≫ (mX ▷ H))
    (uχ' : χ' ≫ d.adjoint χ' = 𝟙 _ ∧ d.adjoint χ' ≫ χ' = 𝟙 _) (hr : MoritaDict.Rel (tens r r) r mX mX) :
    MoritaDict.Rel (tens (padPass d χ χ' r) (padPass d χ χ' r)) (padPass d χ χ' r) mD mD := by
  rw [← padPass_tens]
  exact padPass_rel hχ (Rel.adjoint_of_right (mateCable_unitary uχ' uχ').2 uχ'.1 hχ') hr

/-- **The padded passage passes a unit** `η_D` of `D` literally when `χ` carries it to a unit `η_X` of `X`, the mate
`χ'` carries it back on the right of `H` (`χ'` isometric), and `r` passes `η_X` literally. -/
theorem padPass_unit {D M H X T : C} {χ : D ⊗ M ⟶ M ⊗ X} {χ' : H ⊗ D ⟶ X ⊗ H} {r : X ⊗ T ⟶ T ⊗ X}
    {ηD : 𝟙_ C ⟶ D} {ηX : 𝟙_ C ⟶ X} (hχ : MoritaDict.Rel (unitDict M) χ ηD ηX)
    (hχ' : (λ_ H).hom ≫ (ρ_ H).inv ≫ (H ◁ ηD) ≫ χ' = ηX ▷ H) (uχ' : χ' ≫ d.adjoint χ' = 𝟙 _)
    (hr : MoritaDict.Rel (unitDict T) r ηX ηX) :
    MoritaDict.Rel (unitDict ((M ⊗ T) ⊗ H)) (padPass d χ χ' r) ηD ηD := by
  have h' : MoritaDict.Rel (d.adjoint (d.adjoint (unitDict H))) (d.adjoint χ') ηX ηD := by
    rw [d.adjoint_adjoint]
    unfold MoritaDict.Rel unitDict
    rw [← hχ']
    simp only [Category.assoc, uχ', Category.comp_id]
  rw [← padPass_unitDict (d := d)]
  exact padPass_rel hχ h' hr

end PadPassNatural

section Squares

variable {d : MonoidalDagger C}

/-- **The multiplication square is a correspondence**: a passage is natural for the product of a Frobenius algebra
when the product corresponds to itself across the two-strand passage and the passage. -/
theorem mulNatural_iff_rel {Z : C} (A : FrobeniusAlgebra d) (p : Passage d A.obj Z) :
    p.MulNatural A ↔ MoritaDict.Rel (tens p.map p.map) p.map A.mul A.mul := by
  unfold Passage.MulNatural MoritaDict.Rel tens
  simp only [Category.assoc]

/-- **The unit flip is a correspondence**: a passage flips the unit of a Frobenius algebra when the unit
corresponds to itself across the empty dictionary and the passage. -/
theorem unitFlip_iff_rel {Z : C} (A : FrobeniusAlgebra d) (p : Passage d A.obj Z) :
    p.UnitFlip A ↔ MoritaDict.Rel (unitDict Z) p.map A.unit A.unit := by
  unfold Passage.UnitFlip MoritaDict.Rel unitDict
  constructor
  · intro h
    rw [← cancel_epi (λ_ Z).inv, h]
    simp
  · intro h
    rw [h]
    simp

end Squares

section ProbeMate

variable {d : MonoidalDagger C} {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

/-- **The mate of the Morita factor carries the product of the cut to the product of the descended probe**
(Section 15, by the snake of `Mᵛ`): `(1_(Mᵛ) ⊗ m_D) χ' = (χ' ⊗ χ') (m_P ⊗ 1_(Mᵛ))` for `χ' = evMate χ`. -/
theorem evMate_chi_mul (hsd : A.SnakeDual) (he : A.EvNorm) :
    (A.Md ◁ X.DF.mul) ≫ evMate X.chiL = mateCable (evMate X.chiL) (evMate X.chiL) ≫ (X.mulP ▷ A.Md) := by
  have h0 : (X.DF.mul ▷ A.M) ≫ X.chiL = tens X.chiL X.chiL ≫ (A.M ◁ X.mulP) := X.rel_mul he
  have h := congrArg (evMate (A := A)) h0
  rw [evMate_comp_left, evMate_comp_right] at h
  rw [h]
  exact congrArg (· ≫ (X.mulP ▷ A.Md)) (EndAlgebra.evMate_passCable hs hsd X.chiL X.chiL)

/-- **The mate of the Morita factor carries the unit of the cut to the unit of the descended probe** (Section 15, by
the snake of `Mᵛ`). -/
theorem evMate_chi_unit (hsd : A.SnakeDual) (he : A.EvNorm) :
    (λ_ A.Md).hom ≫ (ρ_ A.Md).inv ≫ (A.Md ◁ X.DF.unit) ≫ evMate X.chiL = X.unitP ▷ A.Md := by
  have h0 : (X.DF.unit ▷ A.M) ≫ X.chiL = unitDict A.M ≫ (A.M ◁ X.unitP) := X.rel_unit he
  refine evMate_unit X.chiL X.DF.unit X.unitP ?_ hsd
  rw [h0]
  unfold unitDict
  simp

end ProbeMate

namespace EndAlgebra.FrobeniusProbe

variable {d : MonoidalDagger C} {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

end EndAlgebra.FrobeniusProbe

end SymPlGH.Evaluation.Odd.Chains
