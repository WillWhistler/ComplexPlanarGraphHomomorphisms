module

public import SymPlGH.Evaluation.Odd.Detectors.DensityGrading
public import SymPlGH.Evaluation.Odd.Chains.PositionCorner
public import SymPlGH.Evaluation.Odd.Chains.SeedGauge
public import SymPlGH.Evaluation.Odd.Chains.MoritaWire

/-!
# Passages of powers and of lifts read on corners (Lemma 15.16, on matching corners)

Lemma 15.16 (on matching corners the neutral crossing through a fine probe is the native
one; the lift `X` of `P_B B`, the range of a projection on a power `Pⁿ` of the probe, with the
passages of `Pⁿ` factor after factor).

For an inclusion `inc : A → P` of a corner of a probe and a map `b : B → Z` into the carrier passed:

* `cornerPow`, `cornerIncPow`, `cornerPassPow`: the powers `Aⁿ`, the powers of the inclusion and the passage of `Aⁿ`
  through `B` cabled factor after factor from a passage `ν : A B → B A`;
* `tensorLeftMap_corner`: two passages read on corners as `f₁`, `f₂` give the passage of the product read as the
  passage of the product of `f₁`, `f₂`;
* `powerPass_corner`: **a passage of `P` through `Z` read on the corner as `ν` gives the passage of `Pⁿ`, factor after
  factor, read on the corner as the cabled `ν`**;
* `liftLetter_corner`: **the passage of a lift through a probe read on the corners** from the passage of the lift
  through a word on the corner of the probe in that word, and the passage of the power read on the corners: the
  projection of the lift is read through the corners on both sides.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors
  LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **Two passages read on corners give the passage of the product read on the corners.** -/
theorem tensorLeftMap_corner {A₁ A₂ P₁ P₂ B Z : C} {i₁ : A₁ ⟶ P₁} {i₂ : A₂ ⟶ P₂} {b : B ⟶ Z}
    {R₁ : P₁ ⊗ Z ⟶ Z ⊗ P₁} {R₂ : P₂ ⊗ Z ⟶ Z ⊗ P₂} {f₁ : A₁ ⊗ B ⟶ B ⊗ A₁} {f₂ : A₂ ⊗ B ⟶ B ⊗ A₂}
    (h₁ : (i₁ ⊗ₘ b) ≫ R₁ = f₁ ≫ (b ⊗ₘ i₁)) (h₂ : (i₂ ⊗ₘ b) ≫ R₂ = f₂ ≫ (b ⊗ₘ i₂)) :
    ((i₁ ⊗ₘ i₂) ⊗ₘ b) ≫ tensorLeftMap R₁ R₂ = tensorLeftMap f₁ f₂ ≫ (b ⊗ₘ (i₁ ⊗ₘ i₂)) := by
  unfold tensorLeftMap
  have e₂ : (i₁ ⊗ₘ (i₂ ⊗ₘ b)) ≫ P₁ ◁ R₂ = A₁ ◁ f₂ ≫ (i₁ ⊗ₘ (b ⊗ₘ i₂)) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h₂,
      Category.comp_id, Category.id_comp]
  have e₁ : ((i₁ ⊗ₘ b) ⊗ₘ i₂) ≫ R₁ ▷ P₂ = f₁ ▷ A₂ ≫ ((b ⊗ₘ i₁) ⊗ₘ i₂) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h₁,
      Category.comp_id, Category.id_comp]
  simp only [Category.assoc]
  rw [associator_naturality_assoc, reassoc_of% e₂, associator_inv_naturality_assoc, reassoc_of% e₁,
    associator_naturality]

variable {A P B Z : C}

/-- The powers `Aⁿ` of an object. -/
def cornerPow (A : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => A ⊗ cornerPow A n

/-- **The passage of `Aⁿ` through `B`, factor after factor** (the last factor first), from a passage of `A`. -/
def cornerPassPow (ν : A ⊗ B ⟶ B ⊗ A) : ∀ n, cornerPow A n ⊗ B ⟶ B ⊗ cornerPow A n
  | 0 => (λ_ B).hom ≫ (ρ_ B).inv
  | n + 1 => tensorLeftMap ν (cornerPassPow ν n)

variable {d : MonoidalDagger C}

/-- **A passage read on the corners keeps reading so on the range of a projection it commutes with**: if `Rw` reads
on the corners `incPow`, `b` as `ν` and commutes with a projection `Pr`, then on `incPow Pr` it reads as `ν` cut by
the corner `Π = incPow Pr incPow^*` of `Pr`, provided `Pr` keeps the range of `incPow`. -/
theorem corner_proj_of_comm {Pw An B Wd : C} (incPow : An ⟶ Pw) (b : B ⟶ Wd) (Rw : Pw ⊗ Wd ⟶ Wd ⊗ Pw)
    (ν : An ⊗ B ⟶ B ⊗ An) (Pr : Pw ⟶ Pw) (hidem : Pr ≫ Pr = Pr)
    (h : (incPow ⊗ₘ b) ≫ Rw = ν ≫ (b ⊗ₘ incPow)) (hcomm : (Pr ▷ Wd) ≫ Rw = Rw ≫ (Wd ◁ Pr))
    (hproj : incPow ≫ Pr ≫ d.adjoint incPow ≫ incPow = incPow ≫ Pr) :
    ((incPow ≫ Pr) ⊗ₘ b) ≫ Rw = ((incPow ≫ Pr ≫ d.adjoint incPow) ▷ B) ≫ ν ≫ (b ⊗ₘ (incPow ≫ Pr)) := by
  have e1 : (incPow ≫ Pr) ⊗ₘ b = (((incPow ≫ Pr ≫ d.adjoint incPow) ▷ B) ≫ (incPow ⊗ₘ b)) ≫ (Pr ▷ Wd) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id]
    congr 1
    simp only [Category.assoc]
    rw [← Category.assoc (d.adjoint incPow), ← Category.assoc Pr, ← Category.assoc incPow, hproj, Category.assoc,
      hidem]
  rw [e1, Category.assoc, hcomm, Category.assoc, reassoc_of% h, ← id_tensorHom, tensorHom_comp_tensorHom,
    Category.comp_id]

/-- **The passage of a lift through a probe read on the corners** (Lemma 15.16, on matching corners, and the
lift). Let `X` be the range of `incl : X → Pw` with projection `incl^* incl`, `L` its passage through a probe `Pc`
and `Lw = (incl ⊗ 1) Rw (1 ⊗ incl^*)` its passage through a word `Wd`, compressed from the passage `Rw` of `Pw`. If
the corner `inc = incD u` of `Pc` factors through the isometry `u`, `L` restricted along `u` is `Lw` restricted along
the isometry `a` (followed by `a^* u`), and `Rw` reads on the projected corner `incPow (incl^* incl)` and on `incD a`
as `ν` cut by the corner `Π_A = incPow (incl^* incl) incPow^*` of the projection, then `L` conjugated by the inclusion
reads on the corners as `ν` cut on both sides by `Π_A`, provided the projection keeps the range of `incPow`. -/
theorem liftLetter_corner {X Pw Pc Dc Ac An Wd : C} (incl : X ⟶ Pw) (incPow : An ⟶ Pw) (inc : Ac ⟶ Pc)
    (incD : Ac ⟶ Dc) (u : Dc ⟶ Pc) (a : Dc ⟶ Wd) (L : X ⊗ Pc ⟶ Pc ⊗ X) (Lw : X ⊗ Wd ⟶ Wd ⊗ X)
    (Rw : Pw ⊗ Wd ⟶ Wd ⊗ Pw) (ν : An ⊗ Ac ⟶ Ac ⊗ An)
    (hincl : incl ≫ d.adjoint incl = 𝟙 X) (hinc : inc = incD ≫ u) (ha : a ≫ d.adjoint a = 𝟙 Dc)
    (hLw : Lw = (incl ▷ Wd) ≫ Rw ≫ (Wd ◁ d.adjoint incl))
    (hL : (X ◁ u) ≫ L = (X ◁ a) ≫ Lw ≫ (d.adjoint a ▷ X) ≫ (u ▷ X))
    (hR : ((incPow ≫ (d.adjoint incl ≫ incl)) ⊗ₘ (incD ≫ a)) ≫ Rw =
      ((incPow ≫ (d.adjoint incl ≫ incl) ≫ d.adjoint incPow) ▷ Ac) ≫ ν ≫
        ((incD ≫ a) ⊗ₘ (incPow ≫ (d.adjoint incl ≫ incl))))
    (hproj : incPow ≫ (d.adjoint incl ≫ incl) ≫ d.adjoint incPow ≫ incPow = incPow ≫ (d.adjoint incl ≫ incl)) :
    (incPow ⊗ₘ inc) ≫ (d.adjoint incl ▷ Pc) ≫ L ≫ (Pc ◁ incl) =
      (((incPow ≫ (d.adjoint incl ≫ incl) ≫ d.adjoint incPow) ▷ Ac) ≫ ν ≫
        (Ac ◁ (incPow ≫ (d.adjoint incl ≫ incl) ≫ d.adjoint incPow))) ≫ (inc ⊗ₘ incPow) := by
  have s1 : (incPow ⊗ₘ inc) ≫ (d.adjoint incl ▷ Pc) ≫ L =
      ((incPow ≫ d.adjoint incl) ⊗ₘ incD) ≫ ((X ◁ u) ≫ L) := by
    rw [hinc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, Category.comp_id]
  have s2 : ((incPow ≫ d.adjoint incl) ⊗ₘ incD) ≫ (X ◁ a) ≫ ((incl ▷ Wd) ≫ Rw ≫ (Wd ◁ d.adjoint incl)) ≫
        (d.adjoint a ▷ X) ≫ (u ▷ X) ≫ (Pc ◁ incl) =
      ((incPow ≫ (d.adjoint incl ≫ incl)) ⊗ₘ (incD ≫ a)) ≫ Rw ≫ ((d.adjoint a ≫ u) ⊗ₘ (d.adjoint incl ≫ incl)) := by
    simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
      Category.assoc, Category.id_comp, Category.comp_id]
  have pidem : (d.adjoint incl ≫ incl) ≫ (d.adjoint incl ≫ incl) = d.adjoint incl ≫ incl := by
    rw [Category.assoc, ← Category.assoc incl, hincl, Category.id_comp]
  have s4 : ((incD ≫ a) ⊗ₘ (incPow ≫ (d.adjoint incl ≫ incl))) ≫ ((d.adjoint a ≫ u) ⊗ₘ (d.adjoint incl ≫ incl)) =
      (Ac ◁ (incPow ≫ (d.adjoint incl ≫ incl) ≫ d.adjoint incPow)) ≫ (inc ⊗ₘ incPow) := by
    rw [tensorHom_comp_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, hinc,
      Category.assoc, ← Category.assoc a, ha, Category.id_comp, Category.assoc, pidem]
    congr 1
    simp only [Category.assoc] at hproj ⊢
    rw [hproj]
  rw [reassoc_of% s1, reassoc_of% hL, hLw]
  simp only [Category.assoc] at s2 ⊢
  rw [s2, reassoc_of% hR, s4]
  simp only [Category.assoc]

/-- **The passage of a lift through a realized probe, on the seed gauge, is its passage through the host version**
(Lemma 15.16, on matching corners: at `p` the realised `pP` and its seed-gauge version in the `p`-host are identified
by an actual unitary, and the passage of a neutral `X` intertwines this identification). Let `ι : P → Wt` be the
realization of the probe, `u : D → P` the seed gauge onto the corner `pP`, `a : D → Wf` the isometric host version,
and let the passages `Lt`, `Lw` of `X` through `Wt`, `Wf` be intertwined by `U = ι^* u^* a`. If `p` commutes with `X`
and acts trivially on `D`, the compressed passage `(1 ⊗ ι) Lt (ι^* ⊗ 1)` on the gauge is `Lw` compressed to `a`,
followed by `u`. -/
theorem letter_gauge_of_natural {X P D Wt Wf : C} (ι : P ⟶ Wt) (hι : ι ≫ d.adjoint ι = 𝟙 P) (u : D ⟶ P)
    (hu : u ≫ d.adjoint u = 𝟙 D) {p : 𝟙_ C ⟶ 𝟙_ C} (hur : d.adjoint u ≫ u = Chains.unitLeft p P) (a : D ⟶ Wf)
    (ha : a ≫ d.adjoint a = 𝟙 D) (Lt : X ⊗ Wt ⟶ Wt ⊗ X) (Lw : X ⊗ Wf ⟶ Wf ⊗ X)
    (hnat : (X ◁ (d.adjoint ι ≫ d.adjoint u ≫ a)) ≫ Lw = Lt ≫ ((d.adjoint ι ≫ d.adjoint u ≫ a) ▷ X))
    (hX : Chains.UnitCommutes p X) (hD : Chains.unitLeft p D = 𝟙 D) :
    (X ◁ u) ≫ ((X ◁ ι) ≫ Lt ≫ (d.adjoint ι ▷ X)) = (X ◁ a) ≫ Lw ≫ (d.adjoint a ▷ X) ≫ (u ▷ X) := by
  have e1 : u ≫ ι ≫ d.adjoint ι ≫ d.adjoint u ≫ a = a := by
    rw [reassoc_of% hι, reassoc_of% hu]
  have e2 : (X ◁ a) ≫ Lw = (X ◁ (u ≫ ι)) ≫ Lt ≫ ((d.adjoint ι ≫ d.adjoint u ≫ a) ▷ X) := by
    rw [← hnat, ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp only [Category.assoc, e1]
  have e3 : (X ◁ (u ≫ ι)) ≫ Lt ≫ ((d.adjoint ι ≫ Chains.unitLeft p P) ▷ X) =
      (X ◁ (u ≫ ι)) ≫ Lt ≫ (d.adjoint ι ▷ X) := by
    have hn : Lt ≫ Chains.unitLeft p (Wt ⊗ X) = Chains.unitLeft p (X ⊗ Wt) ≫ Lt := (Chains.unitLeft_natural p Lt).symm
    have hl : Chains.unitLeft p (X ⊗ Wt) = X ◁ Chains.unitLeft p Wt := by
      rw [← Chains.unitLeft_whiskerRight, Chains.unitLeft_eq_unitRight hX, Chains.MoritaWire.unitRight_whisker]
    have hpu : u ≫ ι ≫ Chains.unitLeft p Wt = u ≫ ι := by
      rw [← Chains.unitLeft_natural, ← Category.assoc, ← Chains.unitLeft_natural, hD, Category.id_comp]
    calc (X ◁ (u ≫ ι)) ≫ Lt ≫ ((d.adjoint ι ≫ Chains.unitLeft p P) ▷ X)
        = (X ◁ (u ≫ ι)) ≫ (Lt ≫ Chains.unitLeft p (Wt ⊗ X)) ≫ (d.adjoint ι ▷ X) := by
          rw [← Chains.unitLeft_natural, ← Chains.unitLeft_whiskerRight, MonoidalCategory.comp_whiskerRight]
          simp only [Category.assoc]
      _ = (X ◁ (u ≫ ι ≫ Chains.unitLeft p Wt)) ≫ Lt ≫ (d.adjoint ι ▷ X) := by
          rw [hn, hl]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = _ := by rw [hpu]
  rw [reassoc_of% e2]
  have e4 : ((d.adjoint ι ≫ d.adjoint u ≫ a) ▷ X) ≫ (d.adjoint a ▷ X) ≫ (u ▷ X) =
      (d.adjoint ι ≫ Chains.unitLeft p P) ▷ X := by
    simp only [← MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [reassoc_of% ha, hur]
  rw [e4, e3, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]

/-- **A host chart for the anchor rule**: for an isometric realization `ι` of a probe, a gauge `u` with range the cut
`b` and an isometric host version `a`, the composite `U = ι^* u^* a` has range projection `ι^* b ι` on the
realization. -/
theorem hostU_range {P D Wt Wf : C} (ι : P ⟶ Wt) (u : D ⟶ P) {b : 𝟙_ C ⟶ 𝟙_ C}
    (hur : d.adjoint u ≫ u = Chains.unitLeft b P) (a : D ⟶ Wf) (ha : a ≫ d.adjoint a = 𝟙 D) :
    (d.adjoint ι ≫ d.adjoint u ≫ a) ≫ d.adjoint (d.adjoint ι ≫ d.adjoint u ≫ a) =
      d.adjoint ι ≫ Chains.unitLeft b P ≫ ι := by
  simp only [LiftDagger.adjoint_comp', LiftDagger.adjoint_adjoint', Category.assoc]
  rw [reassoc_of% ha, reassoc_of% hur]

/-- An isometry into `W ⊗ Wᵛ` followed by the right unitor on `Wᵛ` is an isometry. -/
theorem iso_whiskerLeft_rightUnitor {D W Wd : C} (a : D ⟶ W ⊗ Wd) (ha : a ≫ d.adjoint a = 𝟙 D) :
    (a ≫ (W ◁ (ρ_ Wd).inv)) ≫ d.adjoint (a ≫ (W ◁ (ρ_ Wd).inv)) = 𝟙 D := by
  simp only [LiftDagger.adjoint_comp', LiftDagger.adjoint_whiskerLeft', LiftDagger.adjoint_rightUnitor_inv,
    Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, ha]

/-- The right action on `W ⊗ (Wᵛ ⊗ 1)` is the right action on `Wᵛ`. -/
theorem whiskerLeft_rightUnitor_ract {W Wd : C} (z : 𝟙_ C ⟶ 𝟙_ C) :
    (W ◁ (ρ_ Wd).inv) ≫ SymPlGH.Decision.Spaces.Pair.ract z (W ⊗ (Wd ⊗ 𝟙_ C)) =
      (W ◁ Chains.unitRight z Wd) ≫ (W ◁ (ρ_ Wd).inv) := by
  unfold SymPlGH.Decision.Spaces.Pair.ract Chains.unitRight
  monoidal

end SymPlGH.Evaluation.Odd.Detectors.Alpha
