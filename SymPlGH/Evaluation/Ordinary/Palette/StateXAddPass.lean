module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXGroupLaw

/-!
# The group law of the code at the opened points

Lemma 17.8 (the entries are `[a + b = c]` in the opening),
Lemma 17.15 (`mu (X ⊗ Y) mu^*` is the Schur product `X ∘ Y`, and `mu (Phat_a ⊗ Phat_b) mu^* = Phat_(f(a,b)) / s`).

At every reading the code inclusion into the pair of strands is an isometry (`codeInclR_isometry`), and the group law
of the code is the group-law coupon on the pair followed by the adjoint code inclusion (`addR_eq`), the coupon being the
Hadamard product of the actions of the two code legs bent by the COPY cup of the strand (`diag_addCouponDiag`). A point
followed by the code inclusion is the COPY cup with the adjoint pin at the point on its first leg (`point_codeInclR`),
and two points followed by the coupon are the COPY cup with the Hadamard product of the two adjoint pins on its first
leg (`points_addCouponR`), the passage back of the code being the identity at an opened point that passes the code
passage past the strand literally (`pin_hadamardR`, `passBackR_point`). So when the pins of the grade reader scaled by a
real `s` are self-adjoint idempotents and a scaled coisometry for the product of the strand, the group law sends
`p_g ⊗ p_h` to `(s N)⁻¹ p_(g+h)` (`addPassLiteral_of_hadamard`). Scaled coisometries are carried by dagger tensor
functors and conjugations by unitaries (`coisometry_map`, `coisometry_conj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.CompactOpening
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

universe u v

/-! ## Coisometries carried by dagger tensor functors and conjugations -/

section Generic

universe u₁ v₁ u₂ v₂

variable {Q₁ : Type u₁} [Category.{v₁} Q₁] [Preadditive Q₁] [Linear ℂ Q₁] [MonoidalCategory Q₁]
  [MonoidalPreadditive Q₁] [MonoidalLinear ℂ Q₁]
  {Q₂ : Type u₂} [Category.{v₂} Q₂] [Preadditive Q₂] [Linear ℂ Q₂] [MonoidalCategory Q₂]
  [MonoidalPreadditive Q₂] [MonoidalLinear ℂ Q₂]
  {d₁ : MonoidalDagger Q₁} {d₂ : MonoidalDagger Q₂} (Ψ : Q₁ ⥤ Q₂) [Ψ.Monoidal] [Ψ.Additive] [Ψ.Linear ℂ]
  (hΨ : DaggerTensorFunctor d₁ d₂ Ψ)

include hΨ in
/-- **A dagger tensor functor carries a scaled coisometry of a product of two endomorphisms followed by a product**
to the same relation for the images, the product read through the tensor comparison. -/
theorem coisometry_map {S : Q₁} (m : S ⊗ S ⟶ S) (pa pb pab : S ⟶ S) (N : ℂ)
    (hco : N • (d₁.adjoint ((pa ⊗ₘ pb) ≫ m) ≫ ((pa ⊗ₘ pb) ≫ m)) = pab)
    (mD : Ψ.obj S ⊗ Ψ.obj S ⟶ Ψ.obj S) (hm : mD = Functor.LaxMonoidal.μ Ψ S S ≫ Ψ.map m) :
    N • (d₂.adjoint ((Ψ.map pa ⊗ₘ Ψ.map pb) ≫ mD) ≫ ((Ψ.map pa ⊗ₘ Ψ.map pb) ≫ mD)) = Ψ.map pab := by
  subst hm
  have hμ : d₂.adjoint (Functor.LaxMonoidal.μ Ψ S S) = Functor.OplaxMonoidal.δ Ψ S S := by
    have e := hΨ.μ_unitary S S
    rwa [Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv] at e
  have hX : (Ψ.map pa ⊗ₘ Ψ.map pb) ≫ Functor.LaxMonoidal.μ Ψ S S ≫ Ψ.map m =
      Functor.LaxMonoidal.μ Ψ S S ≫ Ψ.map ((pa ⊗ₘ pb) ≫ m) := by
    rw [Functor.LaxMonoidal.μ_natural_assoc, Ψ.map_comp]
  rw [hX, d₂.adjoint_comp, hμ, ← hΨ.map_adjoint]
  simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc]
  rw [← Ψ.map_comp, ← Functor.map_smul, hco]

include hΨ in
/-- **A scaled coisometry conjugated into a dagger tensor functor**: if the product and three endomorphisms read as
images under `Ψ` conjugated by a unitary `In`, `Out`, the scaled coisometry relation of the source holds for the read
maps. -/
theorem coisometry_conj {S : Q₁} {B : Q₂} (In : B ⟶ Ψ.obj S) (Out : Ψ.obj S ⟶ B) (hOI : Out ≫ In = 𝟙 _)
    (hadj : d₂.adjoint In = Out) (m : S ⊗ S ⟶ S) (pa pb pab : S ⟶ S) (N : ℂ)
    (hco : N • (d₁.adjoint ((pa ⊗ₘ pb) ≫ m) ≫ ((pa ⊗ₘ pb) ≫ m)) = pab)
    (mulR : B ⊗ B ⟶ B) (πa πb πab : B ⟶ B)
    (hm : mulR = (In ⊗ₘ In) ≫ (Functor.LaxMonoidal.μ Ψ S S ≫ Ψ.map m) ≫ Out)
    (ha : πa = In ≫ Ψ.map pa ≫ Out) (hb : πb = In ≫ Ψ.map pb ≫ Out) (hab : πab = In ≫ Ψ.map pab ≫ Out) :
    N • (d₂.adjoint ((πa ⊗ₘ πb) ≫ mulR) ≫ ((πa ⊗ₘ πb) ≫ mulR)) = πab := by
  have hadjOut : d₂.adjoint Out = In := by rw [← hadj, d₂.adjoint_adjoint]
  have hten : d₂.adjoint (In ⊗ₘ In) = Out ⊗ₘ Out := by
    rw [MonoidalCategory.tensorHom_def, d₂.adjoint_comp, d₂.adjoint_whiskerRight, d₂.adjoint_whiskerLeft, hadj,
      ← tensorHom_def']
  have key := coisometry_map Ψ hΨ m pa pb pab N hco _ rfl
  set Y := (Ψ.map pa ⊗ₘ Ψ.map pb) ≫ Functor.LaxMonoidal.μ Ψ S S ≫ Ψ.map m with hY
  have hX : (πa ⊗ₘ πb) ≫ mulR = (In ⊗ₘ In) ≫ Y ≫ Out := by
    rw [ha, hb, hm, ← Category.assoc, tensorHom_comp_tensorHom]
    simp only [Category.assoc, hOI, Category.comp_id]
    rw [← tensorHom_comp_tensorHom]
    simp only [Category.assoc, hY]
  have hOI2 : (Out ⊗ₘ Out) ≫ (In ⊗ₘ In) = 𝟙 _ := by rw [tensorHom_comp_tensorHom, hOI, id_tensorHom_id]
  rw [hX, d₂.adjoint_comp, d₂.adjoint_comp, hadjOut, hten, hab, ← key]
  simp only [Category.assoc, reassoc_of% hOI2, Linear.smul_comp, Linear.comp_smul]

end Generic

/-! ## A point bent through a cup -/

section Bend

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A point bent through a cup**: a point of `X` followed by a cup on the right and a map out of `X ⊗ A` on the first
leg is the cup followed by the map applied to the point on its first leg. -/
theorem bend_point {X A B Y : C} (x : 𝟙_ C ⟶ X) (c : 𝟙_ C ⟶ A ⊗ B) (f : X ⊗ A ⟶ Y) :
    x ≫ (ρ_ X).inv ≫ (X ◁ c) ≫ (α_ X A B).inv ≫ (f ▷ B) = c ≫ (((λ_ A).inv ≫ (x ▷ A) ≫ f) ▷ B) := by
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← unitors_inv_equal, ← leftUnitor_inv_naturality_assoc, comp_whiskerRight, comp_whiskerRight,
    leftUnitor_inv_whiskerRight]
  simp only [Category.assoc]

end Bend

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "κ" => (Word.letter (none : PLetter L.period))

section Reading

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- **The action of the code on the strand**, at a reading: the adjoint of the grade reader of the strand. -/
def stateActR : R.w κ ⊗ R.w αA ⟶ R.w αA :=
  d.adjoint (R.G (stateReadA P words) ≫ (R.e κ αA).hom)

/-- **The passage of the code past the strand**, at a reading. -/
def statePassR : R.w κ ⊗ R.w αA ⟶ R.w αA ⊗ R.w κ :=
  (R.e κ αA).inv ≫ R.G (stateCodePassage P words αA) ≫ (R.e αA κ).hom

/-- **The COPY cup of the strand**, at a reading: the unit of the strand followed by the adjoint of its product. -/
def stateCupR : 𝟙_ Q ⟶ R.w αA ⊗ R.w αA :=
  unitReadA P words R ≫ d.adjoint (mulReadA P words R)

/-- **The code inclusion into the pair of strands**, at a reading: the COPY cup of the strand followed by the action of
the code on its first leg. -/
def codeInclR : R.w κ ⟶ R.w αA ⊗ R.w αA :=
  (ρ_ _).inv ≫ (R.w κ ◁ stateCupR P words R) ≫ (α_ _ _ _).inv ≫ (stateActR P words R ▷ R.w αA)

/-- **The Hadamard product of the actions of two code legs**, at a reading: the strand copied, the second code leg
passed across the first copy, each code leg acting on its copy, the product of the strand. -/
def hadamardR : (R.w κ ⊗ R.w κ) ⊗ R.w αA ⟶ R.w αA :=
  (α_ _ _ _).hom ≫ (R.w κ ◁ R.w κ ◁ d.adjoint (mulReadA P words R)) ≫ (R.w κ ◁ (α_ _ _ _).inv) ≫
    (R.w κ ◁ (statePassR P words R ▷ R.w αA)) ≫ (R.w κ ◁ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
    (stateActR P words R ⊗ₘ stateActR P words R) ≫ mulReadA P words R

/-- **The group-law coupon on the pair of strands**, at a reading: the Hadamard product of the actions of the two code
legs bent by the COPY cup of the strand. -/
def addCouponR : R.w κ ⊗ R.w κ ⟶ R.w αA ⊗ R.w αA :=
  (ρ_ _).inv ≫ ((R.w κ ⊗ R.w κ) ◁ stateCupR P words R) ≫ (α_ _ _ _).inv ≫ (hadamardR P words R ▷ R.w αA)

/-- The COPY cup of the strand, read. -/
theorem diag_cupStrandDiag :
    R.diag (fun g => stateGenH P words g) (cupStrandDiag P words) =
      R.e₀.hom ≫ stateCupR P words R ≫ (R.e αA αA).inv := by
  simp only [cupStrandDiag, GeneratedReading.diag, stateCupR, unitReadA, mulReadA, d.adjoint_comp,
    GeneratedReading.adjoint_e_inv, stateUnitA_eq, stateMulA_eq, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- The code inclusion into the pair of strands, read. -/
theorem diag_codeInclDiag :
    R.diag (fun g => stateGenH P words g) (codeInclDiag P words) = codeInclR P words R ≫ (R.e αA αA).inv := by
  have e1 : stateReadA P words = stateGenH P words (statePaletteGen P words .readA) := rfl
  simp only [codeInclDiag, GeneratedReading.diag, diag_cupStrandDiag, d.adjoint_comp, d.adjoint_whiskerLeft,
    d.adjoint_whiskerRight, R.e_unitary, R.e₀_unitary, GeneratedReading.adjoint_e_inv, d.adjoint_associator,
    d.adjoint_rightUnitor, Category.assoc, id_tensorHom, tensorHom_id, codeInclR, stateActR, e1]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    Category.comp_id, ← comp_whiskerRight_assoc]

/-- The Hadamard product of the actions of two code legs, read. -/
theorem diag_hadamardDiag :
    ((R.e κ κ).inv ▷ R.w αA) ≫ (R.e (.tensor κ κ) αA).inv ≫
      R.diag (fun g => stateGenH P words g) (hadamardDiag P words) = hadamardR P words R := by
  have e1 : stateReadA P words = stateGenH P words (statePaletteGen P words .readA) := rfl
  have e3 : stateCodePassage P words αA = stateGenH P words (passKAG P words) := rfl
  simp only [hadamardDiag, GeneratedReading.diag, d.adjoint_comp, d.adjoint_whiskerLeft,
    d.adjoint_whiskerRight, R.e_unitary, GeneratedReading.adjoint_e_inv, d.adjoint_associator, Category.assoc,
    id_tensorHom, tensorHom_id]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    Category.comp_id, ← comp_whiskerRight_assoc, MonoidalCategory.id_whiskerRight, Category.id_comp]
  simp only [hadamardR, stateActR, statePassR, mulReadA, d.adjoint_comp, R.e_unitary, GeneratedReading.adjoint_e_inv,
    e1, e3, stateMulA_eq]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, tensorHom_def',
    associator_inv_naturality_right_assoc]
  rw [← whisker_exchange_assoc]

/-- The group-law coupon on the pair of strands, read. -/
theorem diag_addCouponDiag :
    R.diag (fun g => stateGenH P words g) (addCouponDiag P words) =
      (R.e κ κ).hom ≫ addCouponR P words R ≫ (R.e αA αA).inv := by
  have hh : R.diag (fun g => stateGenH P words g) (hadamardDiag P words) =
      (R.e (.tensor κ κ) αA).hom ≫ ((R.e κ κ).hom ▷ R.w αA) ≫ hadamardR P words R := by
    rw [← diag_hadamardDiag P words R]
    simp only [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id, MonoidalCategory.id_whiskerRight,
      Category.id_comp]
  simp only [addCouponDiag, GeneratedReading.diag, diag_cupStrandDiag, hh, d.adjoint_comp, d.adjoint_whiskerLeft,
    d.adjoint_whiskerRight, R.e_unitary, R.e₀_unitary, GeneratedReading.adjoint_e_inv, d.adjoint_associator,
    d.adjoint_rightUnitor, Category.assoc, id_tensorHom, tensorHom_id, addCouponR]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    Category.comp_id, ← comp_whiskerRight_assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc]
  simp only [comp_whiskerRight, Category.assoc]

/-- **The group law of the code is the group-law coupon on the pair of strands followed by the adjoint code
inclusion** (Lemma 17.15 and Theorem 17.5), at a reading. -/
theorem addR_eq : addR P words R = addCouponR P words R ≫ d.adjoint (codeInclR P words R) := by
  have h : R.diag (fun g => stateGenH P words g) (.gen (statePaletteGen P words .kAdd)) =
      R.diag (fun g => stateGenH P words g) (.comp (addCouponDiag P words) (.adjoint (codeInclDiag P words))) := by
    rw [← R.G_read', ← R.G_read']
    exact R.G_congr (kAdd_route P words)
  have he : d.adjoint (R.e αA αA).inv = (R.e αA αA).hom := GeneratedReading.adjoint_e_inv R αA αA
  simp only [GeneratedReading.diag, diag_addCouponDiag, diag_codeInclDiag, d.adjoint_comp, he, Category.assoc,
    Iso.inv_hom_id_assoc] at h
  rw [addR, h, Iso.inv_hom_id_assoc]

/-- **The code inclusion into the pair of strands is an isometry**, at a reading. -/
theorem codeInclR_isometry : codeInclR P words R ≫ d.adjoint (codeInclR P words R) = 𝟙 _ := by
  have h : R.diag (fun g => stateGenH P words g) (.comp (codeInclDiag P words) (.adjoint (codeInclDiag P words))) =
      R.diag (fun g => stateGenH P words g) (.id κ) := by
    rw [← R.G_read', ← R.G_read']
    exact R.G_congr (codeIncl_route P words)
  have he : d.adjoint (R.e αA αA).inv = (R.e αA αA).hom := GeneratedReading.adjoint_e_inv R αA αA
  simpa only [GeneratedReading.diag, diag_codeInclDiag, d.adjoint_comp, he, Category.assoc, Iso.inv_hom_id_assoc]
    using h

/-- The adjoint of the passage of the code past the strand is the passage back. -/
theorem adjoint_statePassR : d.adjoint (statePassR P words R) = passBackR P words R := by
  rw [statePassR, passBackR, d.adjoint_comp, d.adjoint_comp, R.e_unitary, GeneratedReading.adjoint_e_inv,
    Category.assoc]

/-- **The adjoint Hadamard product** is the COPY of the strand, the grade readers of both copies, the second code leg
passed back across the first strand, and the product of the strand. -/
theorem adjoint_hadamardR :
    d.adjoint (hadamardR P words R) =
      d.adjoint (mulReadA P words R) ≫
        ((R.G (stateReadA P words) ≫ (R.e κ αA).hom) ⊗ₘ (R.G (stateReadA P words) ≫ (R.e κ αA).hom)) ≫
          routeCode (passBackR P words R) ≫ ((R.w κ ⊗ R.w κ) ◁ mulReadA P words R) := by
  have ha : d.adjoint (stateActR P words R) = R.G (stateReadA P words) ≫ (R.e κ αA).hom := d.adjoint_adjoint _
  have ht : d.adjoint (stateActR P words R ⊗ₘ stateActR P words R) =
      d.adjoint (stateActR P words R) ⊗ₘ d.adjoint (stateActR P words R) := by
    rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft]
    exact (tensorHom_def' _ _).symm
  have hai : ∀ X Y Z : Q, d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := fun X Y Z => by
    rw [← d.adjoint_associator, d.adjoint_adjoint]
  unfold hadamardR routeCode
  simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, d.adjoint_associator, hai, ht, ha,
    adjoint_statePassR, d.adjoint_adjoint, Category.assoc, associator_inv_naturality_right]

/-- **The Hadamard product pinned at two points** is the COPY of the strand, the pins at the two points on the two
copies, and the product, when the passage back of the code is the identity at the second point. -/
theorem pin_hadamardR (x y : 𝟙_ Q ⟶ R.w κ)
    (hy : passBackR P words R ≫ (d.adjoint y ▷ R.w αA) = (R.w αA ◁ d.adjoint y) ≫ (ρ_ _).hom ≫ (λ_ _).inv) :
    pin d (d.adjoint (hadamardR P words R)) ((λ_ (𝟙_ Q)).inv ≫ (x ⊗ₘ y)) =
      d.adjoint (mulReadA P words R) ≫
        (pin d (R.G (stateReadA P words) ≫ (R.e κ αA).hom) x ⊗ₘ
          pin d (R.G (stateReadA P words) ≫ (R.e κ αA).hom) y) ≫ mulReadA P words R := by
  unfold pin
  have hl : d.adjoint (λ_ (𝟙_ Q)).inv = (λ_ (𝟙_ Q)).hom := by rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
  have ht : d.adjoint (x ⊗ₘ y) = d.adjoint x ⊗ₘ d.adjoint y := by
    rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft]
    exact (tensorHom_def' _ _).symm
  rw [adjoint_hadamardR, d.adjoint_comp, hl, ht]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc, whisker_exchange_assoc, leftUnitor_naturality,
    reassoc_of% (route_pin (passBackR P words R) (d.adjoint x) (d.adjoint y) hy)]
  simp only [tensorHom_comp_tensorHom_assoc, Category.assoc]

/-- **A point followed by the code inclusion** is the COPY cup of the strand with the adjoint pin at the point on its
first leg. -/
theorem point_codeInclR (p : 𝟙_ Q ⟶ R.w κ) :
    p ≫ codeInclR P words R =
      stateCupR P words R ≫ (d.adjoint (pin d (R.G (stateReadA P words) ≫ (R.e κ αA).hom) p) ▷ R.w αA) := by
  have hm : R.G (stateReadA P words) ≫ (R.e κ αA).hom = d.adjoint (stateActR P words R) := (d.adjoint_adjoint _).symm
  rw [hm, ← adjoint_point_read, d.adjoint_adjoint]
  exact bend_point p (stateCupR P words R) (stateActR P words R)

/-- **Two points followed by the group-law coupon** are the COPY cup of the strand with the Hadamard product of the
adjoint pins at the two points on its first leg, when the passage back of the code is the identity at the second
point. -/
theorem points_addCouponR (x y : 𝟙_ Q ⟶ R.w κ)
    (hy : passBackR P words R ≫ (d.adjoint y ▷ R.w αA) = (R.w αA ◁ d.adjoint y) ≫ (ρ_ _).hom ≫ (λ_ _).inv) :
    (λ_ (𝟙_ Q)).inv ≫ (x ⊗ₘ y) ≫ addCouponR P words R =
      stateCupR P words R ≫ ((d.adjoint (mulReadA P words R) ≫
        (d.adjoint (pin d (R.G (stateReadA P words) ≫ (R.e κ αA).hom) x) ⊗ₘ
          d.adjoint (pin d (R.G (stateReadA P words) ≫ (R.e κ αA).hom) y)) ≫ mulReadA P words R) ▷ R.w αA) := by
  have ht : ∀ {X Y X' Y' : Q} (f : X ⟶ Y) (g : X' ⟶ Y'), d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g := by
    intro X Y X' Y' f g
    rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft]
    exact (tensorHom_def' _ _).symm
  have hH : (λ_ (R.w αA)).inv ≫ (((λ_ (𝟙_ Q)).inv ≫ (x ⊗ₘ y)) ▷ R.w αA) ≫ hadamardR P words R =
      d.adjoint (mulReadA P words R) ≫ (d.adjoint (pin d (R.G (stateReadA P words) ≫ (R.e κ αA).hom) x) ⊗ₘ
        d.adjoint (pin d (R.G (stateReadA P words) ≫ (R.e κ αA).hom) y)) ≫ mulReadA P words R := by
    have e := congrArg d.adjoint (pin_hadamardR P words R x y hy)
    rw [← adjoint_point_read, d.adjoint_adjoint, d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, ht] at e
    simpa only [Category.assoc] using e
  have hb := bend_point ((λ_ (𝟙_ Q)).inv ≫ (x ⊗ₘ y)) (stateCupR P words R) (hadamardR P words R)
  rw [hH] at hb
  unfold addCouponR
  simpa only [Category.assoc] using hb

variable {D : ℕ} (O : OpenedPoints d (R.w (Word.letter (none : PLetter L.period))) D)

/-- **The passage back is the identity at an opened point** passing the code passage past the strand literally: the
adjoint of the literal passage. -/
theorem passBackR_point (hpass : PassLiteral P words R O αA (stateCodePassage P words αA)) (h : Fin D) :
    passBackR P words R ≫ (d.adjoint (O.pt h) ▷ R.w αA) =
      (R.w αA ◁ d.adjoint (O.pt h)) ≫ (ρ_ _).hom ≫ (λ_ _).inv := by
  have e := congrArg d.adjoint (hpass h)
  have hr : d.adjoint (ρ_ (R.w αA)).inv = (ρ_ (R.w αA)).hom := by rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, R.e_unitary,
    GeneratedReading.adjoint_e_inv, d.adjoint_leftUnitor, hr, Category.assoc] at e
  rw [passBackR]
  simpa only [Category.assoc] using e

/-- **The group law of the code at the opened points** (Lemma 17.15): the group law sends `p_g ⊗ p_h` to
`(s N)⁻¹ p_(g+h)`, when the opened points pass the code passage past the strand literally and the pins of the
grade reader scaled by a real `s ≠ 0` are self-adjoint idempotents whose Hadamard products are `N⁻¹`, `N ≠ 0`,
times the scaled pin at the sum of the indices. -/
theorem addPassLiteral_of_hadamard (hpass : PassLiteral P words R O αA (stateCodePassage P words αA))
    {s N : ℂ} (hs : s ≠ 0) (hsr : star s = s) (hN : N ≠ 0) {add : Fin D → Fin D → Fin D}
    (hidem : ∀ t, (s • statePinA P words R O t) ≫ (s • statePinA P words R O t) = s • statePinA P words R O t)
    (hadj : ∀ t, d.adjoint (s • statePinA P words R O t) = s • statePinA P words R O t)
    (hco : ∀ a b, N • (d.adjoint (((s • statePinA P words R O a) ⊗ₘ (s • statePinA P words R O b)) ≫
      mulReadA P words R) ≫ (((s • statePinA P words R O a) ⊗ₘ (s • statePinA P words R O b)) ≫
        mulReadA P words R)) = s • statePinA P words R O (add a b)) :
    AddPassLiteral P words R O (s * N)⁻¹ add := by
  have hadj1 : ∀ t, d.adjoint (pin d (R.G (stateReadA P words) ≫ (R.e κ αA).hom) (O.pt t)) =
      statePinA P words R O t := by
    intro t
    have h := hadj t
    rw [adjoint_smul_eq, starRingEnd_apply, hsr] at h
    exact smul_right_injective _ hs h
  have hhad : ∀ a b, N • (d.adjoint (mulReadA P words R) ≫
      ((s • statePinA P words R O a) ⊗ₘ (s • statePinA P words R O b)) ≫ mulReadA P words R) =
        s • statePinA P words R O (add a b) := by
    intro a b
    have ht : d.adjoint ((s • statePinA P words R O a) ⊗ₘ (s • statePinA P words R O b)) =
        (s • statePinA P words R O a) ⊗ₘ (s • statePinA P words R O b) := by
      rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, hadj,
        hadj, ← tensorHom_def']
      exact MonoidalCategory.tensorHom_def _ _
    rw [← hco a b, d.adjoint_comp, ht]
    simp only [Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc, hidem, hidem]
  have hpin : ∀ a b, d.adjoint (mulReadA P words R) ≫ (statePinA P words R O a ⊗ₘ statePinA P words R O b) ≫
      mulReadA P words R = (s * N)⁻¹ • statePinA P words R O (add a b) := by
    intro a b
    have e : ∀ t, statePinA P words R O t = s⁻¹ • (s • statePinA P words R O t) := fun t => by
      rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
    have hh : d.adjoint (mulReadA P words R) ≫ ((s • statePinA P words R O a) ⊗ₘ (s • statePinA P words R O b)) ≫
        mulReadA P words R = N⁻¹ • (s • statePinA P words R O (add a b)) := by
      rw [← hhad a b, smul_smul, inv_mul_cancel₀ hN, one_smul]
    rw [e a, e b, smul_tensorHom_smul, Linear.smul_comp, Linear.comp_smul, hh, smul_smul, smul_smul]
    first | refine congrArg (fun t => t • _) ?_ | congr 1
    field_simp
  intro g k
  have e1 := points_addCouponR P words R (O.pt g) (O.pt k) (passBackR_point P words R O hpass k)
  have e2 := point_codeInclR P words R (O.pt (add g k))
  rw [hadj1, hadj1, hpin] at e1
  rw [hadj1] at e2
  rw [addR_eq P words R, reassoc_of% e1, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    ← reassoc_of% e2, codeInclR_isometry, Category.comp_id]

end Reading

end SymPlGH.Evaluation.Ordinary.Palette
