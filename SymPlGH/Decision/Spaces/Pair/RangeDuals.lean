module

public import SymPlGH.Evaluation.Odd.Detectors.CentralReduction
public import SymPlGH.Decision.Spaces.Pair.CentralRigid
public import SymPlGH.Decision.Spaces.Pair.StrandDetectors

/-!
# Conjugates of detector ranges from dualities in the ambient

See Lemma 43.6 (the pair criterion asks for the conjugate detectors, with cups and caps central
for the detector ranges), (Sections 44 and 43).

A duality `cup x : 𝟙 → X_x X_x̄`, `cap x : X_x̄ X_x → 𝟙` between detector objects in the ambient, natural for
every detector, whose cup and cap pass every object through the cabled passages, and under which the
projections of `x` and `x̄` are mates, restricts to central duals of the detector ranges
(`rangeCentralDuals`): the cup and cap cut by the projections are central (`isCentral_of_ambient`) and
satisfy the snake equations on the ranges.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Sharp
open SymPlGH.IdempotentCompletion SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {Ξ : Type} {Xs : Ξ → DetectorPassage d}
  {gens : Set (NaturalCat Xs)}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

/-! ### Snake equations on ranges -/

section Snakes

variable {X Xb : C} (cup : 𝟙_ C ⟶ X ⊗ Xb) (cap : Xb ⊗ X ⟶ 𝟙_ C) {b : X ⟶ X} {a : Xb ⟶ Xb}

/-- A cup intertwining the projections is cut by the tensor of the projections. -/
theorem cup_cut (ha : a ≫ a = a) (hcup : cup ≫ b ▷ Xb = cup ≫ X ◁ a) :
    cup ≫ (b ⊗ₘ a) = cup ≫ X ◁ a := by
  rw [tensorHom_def, ← Category.assoc, hcup, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ha]

/-- A cap intertwining the projections is cut by the tensor of the projections. -/
theorem cap_cut (hb : b ≫ b = b) (hcap : a ▷ X ≫ cap = Xb ◁ b ≫ cap) :
    (a ⊗ₘ b) ≫ cap = a ▷ X ≫ cap := by
  rw [tensorHom_def', Category.assoc, hcap, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hb]

/-- A cup intertwining the projections is cut by the tensor of the projections, in the other form. -/
theorem cup_cut' (hb : b ≫ b = b) (hcup : cup ≫ b ▷ Xb = cup ≫ X ◁ a) :
    cup ≫ (b ⊗ₘ a) = cup ≫ b ▷ Xb := by
  rw [tensorHom_def', ← Category.assoc, ← hcup, Category.assoc, ← comp_whiskerRight, hb]

/-- A cap intertwining the projections is cut by the tensor of the projections, in the other form. -/
theorem cap_cut' (ha : a ≫ a = a) (hcap : a ▷ X ≫ cap = Xb ◁ b ≫ cap) :
    (a ⊗ₘ b) ≫ cap = Xb ◁ b ≫ cap := by
  rw [tensorHom_def, Category.assoc, ← hcap, ← Category.assoc, ← comp_whiskerRight, ha]

/-- **The first snake on the range** of a mate pair of idempotents. -/
theorem range_zig (hb : b ≫ b = b) (ha : a ≫ a = a) (hcup : cup ≫ b ▷ Xb = cup ≫ X ◁ a)
    (hcap : a ▷ X ≫ cap = Xb ◁ b ≫ cap)
    (zig : Xb ◁ cup ≫ (α_ _ _ _).inv ≫ cap ▷ Xb = (ρ_ _).hom ≫ (λ_ _).inv) :
    (a ⊗ₘ (cup ≫ (b ⊗ₘ a))) ≫ ((a ⊗ₘ (b ⊗ₘ a)) ≫ (α_ _ _ _).inv) ≫ (((a ⊗ₘ b) ≫ cap) ⊗ₘ a) =
      ((a ⊗ₘ 𝟙 _) ≫ (ρ_ _).hom) ≫ (a ≫ (λ_ _).inv) := by
  have h3 : (a ⊗ₘ (cup ≫ (b ⊗ₘ a))) ≫ (a ⊗ₘ (b ⊗ₘ a)) = a ⊗ₘ (cup ≫ X ◁ a) := by
    rw [tensorHom_comp_tensorHom, ha, Category.assoc, tensorHom_comp_tensorHom, hb, ha,
      cup_cut cup ha hcup]
  simp only [Category.assoc]
  rw [← Category.assoc (a ⊗ₘ (cup ≫ (b ⊗ₘ a))) (a ⊗ₘ (b ⊗ₘ a)), h3, cap_cut cap hb hcap]
  calc (a ⊗ₘ (cup ≫ X ◁ a)) ≫ (α_ _ _ _).inv ≫ ((a ▷ X ≫ cap) ⊗ₘ a)
      = a ▷ 𝟙_ C ≫ Xb ◁ cup ≫ (α_ _ _ _).inv ≫ ((Xb ⊗ X) ◁ a ≫ (a ▷ X) ▷ Xb) ≫ cap ▷ Xb ≫
          𝟙_ C ◁ a := by
        rw [tensorHom_def, tensorHom_def]; monoidal
    _ = a ▷ 𝟙_ C ≫ Xb ◁ cup ≫ (α_ _ _ _).inv ≫ ((a ▷ X) ▷ Xb ≫ (Xb ⊗ X) ◁ a) ≫ cap ▷ Xb ≫
          𝟙_ C ◁ a := by rw [whisker_exchange]
    _ = a ▷ 𝟙_ C ≫ (Xb ◁ cup ≫ a ▷ (X ⊗ Xb)) ≫ (α_ _ _ _).inv ≫ ((Xb ⊗ X) ◁ a ≫ cap ▷ Xb) ≫
          𝟙_ C ◁ a := by monoidal
    _ = a ▷ 𝟙_ C ≫ (a ▷ 𝟙_ C ≫ Xb ◁ cup) ≫ (α_ _ _ _).inv ≫ (cap ▷ Xb ≫ 𝟙_ C ◁ a) ≫
          𝟙_ C ◁ a := by rw [whisker_exchange a cup, whisker_exchange cap a]
    _ = (a ≫ a) ▷ 𝟙_ C ≫ (Xb ◁ cup ≫ (α_ _ _ _).inv ≫ cap ▷ Xb) ≫ 𝟙_ C ◁ (a ≫ a) := by
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by
        rw [ha, zig, tensorHom_id]
        simp only [Category.assoc]
        conv_rhs => rw [leftUnitor_inv_naturality]

/-- **The second snake on the range** of a mate pair of idempotents. -/
theorem range_zag (hb : b ≫ b = b) (ha : a ≫ a = a) (hcup : cup ≫ b ▷ Xb = cup ≫ X ◁ a)
    (hcap : a ▷ X ≫ cap = Xb ◁ b ≫ cap)
    (zag : cup ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ cap = (λ_ _).hom ≫ (ρ_ _).inv) :
    ((cup ≫ (b ⊗ₘ a)) ⊗ₘ b) ≫ (((b ⊗ₘ a) ⊗ₘ b) ≫ (α_ _ _ _).hom) ≫ (b ⊗ₘ ((a ⊗ₘ b) ≫ cap)) =
      ((𝟙 _ ⊗ₘ b) ≫ (λ_ _).hom) ≫ (b ≫ (ρ_ _).inv) := by
  have h3 : ((cup ≫ (b ⊗ₘ a)) ⊗ₘ b) ≫ ((b ⊗ₘ a) ⊗ₘ b) = (cup ≫ b ▷ Xb) ⊗ₘ b := by
    rw [tensorHom_comp_tensorHom, hb, Category.assoc, tensorHom_comp_tensorHom, hb, ha,
      cup_cut' cup hb hcup]
  simp only [Category.assoc]
  rw [← Category.assoc ((cup ≫ (b ⊗ₘ a)) ⊗ₘ b) ((b ⊗ₘ a) ⊗ₘ b), h3, cap_cut' cap ha hcap]
  calc ((cup ≫ b ▷ Xb) ⊗ₘ b) ≫ (α_ _ _ _).hom ≫ (b ⊗ₘ (Xb ◁ b ≫ cap))
      = 𝟙_ C ◁ b ≫ cup ▷ X ≫ (b ▷ Xb) ▷ X ≫ (α_ _ _ _).hom ≫
          (b ▷ (Xb ⊗ X) ≫ X ◁ Xb ◁ b) ≫ X ◁ cap := by
        rw [tensorHom_def', tensorHom_def]; monoidal
    _ = 𝟙_ C ◁ b ≫ cup ▷ X ≫ (b ▷ Xb) ▷ X ≫ (α_ _ _ _).hom ≫
          (X ◁ Xb ◁ b ≫ b ▷ (Xb ⊗ X)) ≫ X ◁ cap := by rw [whisker_exchange b (Xb ◁ b)]
    _ = 𝟙_ C ◁ b ≫ cup ▷ X ≫ ((b ▷ Xb) ▷ X ≫ (X ⊗ Xb) ◁ b) ≫ (α_ _ _ _).hom ≫
          b ▷ (Xb ⊗ X) ≫ X ◁ cap := by monoidal
    _ = (𝟙_ C ◁ b ≫ cup ▷ X ≫ (X ⊗ Xb) ◁ b) ≫ (b ▷ Xb) ▷ X ≫ (α_ _ _ _).hom ≫
          (b ▷ (Xb ⊗ X) ≫ X ◁ cap) := by rw [← whisker_exchange (b ▷ Xb) b]; simp only [Category.assoc]
    _ = (𝟙_ C ◁ b ≫ 𝟙_ C ◁ b ≫ cup ▷ X) ≫ ((b ▷ Xb) ▷ X ≫ (α_ _ _ _).hom) ≫
          (X ◁ cap ≫ b ▷ 𝟙_ C) := by
        rw [← whisker_exchange cup b, ← whisker_exchange b cap]; simp only [Category.assoc]
    _ = (𝟙_ C ◁ b ≫ 𝟙_ C ◁ b ≫ cup ▷ X) ≫ (α_ _ _ _).hom ≫
          (b ▷ (Xb ⊗ X) ≫ X ◁ cap) ≫ b ▷ 𝟙_ C := by monoidal
    _ = 𝟙_ C ◁ (b ≫ b) ≫ (cup ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ cap) ≫ (b ≫ b) ▷ 𝟙_ C := by
        rw [← whisker_exchange b cap]
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by
        rw [hb, zag, id_tensorHom]
        simp only [Category.assoc]
        conv_rhs => rw [rightUnitor_inv_naturality]

end Snakes


namespace DetectorRanges

variable (R : DetectorRanges Xs gens) (conj : Ξ → Ξ)

/-- **The ambient data of the conjugate detectors**: a duality between the detector objects of `x` and
`x̄`, natural for every detector, with cup and cap passing every object, under which the projections are
mates. -/
structure AmbientDuals where
  cup : ∀ x, 𝟙_ C ⟶ (Xs x).obj ⊗ (Xs (conj x)).obj
  cap : ∀ x, (Xs (conj x)).obj ⊗ (Xs x).obj ⟶ 𝟙_ C
  cup_natural : ∀ x y, (Xs y).Natural (cup x)
  cap_natural : ∀ x y, (Xs y).Natural (cap x)
  cup_proj : ∀ x, cup x ≫ R.proj x ▷ (Xs (conj x)).obj = cup x ≫ (Xs x).obj ◁ R.proj (conj x)
  cap_proj : ∀ x, R.proj (conj x) ▷ (Xs x).obj ≫ cap x = (Xs (conj x)).obj ◁ R.proj x ≫ cap x
  zig : ∀ x, (Xs (conj x)).obj ◁ cup x ≫ (α_ _ _ _).inv ≫ cap x ▷ (Xs (conj x)).obj =
    (ρ_ _).hom ≫ (λ_ _).inv
  zag : ∀ x, cup x ▷ (Xs x).obj ≫ (α_ _ _ _).hom ≫ (Xs x).obj ◁ cap x = (λ_ _).hom ≫ (ρ_ _).inv
  cup_pass : ∀ x (T : C), cup x ▷ T ≫ DetectorPassage.cablePass (Xs x) (Xs (conj x)) T =
    (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ cup x
  cap_pass : ∀ x (T : C), cap x ▷ T ≫ (λ_ T).hom ≫ (ρ_ T).inv =
    DetectorPassage.cablePass (Xs (conj x)) (Xs x) T ≫ T ◁ cap x

variable {R conj} (Q : R.AmbientDuals conj)

namespace AmbientDuals

/-- The cup as an arrow of `Tc`. -/
def tcCup (x : Ξ) : 𝟙_ (NaturalComponent Xs gens) ⟶ R.tcObjOf x ⊗ R.tcObjOf (conj x) :=
  ObjectProperty.homMk ⟨Q.cup x, Q.cup_natural x⟩

/-- The cap as an arrow of `Tc`. -/
def tcCap (x : Ξ) : R.tcObjOf (conj x) ⊗ R.tcObjOf x ⟶ 𝟙_ (NaturalComponent Xs gens) :=
  ObjectProperty.homMk ⟨Q.cap x, Q.cap_natural x⟩

/-- The cup cut by the projections, between ranges. -/
def coev (x : Ξ) : 𝟙_ (DaggerKaroubi (tcDagger Xs gens).toComplexDagger) ⟶ R.letter x ⊗ R.letter (conj x) :=
  ObjectProperty.homMk ⟨Q.tcCup x ≫ (R.tcProj x ⊗ₘ R.tcProj (conj x)), by
    change 𝟙 _ ≫ (Q.tcCup x ≫ (R.tcProj x ⊗ₘ R.tcProj (conj x))) ≫ (R.tcProj x ⊗ₘ R.tcProj (conj x)) = _
    rw [Category.id_comp, Category.assoc, tensorHom_comp_tensorHom, R.tcProj_idem, R.tcProj_idem]
    rfl⟩

/-- The cap cut by the projections, between ranges. -/
def ev (x : Ξ) : R.letter (conj x) ⊗ R.letter x ⟶ 𝟙_ (DaggerKaroubi (tcDagger Xs gens).toComplexDagger) :=
  ObjectProperty.homMk ⟨(R.tcProj (conj x) ⊗ₘ R.tcProj x) ≫ Q.tcCap x, by
    change (R.tcProj (conj x) ⊗ₘ R.tcProj x) ≫ ((R.tcProj (conj x) ⊗ₘ R.tcProj x) ≫ Q.tcCap x) ≫ 𝟙 _ = _
    rw [Category.comp_id, ← Category.assoc, tensorHom_comp_tensorHom, R.tcProj_idem, R.tcProj_idem]
    rfl⟩

/-- The coevaluation of every detector range is central. -/
theorem coev_central (x : Ξ) :
    IsCentral R.tcRangeCentralLetters (U := .empty) (W := .tensor (.letter x) (.letter (conj x)))
      (Q.coev x) := by
  refine R.isCentral_of_ambient _ fun T => ?_
  have hp : (R.proj x ⊗ₘ R.proj (conj x)) ▷ T ≫ DetectorPassage.cablePass (Xs x) (Xs (conj x)) T =
      DetectorPassage.cablePass (Xs x) (Xs (conj x)) T ≫ T ◁ (R.proj x ⊗ₘ R.proj (conj x)) :=
    R.amb_proj_comm (.tensor (.letter x) (.letter (conj x))) T
  have key : (Q.cup x ≫ (R.proj x ⊗ₘ R.proj (conj x))) ▷ T ≫
      DetectorPassage.cablePass (Xs x) (Xs (conj x)) T =
      ((λ_ T).hom ≫ (ρ_ T).inv) ≫ T ◁ (Q.cup x ≫ (R.proj x ⊗ₘ R.proj (conj x))) := by
    rw [comp_whiskerRight, Category.assoc, hp, ← Category.assoc, Q.cup_pass x T,
      MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
  exact key

/-- The evaluation of every detector range is central. -/
theorem ev_central (x : Ξ) :
    IsCentral R.tcRangeCentralLetters (U := .tensor (.letter (conj x)) (.letter x)) (W := .empty)
      (Q.ev x) := by
  refine R.isCentral_of_ambient _ fun T => ?_
  have hp : (R.proj (conj x) ⊗ₘ R.proj x) ▷ T ≫ DetectorPassage.cablePass (Xs (conj x)) (Xs x) T =
      DetectorPassage.cablePass (Xs (conj x)) (Xs x) T ≫ T ◁ (R.proj (conj x) ⊗ₘ R.proj x) :=
    R.amb_proj_comm (.tensor (.letter (conj x)) (.letter x)) T
  have key : ((R.proj (conj x) ⊗ₘ R.proj x) ≫ Q.cap x) ▷ T ≫ ((λ_ T).hom ≫ (ρ_ T).inv) =
      DetectorPassage.cablePass (Xs (conj x)) (Xs x) T ≫ T ◁ ((R.proj (conj x) ⊗ₘ R.proj x) ≫ Q.cap x) := by
    rw [comp_whiskerRight, Category.assoc, Q.cap_pass x T, ← Category.assoc, hp, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp]
  exact key


/-- **Self-dual detectors with dagger caps**: for self-conjugate detector objects with a cup natural for
every detector, under which each projection is its own mate, satisfying the snake equations with the
adjoint cup as cap and passing every object, the ambient duals with caps the adjoint cups. -/
def ofDagger (cup : ∀ x, 𝟙_ C ⟶ (Xs x).obj ⊗ (Xs x).obj) (cup_natural : ∀ x y, (Xs y).Natural (cup x))
    (cup_proj : ∀ x, cup x ≫ R.proj x ▷ (Xs x).obj = cup x ≫ (Xs x).obj ◁ R.proj x)
    (zig : ∀ x, (Xs x).obj ◁ cup x ≫ (α_ _ _ _).inv ≫ d.adjoint (cup x) ▷ (Xs x).obj =
      (ρ_ _).hom ≫ (λ_ _).inv)
    (zag : ∀ x, cup x ▷ (Xs x).obj ≫ (α_ _ _ _).hom ≫ (Xs x).obj ◁ d.adjoint (cup x) =
      (λ_ _).hom ≫ (ρ_ _).inv)
    (cup_pass : ∀ x (T : C), cup x ▷ T ≫ DetectorPassage.cablePass (Xs x) (Xs x) T =
      (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ cup x) :
    R.AmbientDuals id where
  cup := cup
  cap x := d.adjoint (cup x)
  cup_natural := cup_natural
  cap_natural x y := DetectorPassage.natural_adjoint (cup_natural x y)
  cup_proj := cup_proj
  cap_proj x := by
    have h := congrArg d.adjoint (cup_proj x)
    simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, R.sa] at h
    exact h
  zig := zig
  zag := zag
  cup_pass := cup_pass
  cap_pass x T := by
    have h := congrArg d.adjoint (cup_pass x T)
    simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, d.adjoint_leftUnitor] at h
    have hρ : d.adjoint (ρ_ T).inv = (ρ_ T).hom := by rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
    rw [hρ] at h
    have hu := DetectorPassage.cablePass_unitary' (Xs x) (Xs x) T
    calc d.adjoint (cup x) ▷ T ≫ (λ_ T).hom ≫ (ρ_ T).inv
        = (DetectorPassage.cablePass (Xs x) (Xs x) T ≫ d.adjoint (DetectorPassage.cablePass (Xs x) (Xs x) T)) ≫
            d.adjoint (cup x) ▷ T ≫ (λ_ T).hom ≫ (ρ_ T).inv := by rw [hu, Category.id_comp]
      _ = DetectorPassage.cablePass (Xs x) (Xs x) T ≫ (T ◁ d.adjoint (cup x) ≫ (ρ_ T).hom ≫ (λ_ T).inv) ≫
            (λ_ T).hom ≫ (ρ_ T).inv := by
          rw [Category.assoc, ← Category.assoc (d.adjoint _) (d.adjoint (cup x) ▷ T), h]
          simp only [Category.assoc]
      _ = _ := by simp

/-- **The conjugate detectors** (Lemma 43.6 and Section 44): the cups and caps of an ambient
duality cut by the projections are central duals of the detector ranges. -/
def centralDuals : CentralDuals R.tcRangeCentralLetters where
  conj := conj
  coev := Q.coev
  ev := Q.ev
  coev_central := Q.coev_central
  ev_central := Q.ev_central
  zig x := by
    apply DetectorRanges.und_injective
    exact range_zig (Q.cup x) (Q.cap x) (R.idem x) (R.idem (conj x)) (Q.cup_proj x) (Q.cap_proj x)
      (Q.zig x)
  zag x := by
    apply DetectorRanges.und_injective
    exact range_zag (Q.cup x) (Q.cap x) (R.idem x) (R.idem (conj x)) (Q.cup_proj x) (Q.cap_proj x)
      (Q.zag x)

end AmbientDuals

end DetectorRanges

end SymPlGH.Decision.Spaces.Pair
