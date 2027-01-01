module

public import SymPlGH.Decision.Spaces.Pair.NaturalDetectorRanges
public import SymPlGH.Decision.Spaces.Pair.Central

/-!
# Central maps of the detector ranges, read in the ambient (Section 43)

Section 44: the detector ranges are central letters of the self-adjoint ranges
of `Tc` (`tcRangeCentralLetters`), their half-braidings being the passages of the detectors
restricted to the ranges. A map between readings of words in the ranges is central when it commutes
with the cabled half-braidings at every range.

* `ambCable U T`: the passage of the carrier of the reading of `U` through an object `T` of the
  ambient, cabled from the passages of the detectors;
* `und_crossing`: the cabled half-braiding of a word at a range `Y`, read in the ambient, is the
  cabled passage cut by the projections of the word and of `Y`;
* `isCentral_of_ambient`: a map whose ambient reading commutes with the cabled passages at every
  object of the ambient is central.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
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

namespace DetectorCableAlgebra

variable {A₁ A₂ T : C} {p₁ : A₁ ⟶ A₁} {p₂ : A₂ ⟶ A₂} {q : T ⟶ T}
  {c₁ : A₁ ⊗ T ⟶ T ⊗ A₁} {c₂ : A₂ ⊗ T ⟶ T ⊗ A₂}

/-- A passage commuting with a projection on its object and natural for one on its carrier. -/
theorem cab_comm_tensor {A : C} {p : A ⟶ A} {c : A ⊗ T ⟶ T ⊗ A}
    (hp : (p ▷ T) ≫ c = c ≫ (T ◁ p)) (hq : (A ◁ q) ≫ c = c ≫ (q ▷ A)) :
    c ≫ (q ⊗ₘ p) = (p ⊗ₘ q) ≫ c := by
  calc c ≫ (q ⊗ₘ p) = c ≫ (q ▷ A) ≫ (T ◁ p) := by rw [MonoidalCategory.tensorHom_def]
    _ = (A ◁ q) ≫ c ≫ (T ◁ p) := by rw [← reassoc_of% hq]
    _ = (A ◁ q) ≫ (p ▷ T) ≫ c := by rw [hp]
    _ = (p ⊗ₘ q) ≫ c := by rw [MonoidalCategory.tensorHom_def', Category.assoc]

/-- **The cut cable of a tensor product**: the corner-restricted cable of two passages is the
cable restricted once, when the projections commute with the passages. -/
theorem cut_cable (i₁ : p₁ ≫ p₁ = p₁) (i₂ : p₂ ≫ p₂ = p₂) (iq : q ≫ q = q)
    (h₁ : (p₁ ▷ T) ≫ c₁ = c₁ ≫ (T ◁ p₁)) (n₁ : (A₁ ◁ q) ≫ c₁ = c₁ ≫ (q ▷ A₁))
    (h₂ : (p₂ ▷ T) ≫ c₂ = c₂ ≫ (T ◁ p₂)) (n₂ : (A₂ ◁ q) ≫ c₂ = c₂ ≫ (q ▷ A₂)) :
    (((p₁ ⊗ₘ p₂) ⊗ₘ q) ≫ (α_ A₁ A₂ T).hom) ≫ (p₁ ⊗ₘ ((p₂ ⊗ₘ q) ≫ c₂)) ≫
      ((p₁ ⊗ₘ (q ⊗ₘ p₂)) ≫ (α_ A₁ T A₂).inv) ≫ (((p₁ ⊗ₘ q) ≫ c₁) ⊗ₘ p₂) ≫
        (((q ⊗ₘ p₁) ⊗ₘ p₂) ≫ (α_ T A₁ A₂).hom) =
    ((p₁ ⊗ₘ p₂) ⊗ₘ q) ≫ (α_ A₁ A₂ T).hom ≫ A₁ ◁ c₂ ≫ (α_ A₁ T A₂).inv ≫ c₁ ▷ A₂ ≫
      (α_ T A₁ A₂).hom := by
  have k₁ := cab_comm_tensor h₁ n₁
  have k₂ := cab_comm_tensor h₂ n₂
  have P2 : ((p₁ ⊗ₘ p₂) ⊗ₘ q) ≫ ((p₁ ⊗ₘ p₂) ⊗ₘ q) = (p₁ ⊗ₘ p₂) ⊗ₘ q := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, i₁, i₂, iq]
  -- the inner projections merge with the passages
  have m₂ : (p₁ ⊗ₘ ((p₂ ⊗ₘ q) ≫ c₂)) ≫ (p₁ ⊗ₘ (q ⊗ₘ p₂)) = (p₁ ⊗ₘ (p₂ ⊗ₘ q)) ≫ (A₁ ◁ c₂) := by
    rw [tensorHom_comp_tensorHom, Category.assoc, k₂, ← Category.assoc,
      tensorHom_comp_tensorHom, i₂, iq, i₁, ← MonoidalCategory.id_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id]
  have m₁ : (((p₁ ⊗ₘ q) ≫ c₁) ⊗ₘ p₂) ≫ ((q ⊗ₘ p₁) ⊗ₘ p₂) = ((p₁ ⊗ₘ q) ⊗ₘ p₂) ≫ (c₁ ▷ A₂) := by
    rw [tensorHom_comp_tensorHom, Category.assoc, k₁, ← Category.assoc,
      tensorHom_comp_tensorHom, i₁, iq, i₂, ← MonoidalCategory.tensorHom_id,
      tensorHom_comp_tensorHom, Category.comp_id]
  have a₁ : (α_ A₁ A₂ T).hom ≫ (p₁ ⊗ₘ (p₂ ⊗ₘ q)) = ((p₁ ⊗ₘ p₂) ⊗ₘ q) ≫ (α_ A₁ A₂ T).hom :=
    (associator_naturality _ _ _).symm
  have a₂ : (α_ A₁ T A₂).inv ≫ ((p₁ ⊗ₘ q) ⊗ₘ p₂) = (p₁ ⊗ₘ (q ⊗ₘ p₂)) ≫ (α_ A₁ T A₂).inv :=
    (associator_inv_naturality _ _ _).symm
  have w₂ : (A₁ ◁ c₂) ≫ (p₁ ⊗ₘ (q ⊗ₘ p₂)) = (p₁ ⊗ₘ (p₂ ⊗ₘ q)) ≫ (A₁ ◁ c₂) := by
    rw [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, k₂,
      Category.id_comp, Category.comp_id]
  have I3 : (p₁ ⊗ₘ (p₂ ⊗ₘ q)) ≫ (p₁ ⊗ₘ (p₂ ⊗ₘ q)) = p₁ ⊗ₘ (p₂ ⊗ₘ q) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, i₁, i₂, iq]
  simp only [Category.assoc]
  rw [reassoc_of% m₂, reassoc_of% m₁, reassoc_of% a₂, reassoc_of% w₂, reassoc_of% I3,
    reassoc_of% a₁, reassoc_of% P2]

/-- The cable of two passages through `T`. -/
abbrev cab2 (c₁ : A₁ ⊗ T ⟶ T ⊗ A₁) (c₂ : A₂ ⊗ T ⟶ T ⊗ A₂) : (A₁ ⊗ A₂) ⊗ T ⟶ T ⊗ (A₁ ⊗ A₂) :=
  (α_ A₁ A₂ T).hom ≫ A₁ ◁ c₂ ≫ (α_ A₁ T A₂).inv ≫ c₁ ▷ A₂ ≫ (α_ T A₁ A₂).hom

/-- The two-cable commutes with maps commuting with both cables. -/
theorem cab2_comm (h₁ : (p₁ ▷ T) ≫ c₁ = c₁ ≫ (T ◁ p₁)) (h₂ : (p₂ ▷ T) ≫ c₂ = c₂ ≫ (T ◁ p₂)) :
    ((p₁ ⊗ₘ p₂) ▷ T) ≫ cab2 c₁ c₂ = cab2 c₁ c₂ ≫ (T ◁ (p₁ ⊗ₘ p₂)) := by
  unfold cab2
  have e₁ : p₁ ▷ (A₂ ⊗ T) ≫ A₁ ◁ c₂ = A₁ ◁ c₂ ≫ p₁ ▷ (T ⊗ A₂) := (whisker_exchange p₁ c₂).symm
  have e₂ : (A₁ ⊗ T) ◁ p₂ ≫ c₁ ▷ A₂ = c₁ ▷ A₂ ≫ (T ⊗ A₁) ◁ p₂ := whisker_exchange c₁ p₂
  rw [MonoidalCategory.tensorHom_def']
  calc (A₁ ◁ p₂ ≫ p₁ ▷ A₂) ▷ T ≫ (α_ A₁ A₂ T).hom ≫ A₁ ◁ c₂ ≫ (α_ A₁ T A₂).inv ≫ c₁ ▷ A₂ ≫
        (α_ T A₁ A₂).hom
      = (α_ A₁ A₂ T).hom ≫ A₁ ◁ (p₂ ▷ T) ≫ (p₁ ▷ (A₂ ⊗ T) ≫ A₁ ◁ c₂) ≫ (α_ A₁ T A₂).inv ≫
          c₁ ▷ A₂ ≫ (α_ T A₁ A₂).hom := by monoidal
    _ = (α_ A₁ A₂ T).hom ≫ A₁ ◁ ((p₂ ▷ T) ≫ c₂) ≫ p₁ ▷ (T ⊗ A₂) ≫ (α_ A₁ T A₂).inv ≫
          c₁ ▷ A₂ ≫ (α_ T A₁ A₂).hom := by rw [e₁]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (α_ A₁ A₂ T).hom ≫ A₁ ◁ c₂ ≫ A₁ ◁ (T ◁ p₂) ≫ p₁ ▷ (T ⊗ A₂) ≫ (α_ A₁ T A₂).inv ≫
          c₁ ▷ A₂ ≫ (α_ T A₁ A₂).hom := by rw [h₂, MonoidalCategory.whiskerLeft_comp]; simp only [Category.assoc]
    _ = (α_ A₁ A₂ T).hom ≫ A₁ ◁ c₂ ≫ (α_ A₁ T A₂).inv ≫ (A₁ ⊗ T) ◁ p₂ ≫ ((p₁ ▷ T) ≫ c₁) ▷ A₂ ≫
          (α_ T A₁ A₂).hom := by monoidal
    _ = (α_ A₁ A₂ T).hom ≫ A₁ ◁ c₂ ≫ (α_ A₁ T A₂).inv ≫ ((A₁ ⊗ T) ◁ p₂ ≫ c₁ ▷ A₂) ≫
          (T ◁ p₁) ▷ A₂ ≫ (α_ T A₁ A₂).hom := by
        rw [h₁, MonoidalCategory.comp_whiskerRight]; simp only [Category.assoc]
    _ = (α_ A₁ A₂ T).hom ≫ A₁ ◁ c₂ ≫ (α_ A₁ T A₂).inv ≫ c₁ ▷ A₂ ≫ (T ⊗ A₁) ◁ p₂ ≫
          (T ◁ p₁) ▷ A₂ ≫ (α_ T A₁ A₂).hom := by rw [e₂]; simp only [Category.assoc]
    _ = _ := by monoidal

/-- The two-cable is natural for maps natural for both cables. -/
theorem cab2_natural {T' : C} {c₁' : A₁ ⊗ T' ⟶ T' ⊗ A₁} {c₂' : A₂ ⊗ T' ⟶ T' ⊗ A₂} (g : T ⟶ T')
    (n₁ : (A₁ ◁ g) ≫ c₁' = c₁ ≫ (g ▷ A₁)) (n₂ : (A₂ ◁ g) ≫ c₂' = c₂ ≫ (g ▷ A₂)) :
    ((A₁ ⊗ A₂) ◁ g) ≫ cab2 c₁' c₂' = cab2 c₁ c₂ ≫ (g ▷ (A₁ ⊗ A₂)) := by
  unfold cab2
  calc (A₁ ⊗ A₂) ◁ g ≫ (α_ A₁ A₂ T').hom ≫ A₁ ◁ c₂' ≫ (α_ A₁ T' A₂).inv ≫ c₁' ▷ A₂ ≫
        (α_ T' A₁ A₂).hom
      = (α_ A₁ A₂ T).hom ≫ A₁ ◁ ((A₂ ◁ g) ≫ c₂') ≫ (α_ A₁ T' A₂).inv ≫ c₁' ▷ A₂ ≫
          (α_ T' A₁ A₂).hom := by monoidal
    _ = (α_ A₁ A₂ T).hom ≫ A₁ ◁ c₂ ≫ (α_ A₁ T A₂).inv ≫ ((A₁ ◁ g) ≫ c₁') ▷ A₂ ≫
          (α_ T' A₁ A₂).hom := by rw [n₂]; monoidal
    _ = (α_ A₁ A₂ T).hom ≫ A₁ ◁ c₂ ≫ (α_ A₁ T A₂).inv ≫ (c₁ ≫ (g ▷ A₁)) ▷ A₂ ≫
          (α_ T' A₁ A₂).hom := by rw [n₁]
    _ = _ := by monoidal

end DetectorCableAlgebra

open DetectorCableAlgebra

/-- The ambient carrier of a range of `Tc`. -/
abbrev rangeCarrier (A : DaggerKaroubi (tcDagger Xs gens).toComplexDagger) : C := A.obj.X.obj.obj

/-- The ambient reading of a map of ranges of `Tc`. -/
abbrev rangeUnd {A B : DaggerKaroubi (tcDagger Xs gens).toComplexDagger} (g : A ⟶ B) :
    rangeCarrier A ⟶ rangeCarrier B := g.hom.f.hom.hom

namespace DetectorRanges

variable (R : DetectorRanges Xs gens)

/-- The passage of the carrier of the reading of a word through an ambient object, cabled from the
passages of the detectors. -/
def ambCable : (U : Word Ξ) → (T : C) →
    (rangeCarrier (real R.letter U) ⊗ T ⟶ T ⊗ rangeCarrier (real R.letter U))
  | .empty, T => (λ_ T).hom ≫ (ρ_ T).inv
  | .letter x, T => (Xs x).pass T
  | .tensor U₁ U₂, T => (α_ _ _ _).hom ≫ rangeCarrier (real R.letter U₁) ◁ ambCable U₂ T ≫
      (α_ _ _ _).inv ≫ ambCable U₁ T ▷ rangeCarrier (real R.letter U₂) ≫ (α_ _ _ _).hom

/-- The underlying map of a composite of range maps is the composite. -/
theorem und_comp {A B E : DaggerKaroubi (tcDagger Xs gens).toComplexDagger} (f : A ⟶ B)
    (g : B ⟶ E) : rangeUnd (f ≫ g) = rangeUnd f ≫ rangeUnd g := rfl

/-- The underlying crossing of a letter with a range is the projection of the letter followed by
    its passage. -/
theorem und_crossing_letter (x : Ξ) (Y : DaggerKaroubi (tcDagger Xs gens).toComplexDagger) :
    rangeUnd (R.tcRangeCentralLetters.crossing (.letter x) Y) =
      (R.proj x ⊗ₘ rangeUnd (𝟙 Y)) ≫ (Xs x).pass (rangeCarrier Y) := rfl

/-- The projection of the reading of a word, in the ambient. -/
abbrev projW (U : Word Ξ) : rangeCarrier (real R.letter U) ⟶ rangeCarrier (real R.letter U) :=
  rangeUnd (𝟙 (real R.letter U))

/-- The projection of a word of detectors is idempotent. -/
theorem projW_idem (U : Word Ξ) : R.projW U ≫ R.projW U = R.projW U := by
  rw [← und_comp, Category.comp_id]

/-- Every detector is natural for the underlying map of a range map. -/
theorem natural_und {A B : DaggerKaroubi (tcDagger Xs gens).toComplexDagger} (g : A ⟶ B) (x : Ξ) :
    (Xs x).Natural (rangeUnd g) := g.hom.f.hom.property x

/-- The projections of a word commute with its cabled passage. -/
theorem amb_proj_comm : ∀ (U : Word Ξ) (T : C),
    (R.projW U ▷ T) ≫ R.ambCable U T = R.ambCable U T ≫ (T ◁ R.projW U)
  | .empty, T => by
      change (𝟙 _ ▷ T) ≫ ((λ_ T).hom ≫ (ρ_ T).inv) = ((λ_ T).hom ≫ (ρ_ T).inv) ≫ (T ◁ 𝟙 _)
      simp
  | .letter x, T => R.proj_pass x T
  | .tensor U₁ U₂, T => cab2_comm (amb_proj_comm U₁ T) (amb_proj_comm U₂ T)

/-- The cabled passage is natural for maps natural for every detector. -/
theorem amb_natural : ∀ (U : Word Ξ) {T T' : C} (g : T ⟶ T') (_ : ∀ x, (Xs x).Natural g),
    (rangeCarrier (real R.letter U) ◁ g) ≫ R.ambCable U T' = R.ambCable U T ≫ (g ▷ _)
  | .empty, T, T', g, _ => by
      change (𝟙_ C ◁ g) ≫ ((λ_ T').hom ≫ (ρ_ T').inv) = ((λ_ T).hom ≫ (ρ_ T).inv) ≫ (g ▷ 𝟙_ C)
      monoidal
  | .letter x, T, T', g, hg => hg x
  | .tensor U₁ U₂, T, T', g, hg => cab2_natural g (amb_natural U₁ g hg) (amb_natural U₂ g hg)

/-- **The cabled half-braiding of a word, read in the ambient**: the cabled passage cut by the
projections of the word and of the range. -/
theorem und_crossing : ∀ (U : Word Ξ) (Y : DaggerKaroubi (tcDagger Xs gens).toComplexDagger),
    rangeUnd (R.tcRangeCentralLetters.crossing U Y) =
      (R.projW U ⊗ₘ rangeUnd (𝟙 Y)) ≫ R.ambCable U (rangeCarrier Y)
  | .letter x, Y => rfl
  | .empty, Y => by
      change ((𝟙 (𝟙_ C) ⊗ₘ rangeUnd (𝟙 Y)) ≫ (λ_ (rangeCarrier Y)).hom) ≫
          (rangeUnd (𝟙 Y) ≫ (ρ_ (rangeCarrier Y)).inv) =
        (𝟙 (𝟙_ C) ⊗ₘ rangeUnd (𝟙 Y)) ≫ ((λ_ (rangeCarrier Y)).hom ≫ (ρ_ (rangeCarrier Y)).inv)
      have q2 : rangeUnd (𝟙 Y) ≫ rangeUnd (𝟙 Y) = rangeUnd (𝟙 Y) := by rw [← und_comp, Category.comp_id]
      rw [MonoidalCategory.id_tensorHom, Category.assoc, ← Category.assoc (λ_ _).hom,
        ← leftUnitor_naturality, Category.assoc, ← Category.assoc (𝟙_ C ◁ rangeUnd (𝟙 Y)),
        ← MonoidalCategory.whiskerLeft_comp, q2]
  | .tensor U₁ U₂, Y => by
      change (((R.projW U₁ ⊗ₘ R.projW U₂) ⊗ₘ rangeUnd (𝟙 Y)) ≫ (α_ _ _ _).hom) ≫
          (R.projW U₁ ⊗ₘ rangeUnd (R.tcRangeCentralLetters.crossing U₂ Y)) ≫
          ((R.projW U₁ ⊗ₘ (rangeUnd (𝟙 Y) ⊗ₘ R.projW U₂)) ≫ (α_ _ _ _).inv) ≫
          (rangeUnd (R.tcRangeCentralLetters.crossing U₁ Y) ⊗ₘ R.projW U₂) ≫
          (((rangeUnd (𝟙 Y) ⊗ₘ R.projW U₁) ⊗ₘ R.projW U₂) ≫ (α_ _ _ _).hom) = _
      have q2 : rangeUnd (𝟙 Y) ≫ rangeUnd (𝟙 Y) = rangeUnd (𝟙 Y) := by rw [← und_comp, Category.comp_id]
      rw [und_crossing U₁ Y, und_crossing U₂ Y]
      exact cut_cable (R.projW_idem U₁) (R.projW_idem U₂) q2 (R.amb_proj_comm U₁ _)
        (R.amb_natural U₁ _ (natural_und (𝟙 Y))) (R.amb_proj_comm U₂ _)
        (R.amb_natural U₂ _ (natural_und (𝟙 Y)))

/-- Range maps are determined by their underlying maps. -/
theorem und_injective {A B : DaggerKaroubi (tcDagger Xs gens).toComplexDagger} {f g : A ⟶ B}
    (h : rangeUnd f = rangeUnd g) : f = g := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  exact (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ h)

/-- The underlying map of a range map between words is cut by the word projections. -/
theorem und_proj {U W : Word Ξ} (f : real R.letter U ⟶ real R.letter W) :
    rangeUnd f = R.projW U ≫ rangeUnd f ≫ R.projW W := by
  rw [← und_comp, ← und_comp, Category.id_comp, Category.comp_id]

/-- **Central maps from the ambient**: a map of readings of words whose ambient reading commutes
with the cabled passages of the detectors at every object of the ambient is central. -/
theorem isCentral_of_ambient {U W : Word Ξ} (f : real R.letter U ⟶ real R.letter W)
    (h : ∀ T : C, (rangeUnd f ▷ T) ≫ R.ambCable W T = R.ambCable U T ≫ (T ◁ rangeUnd f)) :
    IsCentral R.tcRangeCentralLetters f := by
  intro Y
  apply und_injective
  rw [und_comp, und_comp, R.und_crossing W Y, R.und_crossing U Y]
  set q := rangeUnd (𝟙 Y)
  have q2 : q ≫ q = q := by rw [← und_comp, Category.comp_id]
  have hfW : rangeUnd f ≫ R.projW W = rangeUnd f := by
    rw [R.und_proj f]; simp only [Category.assoc, R.projW_idem]
  have hUf : R.projW U ≫ rangeUnd f = rangeUnd f := by
    rw [R.und_proj f, ← Category.assoc, R.projW_idem]
  change (rangeUnd f ⊗ₘ q) ≫ (R.projW W ⊗ₘ q) ≫ R.ambCable W (rangeCarrier Y) =
    ((R.projW U ⊗ₘ q) ≫ R.ambCable U (rangeCarrier Y)) ≫ (q ⊗ₘ rangeUnd f)
  have nW := R.amb_natural W q (natural_und (𝟙 Y))
  have nU := R.amb_natural U q (natural_und (𝟙 Y))
  have pU := R.amb_proj_comm U (rangeCarrier Y)
  calc (rangeUnd f ⊗ₘ q) ≫ (R.projW W ⊗ₘ q) ≫ R.ambCable W (rangeCarrier Y)
      = (rangeUnd f ▷ _) ≫ ((_ ◁ q) ≫ R.ambCable W (rangeCarrier Y)) := by
        rw [← Category.assoc, tensorHom_comp_tensorHom, hfW, q2, MonoidalCategory.tensorHom_def,
          Category.assoc]
    _ = ((rangeUnd f ▷ _) ≫ R.ambCable W (rangeCarrier Y)) ≫ (q ▷ _) := by
        rw [nW, Category.assoc]
    _ = R.ambCable U (rangeCarrier Y) ≫ (q ⊗ₘ rangeUnd f) := by
        rw [h, Category.assoc, ← MonoidalCategory.tensorHom_def']
    _ = ((R.projW U ⊗ₘ q) ≫ R.ambCable U (rangeCarrier Y)) ≫ (q ⊗ₘ rangeUnd f) := by
        symm
        calc ((R.projW U ⊗ₘ q) ≫ R.ambCable U (rangeCarrier Y)) ≫ (q ⊗ₘ rangeUnd f)
            = (R.projW U ▷ _) ≫ ((_ ◁ q) ≫ R.ambCable U (rangeCarrier Y)) ≫ (q ⊗ₘ rangeUnd f) := by
              rw [MonoidalCategory.tensorHom_def]; simp only [Category.assoc]
          _ = ((R.projW U ▷ _) ≫ R.ambCable U (rangeCarrier Y)) ≫ (q ▷ _) ≫ (q ⊗ₘ rangeUnd f) := by
              rw [nU]; simp only [Category.assoc]
          _ = R.ambCable U (rangeCarrier Y) ≫ ((_ ◁ R.projW U) ≫ (q ▷ _)) ≫ (q ⊗ₘ rangeUnd f) := by
              rw [pU]; simp only [Category.assoc]
          _ = R.ambCable U (rangeCarrier Y) ≫ (q ⊗ₘ rangeUnd f) := by
              rw [← MonoidalCategory.tensorHom_def', tensorHom_comp_tensorHom, q2, hUf]

end DetectorRanges

end SymPlGH.Decision.Spaces.Pair
