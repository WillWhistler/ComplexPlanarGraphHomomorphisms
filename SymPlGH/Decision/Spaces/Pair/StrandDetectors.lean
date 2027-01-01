module

public import SymPlGH.Decision.Spaces.Pair.NaturalDetectorRanges
public import SymPlGH.Decision.Spaces.Words.PairGram

/-!
# The detectors of the ordinary branch from the passage of the strand

Section 43 (the aggregate `Z ⊂ A A` of Section 17 is the sole detector of the table of columns; its projection
is actual and its passage is the restricted structural cable, since the aggregate projection commutes with the
code passage by the grade readers, so opening gives precisely the restricted structural cable) and Section 17
(the bicharacter calculation gives trivial double braiding on opposite-grade pairs).

* `DetectorPassage.cable`: the passage of a product of two detectors, the second passing first; a map
  natural for both is natural for the cable (`cable_natural`).
* `strandXs`: from a passage `P` of the strand, the two detectors `P` (index `false`) and its cable
  `P P` (index `true`); a map natural for `P` is natural for both (`strandXs_natural`).
* `strandRanges`: the detector ranges with range `0` at `P` and a projection `Π` on `A A` at the cable,
  from the identities of `P` and `Π` (Section 43); `gradeZero_*`: the grade-zero pairs `Σ_a Π_a ⊗ Π_(-a)`
  of orthogonal natural grades are a natural self-adjoint idempotent.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace DetectorPassage

/-- The adjoint of the inverse associator is the associator. -/
theorem adjoint_associator_inv (X Y Z : C) : d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := by
  rw [← d.adjoint_associator, d.adjoint_adjoint]

/-- The passage of the cable of two detectors through an object: the second passes first. -/
def cablePass (X Y : DetectorPassage d) (T : C) : (X.obj ⊗ Y.obj) ⊗ T ⟶ T ⊗ (X.obj ⊗ Y.obj) :=
  (α_ _ _ _).hom ≫ X.obj ◁ Y.pass T ≫ (α_ _ _ _).inv ≫ X.pass T ▷ Y.obj ≫ (α_ _ _ _).hom

/-- The cabled passage past a tensor is the composite of the cabled passages past the factors. -/
theorem cablePass_tensor (X Y : DetectorPassage d) (T T' : C) :
    cablePass X Y (T ⊗ T') = (α_ _ _ _).inv ≫ cablePass X Y T ▷ T' ≫ (α_ _ _ _).hom ≫
      T ◁ cablePass X Y T' ≫ (α_ _ _ _).inv := by
  unfold cablePass
  first | rw [X.tensor, Y.tensor] | (rw [X.tensor]; dsimp only; rw [Y.tensor])
  calc _ = ((α_ _ _ _).hom ≫ X.obj ◁ (α_ _ _ _).inv ≫ X.obj ◁ Y.pass T ▷ T' ≫
          X.obj ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv) ≫
        ((X.obj ⊗ T) ◁ Y.pass T' ≫ X.pass T ▷ (T' ⊗ Y.obj)) ≫
        ((α_ _ _ _).hom ≫ T ◁ (α_ _ _ _).inv ≫ T ◁ X.pass T' ▷ Y.obj ≫ T ◁ (α_ _ _ _).hom ≫
          (α_ _ _ _).inv) := by monoidal
    _ = ((α_ _ _ _).hom ≫ X.obj ◁ (α_ _ _ _).inv ≫ X.obj ◁ Y.pass T ▷ T' ≫
          X.obj ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv) ≫
        (X.pass T ▷ (Y.obj ⊗ T') ≫ (T ⊗ X.obj) ◁ Y.pass T') ≫
        ((α_ _ _ _).hom ≫ T ◁ (α_ _ _ _).inv ≫ T ◁ X.pass T' ▷ Y.obj ≫ T ◁ (α_ _ _ _).hom ≫
          (α_ _ _ _).inv) := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- The cabled passage is a coisometry. -/
theorem cablePass_unitary (X Y : DetectorPassage d) (T : C) :
    d.adjoint (cablePass X Y T) ≫ cablePass X Y T = 𝟙 _ := by
  unfold cablePass
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_associator_inv, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Y.unitary, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, X.unitary, id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id]

/-- The cabled passage is an isometry. -/
theorem cablePass_unitary' (X Y : DetectorPassage d) (T : C) :
    cablePass X Y T ≫ d.adjoint (cablePass X Y T) = 𝟙 _ := by
  unfold cablePass
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_associator_inv, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, X.unitary', id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Y.unitary', MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.hom_inv_id]

/-- **The cable of two detectors.** -/
def cable (X Y : DetectorPassage d) : DetectorPassage d where
  obj := X.obj ⊗ Y.obj
  pass := cablePass X Y
  tensor := cablePass_tensor X Y
  unit := by
    unfold cablePass
    rw [X.unit, Y.unit]
    monoidal
  unitary := cablePass_unitary X Y
  unitary' := cablePass_unitary' X Y

/-- **A map natural for two detectors is natural for their cable.** -/
theorem cable_natural {X Y : DetectorPassage d} {T T' : C} {f : T ⟶ T'} (hX : X.Natural f)
    (hY : Y.Natural f) : (cable X Y).Natural f := by
  unfold Natural at *
  change (X.obj ⊗ Y.obj) ◁ f ≫ cablePass X Y T' = cablePass X Y T ≫ f ▷ (X.obj ⊗ Y.obj)
  unfold cablePass
  calc _ = (α_ _ _ _).hom ≫ X.obj ◁ (Y.obj ◁ f ≫ Y.pass T') ≫ (α_ _ _ _).inv ≫ X.pass T' ▷ Y.obj ≫
        (α_ _ _ _).hom := by monoidal
    _ = (α_ _ _ _).hom ≫ X.obj ◁ Y.pass T ≫ (α_ _ _ _).inv ≫ (X.obj ◁ f ≫ X.pass T') ▷ Y.obj ≫
        (α_ _ _ _).hom := by rw [hY]; monoidal
    _ = _ := by rw [hX]; monoidal

end DetectorPassage

/-! ### The grade-zero pairs -/

section GradeZero

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {X : C} (p : Γ → (X ⟶ X))

/-- For orthogonal idempotents `p`, the grade-zero pair projection is idempotent. -/
theorem gradeZero_idem (idem : ∀ a, p a ≫ p a = p a) (orth : ∀ a b, a ≠ b → p a ≫ p b = 0) :
    gradeZeroPairs p ≫ gradeZeroPairs p = gradeZeroPairs p := by
  classical
  simp only [gradeZeroPairs, Preadditive.sum_comp, Preadditive.comp_sum, tensorHom_comp_tensorHom]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [idem, idem]
  · intro b _ hb
    rw [orth b a hb, MonoidalPreadditive.zero_tensor]
  · simp

/-- For self-adjoint `p`, the grade-zero pair projection is self-adjoint. -/
theorem gradeZero_sa (selfAdj : ∀ a, d.adjoint (p a) = p a) :
    d.adjoint (gradeZeroPairs p) = gradeZeroPairs p := by
  simp only [gradeZeroPairs, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tensorHom_def, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, selfAdj,
    selfAdj, ← tensorHom_def', tensorHom_def]

/-- If every `p a` is natural, so is the grade-zero pair projection. -/
theorem gradeZero_natural (D : DetectorPassage d) (hp : ∀ a, D.Natural (p a)) :
    D.Natural (gradeZeroPairs p) := by
  classical
  unfold gradeZeroPairs
  induction (Finset.univ : Finset Γ) using Finset.induction_on with
  | empty => simpa using DetectorPassage.natural_zero (X := D)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine DetectorPassage.natural_add ?_ ih
    rw [tensorHom_def]
    exact DetectorPassage.natural_comp (DetectorPassage.natural_whiskerRight (hp a) _)
      (DetectorPassage.natural_whiskerLeft _ (hp (-a)))

end GradeZero

/-! ### The two detectors of the strand -/

variable (P : DetectorPassage d)

/-- The detectors of the strand: its passage (`false`) and the cable of two copies (`true`). -/
abbrev strandXs : Bool → DetectorPassage d
  | false => P
  | true => P.cable P

/-- A map natural for a detector is natural for every strand detector built from it. -/
theorem strandXs_natural {T T' : C} {f : T ⟶ T'} (hf : P.Natural f) : ∀ x, (strandXs P x).Natural f
  | false => hf
  | true => DetectorPassage.cable_natural hf hf

/-- The range projections: `0` at the strand, `Π` at the cable. -/
abbrev strandProj (pz : P.obj ⊗ P.obj ⟶ P.obj ⊗ P.obj) : ∀ x, (strandXs P x).obj ⟶ (strandXs P x).obj
  | false => 0
  | true => pz

/-- **The detector ranges of the ordinary branch** (Section 43): the passage of the strand natural for
itself, a natural self-adjoint idempotent `Π` on `A A` commuting with the cable passage and with trivial
double braiding, and the strand in the generators. -/
def strandRanges (gens : Set (NaturalCat (strandXs P))) (hT : (⟨P.obj⟩ : NaturalCat (strandXs P)) ∈ gens)
    (hself : ∀ T, P.Natural (P.pass T)) (pz : P.obj ⊗ P.obj ⟶ P.obj ⊗ P.obj) (hpz : P.Natural pz)
    (idem : pz ≫ pz = pz) (sa : d.adjoint pz = pz)
    (hpass : ∀ T : C, pz ▷ T ≫ (P.cable P).pass T = (P.cable P).pass T ≫ T ◁ pz)
    (hsymm : (pz ⊗ₘ pz) ≫ (P.cable P).pass (P.obj ⊗ P.obj) ≫ (P.cable P).pass (P.obj ⊗ P.obj) = pz ⊗ₘ pz) :
    DetectorRanges (strandXs P) gens where
  pass_natural x y T := by
    have h1 : P.Natural ((strandXs P x).pass T) := by
      cases x
      · exact hself T
      · change P.Natural (DetectorPassage.cablePass P P T)
        unfold DetectorPassage.cablePass
        have hinv : P.Natural (α_ P.obj T P.obj).inv := by
          have h := DetectorPassage.natural_adjoint (X := P) (DetectorPassage.natural_associator P.obj T P.obj)
          rwa [d.adjoint_associator] at h
        exact DetectorPassage.natural_comp (DetectorPassage.natural_associator _ _ _)
          (DetectorPassage.natural_comp (DetectorPassage.natural_whiskerLeft _ (hself T))
            (DetectorPassage.natural_comp hinv
              (DetectorPassage.natural_comp (DetectorPassage.natural_whiskerRight (hself T) _)
                (DetectorPassage.natural_associator _ _ _))))
    exact strandXs_natural P h1 y
  mem x := by
    cases x
    · exact TcProp.gen hT
    · exact TcProp.tensor (TcProp.gen hT) (TcProp.gen hT)
  proj := strandProj P pz
  proj_natural x y := by
    cases x
    · exact strandXs_natural P DetectorPassage.natural_zero y
    · exact strandXs_natural P hpz y
  idem x := by
    cases x
    · exact Limits.zero_comp
    · exact idem
  sa x := by
    cases x
    · exact map_zero _
    · exact sa
  proj_pass x T := by
    cases x
    · change (0 : P.obj ⟶ P.obj) ▷ T ≫ P.pass T = P.pass T ≫ T ◁ (0 : P.obj ⟶ P.obj)
      simp
    · exact hpass T
  symm x y := by
    cases x <;> cases y
    · exact (congrArg (· ≫ _) (MonoidalPreadditive.zero_tensor _)).trans ((Limits.zero_comp).trans (MonoidalPreadditive.zero_tensor _).symm)
    · exact (congrArg (· ≫ _) (MonoidalPreadditive.zero_tensor _)).trans ((Limits.zero_comp).trans (MonoidalPreadditive.zero_tensor _).symm)
    · exact (congrArg (· ≫ _) (MonoidalPreadditive.tensor_zero _)).trans ((Limits.zero_comp).trans (MonoidalPreadditive.tensor_zero _).symm)
    · exact hsymm

end SymPlGH.Decision.Spaces.Pair
