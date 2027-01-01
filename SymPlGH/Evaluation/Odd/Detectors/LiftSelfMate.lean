module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftDuals
public import SymPlGH.Evaluation.Odd.Detectors.LiftCoordinates

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Frobenius cup of a probe power and the self-mate lifts (Section 44 and Lemma 15.16)

Section 44 and Lemma 15.16 (the total-zero projection is closed under the reversal of grades, Section 15).

* `ChainData.ProbeSide.chainCup s n`: the Frobenius cup of the power `Pⁿ` of a probe, the nested Frobenius cups
  `μ^* η` followed by the identification of the reversed power with `Pⁿ`; `chainCup D b n` for the probe of the
  side `b`;
* `Alpha.wcupPow_hom`: the Frobenius cup of the chain word `Pⁿ` in the words of the lift alphabet reads
  as `chainCup` through the reading of `Pⁿ`;
* `Alpha.selfMate_of_chainCup`: lifts whose projections are their own mates under `chainCup` satisfy
  `SelfMate`;
* `ProbeCoordinates.lift_chainSelfMate`: the lift of coordinates carrying their cup to `chainCup` is its
  own mate under `chainCup` (the vacuum lift and the pair lift, with `vacuumProj_reversedTranspose` and
  `totalZeroPair_reversedTranspose`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The nested cup is natural in the inner duality. -/
theorem nestCup_comp {X₁ Y₁ X₂ Y₂ X₂' Y₂' : C} (η₁ : 𝟙_ C ⟶ X₁ ⊗ Y₁) (η₂ : 𝟙_ C ⟶ X₂ ⊗ Y₂)
    (f : X₂ ⟶ X₂') (g : Y₂ ⟶ Y₂') :
    nestCup η₁ (η₂ ≫ (f ⊗ₘ g)) = nestCup η₁ η₂ ≫ ((X₁ ◁ f) ⊗ₘ (g ▷ Y₁)) := by
  unfold nestCup
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal



end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}


variable {D : ChainData d act}

namespace ProbeSide

variable (s : D.ProbeSide)

/-- The reversed power `(Pⁿ)ᵛ = P ⊗ … ⊗ P` of a probe, bracketed from the left. -/
def revPower : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => revPower n ⊗ s.probe.obj

/-- The nested Frobenius cup of `Pⁿ ⊗ (Pⁿ)ᵛ`. -/
def cupRev : ∀ n, 𝟙_ C ⟶ s.power n ⊗ s.revPower n
  | 0 => (λ_ _).inv
  | n + 1 => nestCup (s.probe.unit ≫ d.adjoint s.probe.mul) (cupRev n)

/-- The shift `Pⁿ ⊗ P ≅ P ⊗ Pⁿ`. -/
def powShift : ∀ n, s.power n ⊗ s.probe.obj ≅ s.probe.obj ⊗ s.power n
  | 0 => λ_ _ ≪≫ (ρ_ _).symm
  | n + 1 => α_ _ _ _ ≪≫ whiskerLeftIso _ (powShift n)

/-- The identification `(Pⁿ)ᵛ ≅ Pⁿ`. -/
def revIso : ∀ n, s.revPower n ≅ s.power n
  | 0 => Iso.refl _
  | n + 1 => whiskerRightIso (revIso n) _ ≪≫ s.powShift n

/-- **The Frobenius cup of the power `Pⁿ`** of a probe. -/
def chainCup (n : ℕ) : 𝟙_ C ⟶ s.power n ⊗ s.power n :=
  s.cupRev n ≫ _ ◁ (s.revIso n).hom

end ProbeSide

variable (D)

/-- The reversed power of the probe of a side. -/
abbrev revPower (b : Bool) (n : ℕ) : C := (D.side b).revPower n

/-- The nested Frobenius cup of the power of the probe of a side and its reverse. -/
abbrev cupRev (b : Bool) (n : ℕ) : 𝟙_ C ⟶ (D.side b).power n ⊗ D.revPower b n := (D.side b).cupRev n

/-- The shift of the power of the probe of a side. -/
abbrev powShift (b : Bool) (n : ℕ) : (D.side b).power n ⊗ (D.side b).probe.obj ≅
    (D.side b).probe.obj ⊗ (D.side b).power n :=
  (D.side b).powShift n

/-- The identification of the reversed power of the probe of a side. -/
abbrev revIso (b : Bool) (n : ℕ) : D.revPower b n ≅ (D.side b).power n := (D.side b).revIso n

/-- **The Frobenius cup of the power `Pⁿ`** of the probe of a side. -/
abbrev chainCup (b : Bool) (n : ℕ) : 𝟙_ C ⟶ (D.side b).power n ⊗ (D.side b).power n := (D.side b).chainCup n

end SymPlGH.Evaluation.Odd.Chains.ChainData

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  LiftDagger
open scoped Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}



namespace Alpha

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))

/-- The reversed power read as the reversed chain word. -/
def revRead (b : Pk) : ∀ n, (S b).revPower n ⟶ aread (lobj X) (revWord (Ξ := Ξ) b n)
  | 0 => 𝟙 _
  | n + 1 => revRead b n ▷ (S b).probe.obj

/-- The underlying chain cups are the powers of the probe cups read through the chain. -/
theorem wcup_hom (b : Pk) : ∀ n,
    (wcup (d := d) X b n).hom = (S b).cupRev n ≫ (powRead X b n ⊗ₘ revRead X b n)
  | 0 => by
    change (λ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    simp
  | n + 1 => by
    change nestCup ((S b).probe.unit ≫ d.adjoint (S b).probe.mul) (wcup (d := d) X b n).hom =
      nestCup ((S b).probe.unit ≫ d.adjoint (S b).probe.mul) ((S b).cupRev n) ≫
        ((_ ◁ powRead X b n) ⊗ₘ (revRead X b n ▷ _))
    rw [wcup_hom b n, nestCup_comp]

/-- The chain shifts are the probe power shifts read through the chain. -/
theorem wshift_hom (b : Pk) : ∀ n,
    (powRead X b n ▷ _) ≫ (wshift X b n).hom.hom = ((S b).powShift n).hom ≫ (_ ◁ powRead X b n)
  | 0 => by
    change (𝟙 (𝟙_ C) ▷ _) ≫ ((λ_ _).hom ≫ (ρ_ _).inv) = ((λ_ _).hom ≫ (ρ_ _).inv) ≫ (_ ◁ 𝟙 (𝟙_ C))
    simp
  | n + 1 => by
    have h := wshift_hom b n
    change ((_ ◁ powRead X b n) ▷ _) ≫ ((α_ _ _ _).hom ≫ (_ ◁ (wshift X b n).hom.hom)) =
      ((α_ _ _ _).hom ≫ (_ ◁ ((S b).powShift n).hom)) ≫ (_ ◁ (_ ◁ powRead X b n))
    rw [← Category.assoc, MonoidalCategory.associator_naturality_middle, Category.assoc]
    erw [← MonoidalCategory.whiskerLeft_comp, h, MonoidalCategory.whiskerLeft_comp]
    exact (Category.assoc _ _ _).symm

/-- The reversal isomorphisms are the probe reversals read through the chain. -/
theorem wrevIso_hom (b : Pk) : ∀ n,
    revRead X b n ≫ (wrevIso X b n).hom.hom = ((S b).revIso n).hom ≫ powRead X b n
  | 0 => by
    change 𝟙 (𝟙_ C) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 (𝟙_ C)
    simp
  | n + 1 => by
    have h := wrevIso_hom b n
    have s := wshift_hom X b n
    change (revRead X b n ▷ _) ≫ (((wrevIso X b n).hom.hom ▷ _) ≫ (wshift X b n).hom.hom) =
      ((((S b).revIso n).hom ▷ _) ≫ ((S b).powShift n).hom) ≫ (_ ◁ powRead X b n)
    erw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, h, MonoidalCategory.comp_whiskerRight,
      Category.assoc, s]
    exact (Category.assoc _ _ _).symm

/-- **The Frobenius cup of the chain word `Pⁿ` reads as `chainCup`** through the reading of `Pⁿ`. -/
theorem wcupPow_hom (b : Pk) (n : ℕ) :
    (wcupPow (d := d) X b n).hom = (S b).chainCup n ≫ (powRead X b n ⊗ₘ powRead X b n) := by
  change (wcup (d := d) X b n).hom ≫ (_ ◁ (wrevIso X b n).hom.hom) = _
  rw [wcup_hom, ChainData.ProbeSide.chainCup]
  erw [Category.assoc]
  rw [Category.assoc ((S b).cupRev n)]
  refine congrArg ((S b).cupRev n ≫ ·) ?_
  calc (powRead X b n ⊗ₘ revRead X b n) ≫ (_ ◁ (wrevIso X b n).hom.hom)
      = powRead X b n ⊗ₘ (revRead X b n ≫ (wrevIso X b n).hom.hom) := by
        rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
    _ = powRead X b n ⊗ₘ (((S b).revIso n).hom ≫ powRead X b n) := by rw [wrevIso_hom]
    _ = _ := by
        rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]


/-- Sandwiching an endomorphism of the power by the reading passes through `powRead ⊗ powRead` on
    the left factor. -/
theorem powRead_sandwich_right (b : Pk) (n : ℕ) (E : (S b).power n ⟶ (S b).power n) :
    (powRead X b n ⊗ₘ powRead X b n) ≫ ((d.adjoint (powRead X b n) ≫ E ≫ powRead X b n) ▷ _) =
      (E ▷ _) ≫ (powRead X b n ⊗ₘ powRead X b n) := by
  rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    ← Category.assoc (powRead X b n), powRead_iso, Category.id_comp, Category.comp_id, Category.id_comp]

/-- Sandwiching an endomorphism of the power by the reading passes through `powRead ⊗ powRead` on
    the right factor. -/
theorem powRead_sandwich_left (b : Pk) (n : ℕ) (E : (S b).power n ⟶ (S b).power n) :
    (powRead X b n ⊗ₘ powRead X b n) ≫ (_ ◁ (d.adjoint (powRead X b n) ≫ E ≫ powRead X b n)) =
      (_ ◁ E) ≫ (powRead X b n ⊗ₘ powRead X b n) := by
  rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    ← Category.assoc (powRead X b n), powRead_iso, Category.id_comp, Category.comp_id, Category.id_comp]

/-- **The self-mate lifts in the detector form** (Section 44): lifts whose projections are their own
mates under the Frobenius cup `chainCup` of their powers satisfy `SelfMate`. -/
theorem selfMate_of_chainCup
    (h : ∀ x, (S (side x)).chainCup (X x).n ≫ ((X x).proj ▷ _) =
      (S (side x)).chainCup (X x).n ≫ (_ ◁ (X x).proj)) :
    SelfMate (d := d) X := by
  intro x
  ext
  change (wcupPow (d := d) X (side x) (X x).n).hom ≫
      ((d.adjoint ((X x).incl ≫ powRead X (side x) (X x).n) ≫ ((X x).incl ≫ powRead X (side x) (X x).n)) ▷ _) =
    (wcupPow (d := d) X (side x) (X x).n).hom ≫
      (_ ◁ (d.adjoint ((X x).incl ≫ powRead X (side x) (X x).n) ≫ ((X x).incl ≫ powRead X (side x) (X x).n)))
  have e : d.adjoint ((X x).incl ≫ powRead X (side x) (X x).n) ≫ ((X x).incl ≫ powRead X (side x) (X x).n) =
      d.adjoint (powRead X (side x) (X x).n) ≫ (X x).proj ≫ powRead X (side x) (X x).n := by
    rw [adjoint_comp']
    simp only [TotalZeroLift.proj, Category.assoc]
  rw [e, wcupPow_hom]
  have hr := powRead_sandwich_right X (side x) (X x).n (X x).proj
  have hl := powRead_sandwich_left X (side x) (X x).n (X x).proj
  set pr := powRead X (side x) (X x).n
  set F := d.adjoint pr ≫ (X x).proj ≫ pr
  calc ((S (side x)).chainCup (X x).n ≫ (pr ⊗ₘ pr)) ≫ (F ▷ aread (lobj X) (powWord (side x) (X x).n))
      = (S (side x)).chainCup (X x).n ≫ ((pr ⊗ₘ pr) ≫ (F ▷ aread (lobj X) (powWord (side x) (X x).n))) :=
        Category.assoc _ _ _
    _ = (S (side x)).chainCup (X x).n ≫ (((X x).proj ▷ _) ≫ (pr ⊗ₘ pr)) := by rw [hr]
    _ = ((S (side x)).chainCup (X x).n ≫ ((X x).proj ▷ _)) ≫ (pr ⊗ₘ pr) := (Category.assoc _ _ _).symm
    _ = ((S (side x)).chainCup (X x).n ≫ (_ ◁ (X x).proj)) ≫ (pr ⊗ₘ pr) := by rw [h x]
    _ = (S (side x)).chainCup (X x).n ≫ ((_ ◁ (X x).proj) ≫ (pr ⊗ₘ pr)) := Category.assoc _ _ _
    _ = (S (side x)).chainCup (X x).n ≫ ((pr ⊗ₘ pr) ≫ (aread (lobj X) (powWord (side x) (X x).n) ◁ F)) := by
        rw [hl]
    _ = _ := (Category.assoc _ _ _).symm

end Alpha

/-- The lift of coordinates carrying their cup to the Frobenius cup of `Pⁿ` is its own mate under it. -/
theorem ProbeCoordinates.lift_chainSelfMate {D : ChainData d act} {s : D.ProbeSide} {n : ℕ} {I : Type} [Fintype I]
    [DecidableEq I] (Φ : ProbeCoordinates s n I) (hcup : Φ.cup = s.chainCup n)
    (A : Matrix I I ℂ) (hn : Φ.natural A) (hb : Φ.bank A) (herm : Aᴴ = A) (idem : A * A = A)
    (mate : (Aᵀ).submatrix Φ.rev Φ.rev = A) :
    s.chainCup (Φ.lift A hn hb herm idem).n ≫ ((Φ.lift A hn hb herm idem).proj ▷ _) =
      s.chainCup (Φ.lift A hn hb herm idem).n ≫ (_ ◁ (Φ.lift A hn hb herm idem).proj) := by
  have h := Φ.lift_selfMate A hn hb herm idem mate
  rw [hcup] at h
  exact h

end SymPlGH.Evaluation.Odd.Detectors
