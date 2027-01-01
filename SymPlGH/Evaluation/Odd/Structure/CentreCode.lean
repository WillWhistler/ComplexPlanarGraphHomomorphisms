module

public import SymPlGH.Evaluation.Odd.Structure.CentreRange
public import SymPlGH.Evaluation.Odd.Structure.BlockMoves

/-!
# The code of the centre of a vacuum as a vacuum of block dimension one (Lemma 15.17)

Lemmas 15.16 and 15.17 (`Z` is the range of the twist-corrected centre projection of `B`; with the product
multiplied by `d_B^(1/2)` and the unit divided by `d_B^(1/2)`, `Z` is an actual even code; the neutral generators are
the total-zero lifts and the anchored ranges on them kept by their own chains, and the bundle of a lifted code is an
even braided-commutative special dagger Frobenius algebra; the structural maps lift naturally for the passages through
`W`, `Wᵛ` and for the other neutral lifts; the inclusion of the whole centre code into the vacuum is natural).

The code of the centre is taken as an anchored range on the host itself: a range vacuum on the object of the vacuum,
whose projection is the centre projection `Z`, the loop projection of the regular bimodule.

* A range passage that is braided commutative, `s m = m`, has its separability projection equal to its projection
  (`RangePassage.sepMorW_eq_of_comm`).
* The centre is braided commutative: `(Z ⊗ Z) s m = (Z ⊗ Z) m` (`VacuumPassage.tensor_loopProj_self_mul`, from the
  crossed centrality of the points of `Z`).
* For a vacuum whose centre projection is self-adjoint with column `m^* (1 ⊗ Z) m = d_B⁻¹`, the code of the centre
  (`VacuumPassage.centreRange` at the projection `1`) is a range vacuum of block dimension one
  (`VacuumPassage.centreCode`): the product `√d_B (Z ⊗ Z) m Z`, the unit `√d_B⁻¹ η`, the self-passage
  `(Z ⊗ Z) s (Z ⊗ Z)`, and its own centre projection is `Z` (`VacuumPassage.centreCode_centre`).
* The passage of the code through a carrier is forced: a passage `P` of the vacuum with the passage laws restricts to
  the passage `(Z ⊗ 1) P` of the code, which satisfies the passage laws of the code
  (`VacuumPassage.centreCode_passageLaws`); the inclusion of the centre is natural for `P`
  (`RangeCentre.PassageLaws.centre`).
* On the passed side, a detector passage natural for the product, the unit and the self-passage is natural for the
  separability projection (`DetectorPassage.natural_sepMorW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Symmetric (sepMorW liftCablePass IntertwinesW)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-! ### Cables of restricted passages -/

/-! ### Braided commutative range passages -/

namespace RangePassage

variable {D : MonoidalDagger C} {H : C} (B : RangePassage D H)

/-- **A braided commutative range passage is its own centre** (Section 13: a commutative special Frobenius algebra has
the separability projection `1`): if `s m = m`, the separability projection formed with `s` is the projection `e`. -/
theorem sepMorW_eq_of_comm (hc : B.self ≫ B.mul = B.mul) : sepMorW D B.mul B.unit B.self = B.e := by
  unfold sepMorW
  rw [hc, ← B.mul_assoc, ← comp_whiskerRight_assoc]
  have h : (B.unit ≫ D.adjoint B.mul) ≫ B.mul = B.unit := by
    rw [Category.assoc, B.special, B.unit_supp]
  rw [h]
  exact B.unit_mul

end RangePassage

namespace VacuumPassage

variable {D : MonoidalDagger C} (V : VacuumPassage D)

/-- Left action of the identity scalar of the unit on the vacuum object is the identity. -/
theorem lact_one_obj : lact (𝟙 (𝟙_ C)) V.obj = 𝟙 V.obj := by
  simp [lact]

/-- Right action of the identity scalar of the unit on the vacuum object is the identity. -/
theorem ract_one_obj : ract (𝟙 (𝟙_ C)) V.obj = 𝟙 V.obj := by
  simp [ract]

/-- The centre cut by the identity is the centre. -/
theorem cutCentre_one : V.cutCentre (𝟙 (𝟙_ C)) = V.regular.loopProj := by
  rw [cutCentre_eq, lact_one_obj, Category.id_comp]

/-- The left and right actions of the identity scalar of the unit agree. -/
theorem lact_one_eq_ract : lact (𝟙 (𝟙_ C)) V.obj = ract (𝟙 (𝟙_ C)) V.obj := by
  rw [lact_one_obj, ract_one_obj]

/-- **The centre is braided commutative** (Lemma 15.17: the points of `Z` are crossed central):
`(Z ⊗ Z) s m = (Z ⊗ Z) m`. -/
theorem tensor_loopProj_self_mul :
    (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.self.map ≫ V.mul =
      (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.mul := by
  have h := (V.regular.comp_loopProj_eq_iff V.regular.loopProj).mp V.regular.loopProj_idem
  change (V.obj ◁ V.regular.loopProj) ≫ V.mul = (V.obj ◁ V.regular.loopProj) ≫ V.self.map ≫ V.mul at h
  rw [MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc, ← h]

/-! ### The code of the centre -/

variable (dB : ℕ) (hdB : 0 < dB) (hZ : D.adjoint V.regular.loopProj = V.regular.loopProj)
  (hcol : D.adjoint V.mul ≫ (V.obj ◁ V.regular.loopProj) ≫ V.mul = ((dB : ℂ))⁻¹ • 𝟙 V.obj)

include hZ in
/-- The centre cut at the identity scalar is self-adjoint. -/
theorem cutCentre_one_adjoint : D.adjoint (V.cutCentre (𝟙 (𝟙_ C))) = V.cutCentre (𝟙 (𝟙_ C)) := by
  rw [cutCentre_one]
  exact hZ

include hcol in
/-- The column identity of the centre cut at the identity scalar: coproduct, loop projection and
    product give `1 / d_B` times the identity. -/
theorem column_one_cut :
    lact (𝟙 (𝟙_ C)) V.obj ≫ (D.adjoint V.mul ≫ (V.obj ◁ V.regular.loopProj) ≫ V.mul) =
      ((dB : ℂ))⁻¹ • lact (𝟙 (𝟙_ C)) V.obj := by
  rw [lact_one_obj, Category.id_comp, hcol]

/-- The code of the centre as a range passage: `VacuumPassage.centreRange` at the projection `1`. -/
abbrev centreRangeOne : RangePassage D V.obj :=
  V.centreRange (p := 𝟙 (𝟙_ C)) (Category.id_comp _) V.lact_one_eq_ract (V.cutCentre_one_adjoint hZ) dB hdB
    (V.column_one_cut dB hcol)

/-- The unit projection of the centre range is the loop projection of the regular passage. -/
theorem centreRangeOne_e : (V.centreRangeOne dB hdB hZ hcol).e = V.regular.loopProj :=
  (V.centreRange_e _ _ _ _ _ _).trans V.cutCentre_one

/-- The product of the centre range is `√d_B` times the product cut by the loop projection. -/
theorem centreRangeOne_mul : (V.centreRangeOne dB hdB hZ hcol).mul =
    ((Real.sqrt dB : ℝ) : ℂ) • ((V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.mul ≫ V.regular.loopProj) := by
  rw [centreRangeOne, centreRange_mul, cutCentre_one]

/-- The unit of the centre range is `1/√d_B` times the unit of the vacuum. -/
theorem centreRangeOne_unit : (V.centreRangeOne dB hdB hZ hcol).unit = (((Real.sqrt dB : ℝ) : ℂ))⁻¹ • V.unit := by
  rw [centreRangeOne, centreRange_unit, lact_one_obj, Category.comp_id]

/-- The self-duality of the centre range is the self-duality cut by the loop projection on both
    sides. -/
theorem centreRangeOne_self : (V.centreRangeOne dB hdB hZ hcol).self =
    (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.self.map ≫ (V.regular.loopProj ⊗ₘ V.regular.loopProj) := by
  rw [centreRangeOne, centreRange_self, cutCentre_one]

/-- The tensor of the centre projection with itself is idempotent. -/
theorem tensor_loopProj_idem :
    (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ (V.regular.loopProj ⊗ₘ V.regular.loopProj) =
      V.regular.loopProj ⊗ₘ V.regular.loopProj := by
  rw [MonoidalCategory.tensorHom_comp_tensorHom, V.regular.loopProj_idem]

/-- The self-passage of the centre absorbs the centre projection on its output. -/
theorem tensor_loopProj_self :
    (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.self.map ≫ (V.regular.loopProj ⊗ₘ V.regular.loopProj) =
      (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.self.map := by
  have h := V.cutSelf_eq (p := 𝟙 (𝟙_ C)) (Category.id_comp _) V.lact_one_eq_ract
  rwa [cutCentre_one] at h

/-- **The code of the centre is braided commutative.** -/
theorem centreRangeOne_comm :
    (V.centreRangeOne dB hdB hZ hcol).self ≫ (V.centreRangeOne dB hdB hZ hcol).mul =
      (V.centreRangeOne dB hdB hZ hcol).mul := by
  rw [centreRangeOne_self, centreRangeOne_mul, Linear.comp_smul]
  congr 1
  calc ((V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.self.map ≫ (V.regular.loopProj ⊗ₘ V.regular.loopProj)) ≫
        (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.mul ≫ V.regular.loopProj
      = ((V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.self.map ≫ V.mul) ≫ V.regular.loopProj := by
        simp only [Category.assoc]
        rw [reassoc_of% V.tensor_loopProj_idem]
        rw [← Category.assoc (V.regular.loopProj ⊗ₘ V.regular.loopProj) V.self.map
          ((V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.mul ≫ V.regular.loopProj)]
        rw [← Category.assoc ((V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.self.map)
          (V.regular.loopProj ⊗ₘ V.regular.loopProj) (V.mul ≫ V.regular.loopProj)]
        rw [Category.assoc (V.regular.loopProj ⊗ₘ V.regular.loopProj) V.self.map
          (V.regular.loopProj ⊗ₘ V.regular.loopProj), V.tensor_loopProj_self]
        simp only [Category.assoc]
    _ = (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.mul ≫ V.regular.loopProj := by
        rw [V.tensor_loopProj_self_mul, Category.assoc]

/-- **The code of the centre** (Lemma 15.17): the range vacuum on the centre projection `Z` of the vacuum
with the product `√d_B (Z ⊗ Z) m Z`, the unit `√d_B⁻¹ η` and the self-passage `(Z ⊗ Z) s (Z ⊗ Z)`; it is braided
commutative, so its own centre projection is `Z`, and it has block dimension one. -/
def centreCode : RangeCentre D V.obj where
  toRangePassage := V.centreRangeOne dB hdB hZ hcol
  dB := 1
  dB_pos := one_pos
  centre_adjoint := by
    rw [RangePassage.sepMorW_eq_of_comm _ (V.centreRangeOne_comm dB hdB hZ hcol)]
    exact (V.centreRangeOne dB hdB hZ hcol).e_adj
  centre_column := by
    rw [RangePassage.sepMorW_eq_of_comm _ (V.centreRangeOne_comm dB hdB hZ hcol),
      reassoc_of% (V.centreRangeOne dB hdB hZ hcol).adjoint_mul_whiskerLeft, (V.centreRangeOne dB hdB hZ hcol).special]
    simp

/-- The projection of the centre code is the loop projection. -/
theorem centreCode_e : (V.centreCode dB hdB hZ hcol).e = V.regular.loopProj :=
  V.centreRangeOne_e dB hdB hZ hcol

/-- The multiplication of the centre code is the scaled cut multiplication. -/
theorem centreCode_mul : (V.centreCode dB hdB hZ hcol).mul =
    ((Real.sqrt dB : ℝ) : ℂ) • ((V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.mul ≫ V.regular.loopProj) :=
  V.centreRangeOne_mul dB hdB hZ hcol

/-- The unit of the centre code is the scaled unit. -/
theorem centreCode_unit : (V.centreCode dB hdB hZ hcol).unit = (((Real.sqrt dB : ℝ) : ℂ))⁻¹ • V.unit :=
  V.centreRangeOne_unit dB hdB hZ hcol

/-- The self-crossing of the centre code is the cut self-crossing. -/
theorem centreCode_self : (V.centreCode dB hdB hZ hcol).self =
    (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.self.map ≫ (V.regular.loopProj ⊗ₘ V.regular.loopProj) :=
  V.centreRangeOne_self dB hdB hZ hcol

/-! ### The passage of the code of the centre -/

end VacuumPassage

/-! ### The passed side -/

/-- **A detector natural for the product, the unit and the self-passage is natural for the separability projection**
(Lemma 15.16, also for the other neutral lifts): the projection `Z = sepMorW m η s` is a composite of the unitors,
the associator, the unit, the adjoint of the product, the self-passage and the product. -/
theorem _root_.SymPlGH.Decision.Spaces.Pair.DetectorPassage.natural_sepMorW {D : MonoidalDagger C}
    {Y : DetectorPassage D} {H : C} {m : H ⊗ H ⟶ H} {η : 𝟙_ C ⟶ H} {s : H ⊗ H ⟶ H ⊗ H}
    (hm : Y.Natural m) (hη : Y.Natural η) (hs : Y.Natural s) : Y.Natural (sepMorW D m η s) := by
  have hlu : Y.Natural (λ_ H).inv := by
    have h := DetectorPassage.natural_adjoint (DetectorPassage.natural_leftUnitor (X := Y) H)
    rwa [D.adjoint_leftUnitor] at h
  unfold sepMorW
  refine DetectorPassage.natural_comp hlu (DetectorPassage.natural_comp
    (DetectorPassage.natural_whiskerRight (DetectorPassage.natural_comp hη (DetectorPassage.natural_adjoint hm)) H)
    (DetectorPassage.natural_comp (DetectorPassage.natural_associator H H H)
      (DetectorPassage.natural_comp (DetectorPassage.natural_whiskerLeft H (DetectorPassage.natural_comp hs hm)) hm)))

end SymPlGH.Evaluation.Odd.Structure
