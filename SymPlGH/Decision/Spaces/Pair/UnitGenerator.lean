module

public import SymPlGH.Decision.Spaces.Pair.Letter
public import SymPlGH.Evaluation.Odd.Detectors.RangeRetracts
public import SymPlGH.Evaluation.Odd.Record.VerPowerRetract
public import SymPlGH.Tensor.Symmetry.SymmetryInputPowers
public import SymPlGH.Tensor.Symmetry.ProjectionSplitting

/-!
# The super fibre of central letters with units

See Theorem 13.32 and Lemma 15.17 (the faithful symmetric `*`-functor `ω` into super Hilbert spaces), (Section 15).

Let `U` be the data of the pair criterion on finitely many central letters (`PairSetup`), and let every letter `b`
carry a central unit `𝟙 → D b` that vanishes only when the letter is a zero object. Then:

* the unit of a nonzero letter, normalized by its squared norm (a scalar, the unit being simple), splits off the
  full range of the letter (`PairSetup.exists_split_unit`);
* every letter is a retract of a single tensor power of the product of the nonzero letters: a nonzero letter splits
  off the product through the normalized units of the other letters (`exists_retract_listObj`), a letter whose
  identity vanishes is a zero object;
* so every scalar simple range maps nonzero into a power of that product (`simpleRetracts_of_letters`,
  `PairSetup.isPowerRetract_letter`), the input of `exists_unitarySuperFibre_of_powers` for the unitary super fibre
  of the ranges of central words (`PairSetup.exists_unitarySuperFibre_of_units_parity`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Evaluation.Symmetric SymPlGH.Tensor.Symmetry SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd.Detectors.Retracts (wordRange IsPowerRetract IsPowerRetract.of_retract
  simpleRetracts_of_letters)
open SymPlGH.Evaluation.Odd.Record (listObj exists_retract_listObj)

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {D : Λ → C} {d : MonoidalDagger C}

variable (D) in
/-- The letters that are not zero objects. -/
def nonzeroLetters [Fintype Λ] : List Λ := by
  classical
  exact (Finset.univ.filter fun b : Λ => 𝟙 (D b) ≠ 0).toList

/-- A letter is listed as nonzero exactly when its identity is nonzero. -/
theorem mem_nonzeroLetters [Fintype Λ] {b : Λ} : b ∈ nonzeroLetters D ↔ 𝟙 (D b) ≠ 0 := by
  classical
  unfold nonzeroLetters
  simp

/-- **The generator**: the product of the full ranges of the nonzero letters. -/
def unitGenerator [Fintype Λ] (Z : CentralLetters D d) : CentralRanges Z :=
  listObj (fun b : Λ => wordRange Z (.letter b)) (nonzeroLetters D)

namespace PairSetup

variable (U : PairSetup d D) (unit : ∀ b, 𝟙_ C ⟶ D b)
  (hc : ∀ b, IsCentral U.Z (U := .empty) (W := .letter b) (unit b))

/-- The unit of a letter, as a map of ranges of central words. -/
def unitP (b : Λ) : 𝟙_ (CentralRanges U.Z) ⟶ wordRange U.Z (.letter b) :=
  ObjectProperty.homMk ⟨⟨unit b, hc b⟩, by
    apply WideSubcategory.hom_ext
    change 𝟙 _ ≫ unit b ≫ 𝟙 _ = unit b
    rw [Category.id_comp, Category.comp_id]⟩

/-- **The normalized unit of a nonzero letter splits off its full range.** -/
theorem exists_split_unit (hzero : ∀ b, unit b = 0 → 𝟙 (D b) = 0) (b : Λ) (hb : 𝟙 (D b) ≠ 0) :
    ∃ w : wordRange U.Z (.letter b) ⟶ 𝟙_ (CentralRanges U.Z), U.unitP unit hc b ≫ w = 𝟙 _ := by
  let _ : RightRigidCategory (CentralWords U.Z) := centralRigid U.Q
  let e := DaggerKaroubi.monoidalDagger (centralDagger U.Z)
  obtain ⟨c, hcs⟩ := U.setting.unit.scalar (U.unitP unit hc b ≫ e.adjoint (U.unitP unit hc b))
  have hc0 : c ≠ 0 := by
    intro c0
    rw [c0, zero_smul] at hcs
    have h0 : U.unitP unit hc b = 0 := (U.setting.rows _).faithful _ _ (by
      have := congrArg (U.setting.rows _).functional hcs
      rw [map_zero] at this
      exact this)
    apply hb
    apply hzero b
    exact congrArg (fun f : 𝟙_ (CentralRanges U.Z) ⟶ wordRange U.Z (.letter b) => und f) h0
  refine ⟨c⁻¹ • e.adjoint (U.unitP unit hc b), ?_⟩
  have e1 : U.unitP unit hc b ≫ (c⁻¹ • e.adjoint (U.unitP unit hc b)) =
      c⁻¹ • (U.unitP unit hc b ≫ e.adjoint (U.unitP unit hc b)) := Linear.comp_smul _ _ _ _ _ _
  refine e1.trans ((congrArg (fun x : 𝟙_ (CentralRanges U.Z) ⟶ 𝟙_ (CentralRanges U.Z) => c⁻¹ • x) hcs).trans ?_)
  change c⁻¹ • c • 𝟙 (𝟙_ (CentralRanges U.Z)) = 𝟙 _
  rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]

include hc in
/-- When letters with zero unit are zero, every letter range is a retract of a power of the unit
    generator. -/
theorem isPowerRetract_letter [Fintype Λ] (hzero : ∀ b, unit b = 0 → 𝟙 (D b) = 0) (a : Λ) :
    IsPowerRetract (unitGenerator U.Z) (wordRange U.Z (.letter a)) := by
  classical
  by_cases ha : 𝟙 (D a) = 0
  · refine ⟨0, 0, 0, ?_⟩
    rw [Limits.zero_comp]
    symm
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply WideSubcategory.hom_ext
    exact ha
  · choose w hw using fun b : {b // 𝟙 (D b) ≠ 0} => U.exists_split_unit unit hc hzero b.1 b.2
    let w' : ∀ b : Λ, wordRange U.Z (.letter b) ⟶ 𝟙_ (CentralRanges U.Z) := fun b =>
      if hb : 𝟙 (D b) ≠ 0 then w ⟨b, hb⟩ else 0
    have hvw : ∀ b ∈ nonzeroLetters D, U.unitP unit hc b ≫ w' b = 𝟙 _ := by
      intro b hb
      have hb' : 𝟙 (D b) ≠ 0 := mem_nonzeroLetters.1 hb
      simp only [w']
      split
      · rename_i h
        exact hw ⟨b, h⟩
      · contradiction
    obtain ⟨i, p, hip⟩ := exists_retract_listObj (fun b : Λ => wordRange U.Z (.letter b))
      (U.unitP unit hc) w' _ hvw (mem_nonzeroLetters.2 ha)
    exact IsPowerRetract.of_retract i p hip ⟨1, (λ_ _).inv, (λ_ _).hom, Iso.inv_hom_id _⟩

end PairSetup

end SymPlGH.Decision.Spaces.Pair
