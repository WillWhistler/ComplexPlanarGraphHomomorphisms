module

public import SymPlGH.Decision.Spaces.Pair.UnitParity

/-!
# Lemma 15.44(iii): signed coordinates from a generating wire with units

A scalar calculus in the sense of Theorem 13.32 is built on the strings of one generating wire and its dual. Let `U`
be the data of the pair criterion on central letters `D : Λ → C` (any index type `Λ`), and let finitely many of the
letters, `g k`, be the letters of the generating wire, each with a central unit `𝟙 → D (g k)` that vanishes only on a
zero letter. If every letter is a retract, by central maps, of a word in the letters of the generating wire, then the
ranges of central words have signed coordinates: a faithful unitary symmetric functor into super Hilbert spaces, with
the parity trivial on every range whose cups are exchanged by the symmetry.

* `genWord`: a word in the letters of the generating wire, read as a word in the letters.
* `PairSetup.exists_split_generatorUnit`: the normalized unit of a nonzero letter of the generating wire splits off
  its full range.
* `PairSetup.isPowerRetract_genWord`: every word in the letters of the generating wire is a retract of one tensor
  power of the product of its nonzero letters.
* `PairSetup.exists_unitarySuperFibre_of_generators`: **Lemma 15.44(iii), signed coordinates**, from central
  retractions into words of the generating wire.
* `PairSetup.exists_unitarySuperFibre_of_generators_factor`: the same from central maps that are isometries up to a
  nonzero factor, and units with a nonzero Gram.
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
  simpleRetracts_of_letters fullObj_tensor_retract fullRange_retract)
open SymPlGH.Evaluation.Odd.Record (listObj exists_retract_listObj)

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

/-- **A word in the letters of the generating wire**, read as a word in the letters. -/
def genWord {κ Λ : Type} (g : κ → Λ) : Word κ → Word Λ
  | .empty => .empty
  | .letter k => .letter (g k)
  | .tensor V W => .tensor (genWord g V) (genWord g W)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {D : Λ → C} {d : MonoidalDagger C}

namespace PairSetup

variable (U : PairSetup d D) {κ : Type} (g : κ → Λ) (unit : ∀ k, 𝟙_ C ⟶ D (g k))
  (hc : ∀ k, IsCentral U.Z (U := .empty) (W := .letter (g k)) (unit k))

/-- The unit of a letter of the generating wire, as a map of ranges of central words. -/
def generatorUnitP (k : κ) : 𝟙_ (CentralRanges U.Z) ⟶ wordRange U.Z (.letter (g k)) :=
  ObjectProperty.homMk ⟨⟨unit k, hc k⟩, by
    apply WideSubcategory.hom_ext
    change 𝟙 _ ≫ unit k ≫ 𝟙 _ = unit k
    rw [Category.id_comp, Category.comp_id]⟩

/-- **The normalized unit of a nonzero letter of the generating wire splits off its full range.** -/
theorem exists_split_generatorUnit (hzero : ∀ k, unit k = 0 → 𝟙 (D (g k)) = 0) (k : κ) (hk : 𝟙 (D (g k)) ≠ 0) :
    ∃ w : wordRange U.Z (.letter (g k)) ⟶ 𝟙_ (CentralRanges U.Z), U.generatorUnitP g unit hc k ≫ w = 𝟙 _ := by
  let _ : RightRigidCategory (CentralWords U.Z) := centralRigid U.Q
  let e := DaggerKaroubi.monoidalDagger (centralDagger U.Z)
  obtain ⟨c, hcs⟩ := U.setting.unit.scalar (U.generatorUnitP g unit hc k ≫ e.adjoint (U.generatorUnitP g unit hc k))
  have hc0 : c ≠ 0 := by
    intro c0
    rw [c0, zero_smul] at hcs
    have h0 : U.generatorUnitP g unit hc k = 0 := (U.setting.rows _).faithful _ _ (by
      have := congrArg (U.setting.rows _).functional hcs
      rw [map_zero] at this
      exact this)
    apply hk
    apply hzero k
    exact congrArg (fun f : 𝟙_ (CentralRanges U.Z) ⟶ wordRange U.Z (.letter (g k)) => und f) h0
  refine ⟨c⁻¹ • e.adjoint (U.generatorUnitP g unit hc k), ?_⟩
  have e1 : U.generatorUnitP g unit hc k ≫ (c⁻¹ • e.adjoint (U.generatorUnitP g unit hc k)) =
      c⁻¹ • (U.generatorUnitP g unit hc k ≫ e.adjoint (U.generatorUnitP g unit hc k)) :=
    Linear.comp_smul _ _ _ _ _ _
  refine e1.trans ((congrArg (fun x : 𝟙_ (CentralRanges U.Z) ⟶ 𝟙_ (CentralRanges U.Z) => c⁻¹ • x) hcs).trans ?_)
  change c⁻¹ • c • 𝟙 (𝟙_ (CentralRanges U.Z)) = 𝟙 _
  rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-- The nonzero letters of the generating wire. -/
def nonzeroGenerators [Fintype κ] : List κ := by
  classical
  exact (Finset.univ.filter fun k : κ => 𝟙 (D (g k)) ≠ 0).toList

theorem mem_nonzeroGenerators [Fintype κ] {k : κ} : k ∈ nonzeroGenerators (D := D) g ↔ 𝟙 (D (g k)) ≠ 0 := by
  classical
  unfold nonzeroGenerators
  simp

/-- **The generating range**: the product of the full ranges of the nonzero letters of the generating wire. -/
def generatingRange [Fintype κ] : CentralRanges U.Z :=
  listObj (fun k : κ => wordRange U.Z (.letter (g k))) (nonzeroGenerators (D := D) g)

include hc in
/-- **Every letter of the generating wire is a retract of a power of the generating range.** -/
theorem isPowerRetract_generator [Fintype κ] (hzero : ∀ k, unit k = 0 → 𝟙 (D (g k)) = 0) (k : κ) :
    IsPowerRetract (U.generatingRange g) (wordRange U.Z (.letter (g k))) := by
  classical
  by_cases hk : 𝟙 (D (g k)) = 0
  · refine ⟨0, 0, 0, ?_⟩
    rw [Limits.zero_comp]
    symm
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply WideSubcategory.hom_ext
    exact hk
  · choose w hw using fun j : {j : κ // 𝟙 (D (g j)) ≠ 0} => U.exists_split_generatorUnit g unit hc hzero j.1 j.2
    let w' : ∀ j : κ, wordRange U.Z (.letter (g j)) ⟶ 𝟙_ (CentralRanges U.Z) := fun j =>
      if hj : 𝟙 (D (g j)) ≠ 0 then w ⟨j, hj⟩ else 0
    have hvw : ∀ j ∈ nonzeroGenerators (D := D) g, U.generatorUnitP g unit hc j ≫ w' j = 𝟙 _ := by
      intro j hj
      have hj' : 𝟙 (D (g j)) ≠ 0 := (mem_nonzeroGenerators g).1 hj
      simp only [w']
      split
      · rename_i h
        exact hw ⟨j, h⟩
      · contradiction
    obtain ⟨i, p, hip⟩ := exists_retract_listObj (fun j : κ => wordRange U.Z (.letter (g j)))
      (U.generatorUnitP g unit hc) w' _ hvw ((mem_nonzeroGenerators g).2 hk)
    exact IsPowerRetract.of_retract i p hip ⟨1, (λ_ _).inv, (λ_ _).hom, Iso.inv_hom_id _⟩

include hc in
/-- **Every word in the letters of the generating wire is a retract of a power of the generating range.** -/
theorem isPowerRetract_genWord [Fintype κ] (hzero : ∀ k, unit k = 0 → 𝟙 (D (g k)) = 0) :
    ∀ W : Word κ, IsPowerRetract (U.generatingRange g) (wordRange U.Z (genWord g W))
  | .empty => IsPowerRetract.unit _
  | .letter k => U.isPowerRetract_generator g unit hc hzero k
  | .tensor V W => by
      obtain ⟨i, p, h⟩ := fullObj_tensor_retract (centralDagger U.Z) (⟨genWord g V⟩ : CentralWords U.Z)
        ⟨genWord g W⟩
      exact IsPowerRetract.of_retract i p h
        ((isPowerRetract_genWord hzero V).tensor (isPowerRetract_genWord hzero W))

include hc in
/-- **Lemma 15.44(iii), signed coordinates from a generating wire**: let finitely many letters `g k` of the data of
the pair criterion carry central units `𝟙 → D (g k)` vanishing only on zero letters, and let every letter be a
retract, by central maps, of a word in the letters `g k`. Then the ranges of central words have a faithful unitary
symmetric functor into super Hilbert spaces with ordinary positive bends, whose parity is the identity on every range
with cups exchanged by the symmetry. -/
theorem exists_unitarySuperFibre_of_generators [Fintype κ] (hzero : ∀ k, unit k = 0 → 𝟙 (D (g k)) = 0)
    (gen : ∀ a : Λ, ∃ (W : Word κ) (i : real D (.letter a) ⟶ real D (genWord g W))
      (p : real D (genWord g W) ⟶ real D (.letter a)), IsCentral U.Z i ∧ IsCentral U.Z p ∧ i ≫ p = 𝟙 _) :
    ∃ ω : UnitarySuperFibre (CentralRanges U.Z) (DaggerKaroubi.monoidalDagger (centralDagger U.Z)),
      ∀ (X : CentralRanges U.Z) (P : ConjugatePair (DaggerKaroubi.monoidalDagger (centralDagger U.Z)) X),
        P.r ≫ (β_ P.dual X).hom = P.s → ω.γ X = 1 := by
  classical
  let _ : RightRigidCategory (CentralWords U.Z) := centralRigid U.Q
  let _ : RightRigidCategory (CentralRanges U.Z) := U.rigid
  have : IsIdempotentComplete (CentralRanges U.Z) :=
    daggerKaroubi_isIdempotentComplete (centralDagger U.Z) (centralRowState _ U.rows)
      (fun X => central_finiteDimensional U.fin X X)
  have letters : ∀ a : Λ, IsPowerRetract (U.generatingRange g) (wordRange U.Z (.letter a)) := fun a => by
    obtain ⟨W, i, p, hi, hp, h⟩ := gen a
    obtain ⟨i', p', h'⟩ := fullRange_retract U.Z i p hi hp h
    exact IsPowerRetract.of_retract i' p' h' (U.isPowerRetract_genWord g unit hc hzero W)
  obtain ⟨ω, h, -⟩ := exists_unitarySuperFibre_of_powers (DaggerKaroubi.monoidalDagger (centralDagger U.Z))
    U.setting.unitary U.setting.rows
    (fun X Y => Fibres.range_finiteDimensional _ (central_finiteDimensional U.fin) X Y) U.setting.unit _
    (simpleRetracts_of_letters U.Z letters)
  exact ⟨ω, h⟩

include hc in
/-- **Lemma 15.44(iii), signed coordinates from a generating wire, with isometries up to a factor**: the units of
the letters `g k` have nonzero Grams `u^* u = c 1`, and every letter is carried into a word in the letters `g k` by a
central map `f` with `f^* f = r 1`, `r ≠ 0`. -/
theorem exists_unitarySuperFibre_of_generators_factor [Fintype κ]
    (hgram : ∀ k, ∃ c : ℂ, c ≠ 0 ∧ unit k ≫ d.adjoint (unit k) = c • 𝟙 _)
    (gen : ∀ a : Λ, ∃ (W : Word κ) (f : real D (.letter a) ⟶ real D (genWord g W)) (r : ℂ), r ≠ 0 ∧
      IsCentral U.Z f ∧ f ≫ d.adjoint f = r • 𝟙 _) :
    ∃ ω : UnitarySuperFibre (CentralRanges U.Z) (DaggerKaroubi.monoidalDagger (centralDagger U.Z)),
      ∀ (X : CentralRanges U.Z) (P : ConjugatePair (DaggerKaroubi.monoidalDagger (centralDagger U.Z)) X),
        P.r ≫ (β_ P.dual X).hom = P.s → ω.γ X = 1 := by
  refine U.exists_unitarySuperFibre_of_generators g unit hc (fun k hk => ?_) (fun a => ?_)
  · obtain ⟨c, hc0, hcu⟩ := hgram k
    exfalso
    rw [hk, Limits.zero_comp] at hcu
    have : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) = c⁻¹ • (c • 𝟙 (𝟙_ C)) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
    exact U.ne (by rw [this, ← hcu, smul_zero])
  · obtain ⟨W, f, r, hr, hf, hff⟩ := gen a
    refine ⟨W, f, r⁻¹ • d.adjoint f, hf, isCentral_smul _ (isCentral_adjoint hf), ?_⟩
    rw [Linear.comp_smul, hff, smul_smul, inv_mul_cancel₀ hr, one_smul]

end PairSetup

end SymPlGH.Decision.Spaces.Pair
