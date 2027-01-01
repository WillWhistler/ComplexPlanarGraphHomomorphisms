module

public import SymPlGH.Decision.Spaces.Pair.UnitGenerator

/-!
# The parity of the super fibre of central letters with units

Theorem 13.32 (signs and the choice of cups: the parity is trivial on an object whose cups are
exchanged by the symmetry), (Lemma 15.17).

When every central letter carries a central unit vanishing only on a zero letter, the letters are retracts of a
single power of the product of the nonzero letters (`PairSetup.isPowerRetract_letter`), so
`exists_unitarySuperFibre_of_powers` gives a unitary super fibre of the ranges of central words; its trace test makes
the parity the identity on every range with a conjugate pair whose cups are exchanged by the symmetry
(`PairSetup.exists_unitarySuperFibre_of_units_parity`, and without the parity
`PairSetup.exists_unitarySuperFibre_of_units`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Evaluation.Symmetric SymPlGH.Tensor.Symmetry SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd.Detectors.Retracts (simpleRetracts_of_letters)

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {D : Λ → C} {d : MonoidalDagger C}

namespace PairSetup

variable (U : PairSetup d D) (unit : ∀ b, 𝟙_ C ⟶ D b)
  (hc : ∀ b, IsCentral U.Z (U := .empty) (W := .letter b) (unit b))

include hc in
/-- **The unitary super fibre of the ranges of central words with units, with its parity**: the parity is the
identity on every range with a conjugate pair whose cups are exchanged by the symmetry. -/
theorem exists_unitarySuperFibre_of_units_parity [Fintype Λ] (hzero : ∀ b, unit b = 0 → 𝟙 (D b) = 0) :
    ∃ ω : UnitarySuperFibre (CentralRanges U.Z) (DaggerKaroubi.monoidalDagger (centralDagger U.Z)),
      ∀ (X : CentralRanges U.Z) (P : ConjugatePair (DaggerKaroubi.monoidalDagger (centralDagger U.Z)) X),
        P.r ≫ (β_ P.dual X).hom = P.s → ω.γ X = 1 := by
  classical
  let _ : RightRigidCategory (CentralWords U.Z) := centralRigid U.Q
  let _ : RightRigidCategory (CentralRanges U.Z) := U.rigid
  have : IsIdempotentComplete (CentralRanges U.Z) :=
    daggerKaroubi_isIdempotentComplete (centralDagger U.Z) (centralRowState _ U.rows)
      (fun X => central_finiteDimensional U.fin X X)
  obtain ⟨ω, h, -⟩ := exists_unitarySuperFibre_of_powers (DaggerKaroubi.monoidalDagger (centralDagger U.Z))
    U.setting.unitary U.setting.rows
    (fun X Y => Fibres.range_finiteDimensional _ (central_finiteDimensional U.fin) X Y) U.setting.unit _
    (simpleRetracts_of_letters U.Z fun a => U.isPowerRetract_letter unit hc hzero a)
  exact ⟨ω, h⟩

include hc in
/-- **The unitary super fibre of the ranges of central words with units** (Theorem 13.32 and Lemma 15.17): a
faithful unitary symmetric functor into super Hilbert spaces with ordinary positive bends, when every letter has a
central unit vanishing only on a zero letter. -/
theorem exists_unitarySuperFibre_of_units [Fintype Λ] (hzero : ∀ b, unit b = 0 → 𝟙 (D b) = 0) :
    Nonempty (UnitarySuperFibre (CentralRanges U.Z) (DaggerKaroubi.monoidalDagger (centralDagger U.Z))) :=
  let ⟨ω, _⟩ := U.exists_unitarySuperFibre_of_units_parity unit hc hzero
  ⟨ω⟩

end PairSetup

end SymPlGH.Decision.Spaces.Pair
