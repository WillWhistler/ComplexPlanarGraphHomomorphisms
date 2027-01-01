module

public import SymPlGH.Decision.Spaces.Pair.Remainders

/-!
# Duals of the remainders and of the words in `D`

Lemma 43.2: the remainder spaces are read through duals of the remainders
and of the symmetric words. The letters `P` are self-dual in the target, hence in its
self-adjoint ranges (`inclPairing`); `L` is the orthogonal sum of realized ranges of central
words, which have duals, and its conjugate is the sum of their conjugates (`Lpair`); the
remainders are tensor products of these (`remPair`). The words in `D` pair with their reversed
conjugate words (`dualD`, `pairD`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Tensor.Symmetry

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {Zl : Λ → C} {d : MonoidalDagger C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] IdempotentCompletion.symmetric

/-- **An exact pairing of the target** as an exact pairing of ranges of identities. -/
@[instance_reducible]
def inclPairing (X Y : C) [ExactPairing X Y] : ExactPairing (incl d X) (incl d Y) where
  coevaluation' := fullMap (A := 𝟙_ _) rfl (incl_tensor_p X Y) (η_ X Y)
  evaluation' := fullMap (B := 𝟙_ _) (incl_tensor_p Y X) rfl (ε_ X Y)
  coevaluation_evaluation' := by
    apply DaggerKaroubi.underlying_injective
    change (𝟙 Y ⊗ₘ η_ X Y) ≫ ((𝟙 Y ⊗ₘ (𝟙 X ⊗ₘ 𝟙 Y)) ≫ (α_ Y X Y).inv) ≫ (ε_ X Y ⊗ₘ 𝟙 Y) =
      ((𝟙 Y ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ Y).hom) ≫ (𝟙 Y ≫ (λ_ Y).inv)
    simp
  evaluation_coevaluation' := by
    apply DaggerKaroubi.underlying_injective
    change (η_ X Y ⊗ₘ 𝟙 X) ≫ (((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (α_ X Y X).hom) ≫ (𝟙 X ⊗ₘ ε_ X Y) =
      ((𝟙 (𝟙_ C) ⊗ₘ 𝟙 X) ≫ (λ_ X).hom) ≫ (𝟙 X ≫ (ρ_ X).inv)
    simp

namespace PairSetup

variable (U : PairSetup d Zl) {Γ : Type} [Fintype Γ] (lt : Γ → Λ) (sums : HasOrthSums d)

/-- The conjugate pair of the unit. -/
def unitPair : ConjugatePair (DaggerKaroubi.monoidalDagger d) (𝟙_ (TargetRanges d)) :=
  ConjugatePair.ofExactPairing (X := 𝟙_ _) (𝟙_ _)

/-- The realized conjugate pairs of the negative parts. -/
def negPair (k : Fin (Fintype.card Γ)) :
    ConjugatePair (DaggerKaroubi.monoidalDagger d) (U.negSummand lt k) :=
  letI := U.rigid
  realizePair (ConjugatePair.ofRightDual (d := DaggerKaroubi.monoidalDagger (centralDagger U.Z)) _)

include sums in
/-- There is a target range with an orthogonal decomposition into the duals of the negative pairs. -/
theorem exists_Lbar : ∃ S : TargetRanges d,
    Nonempty (OrthDecomp (DaggerKaroubi.monoidalDagger d) S _ (fun k => (U.negPair lt k).dual)) :=
  range_has_orth_sums sums _ _

/-- **The conjugate pair of `L^ε`**: the sum of the conjugate pairs of the negative parts. -/
def Lpair : ∀ b, ConjugatePair (DaggerKaroubi.monoidalDagger d) (U.Lpow lt sums b)
  | false => unitPair
  | true => ConjugatePair.directSum (U.negPair lt) (U.Ldecomp lt sums)
      (U.exists_Lbar lt sums).choose_spec.some

variable [LinearOrder Γ] (Pc : Γ → C) (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))

/-- The conjugate pairs of the words in the letters `P`. -/
def listPair : ∀ w : List Γ,
    ConjugatePair (DaggerKaroubi.monoidalDagger d) (listObj (fun p => incl d (Pc p)) w)
  | [] => unitPair
  | p :: w =>
    letI := selfDual p
    letI := inclPairing (d := d) (Pc p) (Pc p)
    (ConjugatePair.ofExactPairing (incl d (Pc p))).tensorPair (listPair w)

/-- **The conjugate pairs of the remainders.** -/
def remPair : ∀ i : Option (Finset Γ × Bool),
    ConjugatePair (DaggerKaroubi.monoidalDagger d) (rem (U.remObj lt sums Pc) i)
  | none => unitPair
  | some x => (U.Lpair lt sums x.2).tensorPair (listPair Pc selfDual (x.1.sort (· ≤ ·)))

/-- The duals of the remainders. -/
def dualRem (i : Option (Finset Γ × Bool)) : TargetRanges d := (U.remPair lt sums Pc selfDual i).dual

/-- **The exact pairings of the remainders with their duals.** -/
@[instance_reducible]
def pairRem (i : Option (Finset Γ × Bool)) :
    ExactPairing (U.dualRem lt sums Pc selfDual i) (rem (U.remObj lt sums Pc) i) :=
  (U.remPair lt sums Pc selfDual i).dualPair.exactPairing

end PairSetup

/-- The dual of a word in `D` and `D̄`: the reversed word of conjugate letters. -/
def dualD : Word Bool → Word Bool
  | .empty => .empty
  | .letter b => .letter (!b)
  | .tensor X Y => .tensor (dualD Y) (dualD X)

namespace PairSetup

variable (U : PairSetup d Zl) {Γ : Type} [Fintype Γ] (lt : Γ → Λ) (sums : HasOrthSums d)

/-- **The exact pairings of the words in `D`** with their duals, nested from the letters. -/
@[instance_reducible]
def pairD : (V : Word Bool) →
    ExactPairing (real (U.letter lt sums) (dualD V)) (real (U.letter lt sums) V)
  | .empty => exactPairingUnit
  | .letter true => (U.letterPair lt sums).dualPair.exactPairing
  | .letter false => (U.letterPair lt sums).exactPairing
  | .tensor X Y =>
    letI := pairD X
    letI := pairD Y
    ExactPairing.tensor (X₁ := real (U.letter lt sums) (dualD Y))
      (X₂ := real (U.letter lt sums) (dualD X)) (Y₁ := real (U.letter lt sums) Y)
      (Y₂ := real (U.letter lt sums) X)

end PairSetup

end SymPlGH.Decision.Spaces.Pair
