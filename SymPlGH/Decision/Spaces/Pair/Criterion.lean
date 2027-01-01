module

public import SymPlGH.Decision.Spaces.Pair.Duals

/-!
# The pair criterion

Lemma 43.6, the pair criterion. From the central letters (`PairSetup`), the
letters `P` with the isometries `(P)`, unitary reorderings and passages (`Words.PairData`), and
self-dual letters, the self-adjoint ranges of the target carry everything the finite tests of
Lemma 43.2 read: the symmetric letter `D` and its conjugate with central half-braidings and
exchanged cups, finitely many remainders with duals, duals of the words in `D`, and isometric
decompositions `R_i R_l → ⊕ R_k B`; every letter `P` is a remainder up to a unitary
(`pairCriterion`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Tensor.Symmetry SymPlGH.Decision.Spaces.Fibres

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {Zl : Λ → C} {d : MonoidalDagger C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] IdempotentCompletion.symmetric

/-- Identifications between equal objects are unitary. -/
theorem isUnitary_eqToHom {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K]
    [Linear ℂ K] [MonoidalPreadditive K] [MonoidalLinear ℂ K] {e : MonoidalDagger K} {X Y : K}
    (h : X = Y) : IsUnitary e (eqToHom h) :=
  ⟨isIsometry_eqToHom h, by rw [adjoint_eqToHom, eqToHom_trans, eqToHom_refl]⟩

/-- **The pair criterion** (Lemma 43.6): the data of the finite tests of Lemma 43.2 in the
self-adjoint ranges of the target. -/
theorem pairCriterion (U : PairSetup d Zl) {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ)
    (sums : HasOrthSums d) (Pc : Γ → C) (hPD : PairData d Pc (fun p => Zl (lt p)))
    (selfDual : ∀ p, ExactPairing (Pc p) (Pc p)) :
    ∃ (D : Bool → TargetRanges d) (Z : CentralLetters D (DaggerKaroubi.monoidalDagger d))
      (r : 𝟙_ (TargetRanges d) ⟶ D false ⊗ D true) (s : 𝟙_ (TargetRanges d) ⟶ D true ⊗ D false)
      (κ : Type) (_ : Fintype κ) (R : κ → TargetRanges d) (dR : Option κ → TargetRanges d)
      (_ : ∀ i, ExactPairing (dR i) (rem R i)) (dw : Word Bool → Word Bool)
      (_ : ∀ V, ExactPairing (real D (dw V)) (real D V)) (E : Decompositions κ Bool R D),
      ConjugateCups (TargetRanges d) (DaggerKaroubi.monoidalDagger d) D r s ∧
        s ≫ Z.hb true (D false) = r ∧ E.Isometric (DaggerKaroubi.monoidalDagger d) ∧
        ∀ p, ∃ (i : κ) (w : incl d (Pc p) ⟶ R i), IsUnitary (DaggerKaroubi.monoidalDagger d) w := by
  obtain ⟨E, hE⟩ := U.exists_decompositions lt sums Pc hPD
  refine ⟨U.letter lt sums, U.pairLetters lt sums, (U.letterPair lt sums).r,
    (U.letterPair lt sums).s, Finset Γ × Bool, inferInstance, U.remObj lt sums Pc,
    U.dualRem lt sums Pc selfDual, U.pairRem lt sums Pc selfDual, dualD, U.pairD lt sums, E,
    U.letter_conjugateCups lt sums, U.letter_exchanged lt sums, hE, fun p => ⟨({p}, false),
      (λ_ _).inv ≫ _ ◁ ((ρ_ _).inv ≫
        eqToHom (congrArg (listObj (fun p => incl d (Pc p))) (Finset.sort_singleton _ p).symm)),
      LetterPassages.isUnitary_comp (LetterPassages.isUnitary_leftUnitor_inv _)
        (LetterPassages.isUnitary_whiskerLeft _ (LetterPassages.isUnitary_comp
          (LetterPassages.isUnitary_rightUnitor_inv _) (isUnitary_eqToHom _)))⟩⟩

end SymPlGH.Decision.Spaces.Pair
