module

public import SymPlGH.Decision.Spaces.Pair.Sharp
public import SymPlGH.Decision.Spaces.Pair.ListGens

/-!
# Sharp data with a finite list of generators

`pairSharpData` and `cornerSharpData` restated with the symmetric generators as a finite list
`sg` (`exists_listGens`): the checks hold for `listGens sg`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Sharp
open SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Tensor.Symmetry

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {Zl : Λ → C} {d : MonoidalDagger C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

/-- `pairSharpData` with a finite list of symmetric generators. -/
theorem pairSharpDataList (hF : FixedTensorsStatement) (hFib : OrdinaryFibreStatement.{0, v})
    (U : PairSetup d Zl) {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ)
    (sums : HasOrthSums d) (Pc : Γ → C) (hPD : PairData d Pc (fun p => Zl (lt p)))
    (selfDual : ∀ p, ExactPairing (Pc p) (Pc p)) (hunit : ScalarSimple (𝟙_ C)) :
    ∃ (D : Bool → TargetRanges d) (Z : CentralLetters D (DaggerKaroubi.monoidalDagger d))
      (_r : 𝟙_ (TargetRanges d) ⟶ D false ⊗ D true) (_s : 𝟙_ (TargetRanges d) ⟶ D true ⊗ D false)
      (κ : Type) (_ : Fintype κ) (R : κ → TargetRanges d) (E : Decompositions κ Bool R D),
      E.Isometric (DaggerKaroubi.monoidalDagger d) ∧
      (∀ p, ∃ (i : κ) (w : incl d (Pc p) ⟶ R i), IsUnitary (DaggerKaroubi.monoidalDagger d) w) ∧
      ∀ p : ℕ, (∀ V : Word Bool, Module.finrank ℂ (𝟙_ (TargetRanges d) ⟶ real D V) ≤ p ^ wlen V) →
        ∃ (bs : RemainderMaps κ Bool R D) (sg : List (Σ U V : Word Bool, real D U ⟶ real D V)),
          (∀ i j, Finite (bs.idx i j)) ∧
          AppendChecks (fullSpaces D (DaggerKaroubi.monoidalDagger d)) bs (centralPassages R Z) E
            (listGens sg) ∧
          ∀ i U j V, H (fullSpaces D (DaggerKaroubi.monoidalDagger d)) bs i U j V = ⊤ := by
  obtain ⟨D, Z, r, s, κ, hκ, R, E, -, -, hE, hP, h⟩ :=
    pairSharpData hF hFib U lt sums Pc hPD selfDual hunit
  refine ⟨D, Z, r, s, κ, hκ, R, E, hE, hP, fun p hsize => ?_⟩
  obtain ⟨bs, ι, hι, gs, hfin, hA, hH⟩ := h p hsize
  obtain ⟨sg, hsg⟩ := exists_listGens Z r s gs
  have e : listGens sg = fun U V => Set.range fun x : Std (finGen gs) U V =>
      evalW Z r s (finGenMap gs) (.gen x) := funext fun U => funext fun V => hsg U V
  exact ⟨bs, sg, hfin, e ▸ hA, hH⟩

end SymPlGH.Decision.Spaces.Pair
