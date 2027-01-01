module

public import SymPlGH.Decision.Spaces.Pair.CornerCriterion
public import SymPlGH.Decision.Spaces.Sharp.Data

/-!
# Sharp data from pair data

See Lemma 43.6: the pair criterion supplies the hypothesis under which the finite tests
are sharp. From the pair data of a target with simple unit, the self-adjoint ranges carry
sharp data for every concrete dimension bound on the symmetric words, with the conjugate cups
of the letter exchanged by its half-braiding (`pairSharpData`); for a
target whose centre has simple unit, the same holds in the corner of a minimal self-adjoint
idempotent of the unit (`cornerSharpData`). The isometric decompositions `E` are constructed,
not assumed.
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

/-- **Sharp data from pair data** at a simple unit Lemma 43.6: in the self-adjoint ranges of the
target, for every bound `p` on the states of the symmetric words, the data of Lemma 43.2 pass all
checks and their spaces `H` are all maps. -/
theorem pairSharpData (hF : FixedTensorsStatement) (hFib : OrdinaryFibreStatement.{0, v})
    (U : PairSetup d Zl) {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ)
    (sums : HasOrthSums d) (Pc : Γ → C) (hPD : PairData d Pc (fun p => Zl (lt p)))
    (selfDual : ∀ p, ExactPairing (Pc p) (Pc p)) (hunit : ScalarSimple (𝟙_ C)) :
    ∃ (D : Bool → TargetRanges d) (Z : CentralLetters D (DaggerKaroubi.monoidalDagger d))
      (r : 𝟙_ (TargetRanges d) ⟶ D false ⊗ D true) (s : 𝟙_ (TargetRanges d) ⟶ D true ⊗ D false)
      (κ : Type) (_ : Fintype κ) (R : κ → TargetRanges d) (E : Decompositions κ Bool R D),
      ConjugateCups (TargetRanges d) (DaggerKaroubi.monoidalDagger d) D r s ∧
      s ≫ Z.hb true (D false) = r ∧ E.Isometric (DaggerKaroubi.monoidalDagger d) ∧
      (∀ p, ∃ (i : κ) (w : incl d (Pc p) ⟶ R i), IsUnitary (DaggerKaroubi.monoidalDagger d) w) ∧
      ∀ p : ℕ, (∀ V : Word Bool, Module.finrank ℂ (𝟙_ (TargetRanges d) ⟶ real D V) ≤ p ^ wlen V) →
        ∃ (bs : RemainderMaps κ Bool R D) (ι : Type) (_ : Finite ι)
          (gs : ι → Σ X Y : Word Bool, real D X ⟶ real D Y),
          (∀ i j, Finite (bs.idx i j)) ∧
          AppendChecks (fullSpaces D (DaggerKaroubi.monoidalDagger d)) bs (centralPassages R Z) E
            (fun U V => Set.range fun x : Std (finGen gs) U V => evalW Z r s (finGenMap gs) (.gen x)) ∧
          ∀ i U j V, H (fullSpaces D (DaggerKaroubi.monoidalDagger d)) bs i U j V = ⊤ := by
  obtain ⟨D, Z, r, s, κ, hκ, R, dR, pairR, dw, pairW, E, hc, hx, hE, hP⟩ :=
    pairCriterion U lt sums Pc hPD selfDual
  have rows : ∀ X : TargetRanges d, (DaggerKaroubi.monoidalDagger d).toComplexDagger.RowState X :=
    fun X => rangeRowState X (U.rows X.obj.X)
  have fin := range_finiteDimensional d.toComplexDagger U.fin
  refine ⟨D, Z, r, s, κ, hκ, R, E, hc, hx, hE, hP, fun p hsize => ?_⟩
  obtain ⟨φ⟩ := symFibre_of_statement hFib rows fin (range_unit_scalarSimple d hunit) Z hc hx hsize
  exact exists_sharpData hF rows fin Z φ dR pairR dw pairW E hE

end SymPlGH.Decision.Spaces.Pair
