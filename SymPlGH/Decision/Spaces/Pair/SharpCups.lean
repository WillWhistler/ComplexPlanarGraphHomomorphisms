module

public import SymPlGH.Decision.Spaces.Pair.SharpList
public import SymPlGH.Tensor.Symmetry.FixedTensorsProof
public import SymPlGH.Tensor.Symmetry.OrdinarySize

/-!
# Sharp data with the two cups first in the list of symmetric generators

See Lemma 43.1. The
list of symmetric generators of sharp data may begin with the two cups `r : 1 → D D̄` and
`s : 1 → D̄ D`: they already belong to the generating family, so listing them once more changes
no generated set (`listGens_cups`). `pairSharpDataCups` is `pairSharpDataList` with the list in this
order, the order in which a shape reads its first two symmetric generators as the cups.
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

section Cups

variable {D : Bool → C} {d : MonoidalDagger C}

/-- The two cups as listed generators. -/
def cupsList (r : 𝟙_ C ⟶ D false ⊗ D true) (s : 𝟙_ C ⟶ D true ⊗ D false) :
    List (Σ U V : Word Bool, real D U ⟶ real D V) :=
  [⟨.empty, .tensor (.letter false) (.letter true), r⟩, ⟨.empty, .tensor (.letter true) (.letter false), s⟩]

/-- **Listing members again changes no generated set.** -/
theorem listGens_append_of_mem {sg extra : List (Σ U V : Word Bool, real D U ⟶ real D V)}
    (h : ∀ x ∈ extra, x ∈ sg) : listGens (extra ++ sg) = listGens sg := by
  funext U V
  ext f
  simp only [listGens, Set.mem_ofPred_eq, List.mem_append]
  exact ⟨fun h' => h'.elim (h _) id, Or.inr⟩

/-- The cups belong to the generators of sharp data. -/
theorem cups_mem (Z : CentralLetters D d) (r : 𝟙_ C ⟶ D false ⊗ D true) (s : 𝟙_ C ⟶ D true ⊗ D false)
    {ι : Type} (gs : ι → Σ X Y : Word Bool, real D X ⟶ real D Y)
    {sg : List (Σ U V : Word Bool, real D U ⟶ real D V)}
    (hsg : ∀ U V, listGens sg U V = Set.range fun x : Std (finGen gs) U V =>
      evalW Z r s (finGenMap gs) (.gen x)) :
    ∀ x ∈ cupsList r s, x ∈ sg := by
  intro x hx
  simp only [cupsList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have : r ∈ listGens sg .empty (.tensor (.letter false) (.letter true)) := by
      rw [hsg]; exact ⟨.coev false, rfl⟩
    exact this
  · have : s ∈ listGens sg .empty (.tensor (.letter true) (.letter false)) := by
      rw [hsg]; exact ⟨.coev true, rfl⟩
    exact this

end Cups

variable {Λ : Type} {Zl : Λ → C} {d : MonoidalDagger C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

/-- **`pairSharpDataList` with the two cups first** in the list of symmetric generators. -/
theorem pairSharpDataCups (U : PairSetup d Zl) {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ)
    (sums : HasOrthSums d) (Pc : Γ → C) (hPD : PairData d Pc (fun p => Zl (lt p)))
    (selfDual : ∀ p, ExactPairing (Pc p) (Pc p)) (hunit : ScalarSimple (𝟙_ C)) :
    ∃ (D : Bool → TargetRanges d) (Z : CentralLetters D (DaggerKaroubi.monoidalDagger d))
      (r : 𝟙_ (TargetRanges d) ⟶ D false ⊗ D true) (s : 𝟙_ (TargetRanges d) ⟶ D true ⊗ D false)
      (κ : Type) (_ : Fintype κ) (R : κ → TargetRanges d) (E : Decompositions κ Bool R D),
      ConjugateCups (TargetRanges d) (DaggerKaroubi.monoidalDagger d) D r s ∧
      s ≫ Z.hb true (D false) = r ∧ E.Isometric (DaggerKaroubi.monoidalDagger d) ∧
      (∀ p, ∃ (i : κ) (w : incl d (Pc p) ⟶ R i), IsUnitary (DaggerKaroubi.monoidalDagger d) w) ∧
      ∀ p : ℕ, (∀ V : Word Bool, Module.finrank ℂ (𝟙_ (TargetRanges d) ⟶ real D V) ≤ p ^ wlen V) →
        ∃ (bs : RemainderMaps κ Bool R D) (sg : List (Σ U V : Word Bool, real D U ⟶ real D V)),
          (∀ i j, Finite (bs.idx i j)) ∧
          AppendChecks (fullSpaces D (DaggerKaroubi.monoidalDagger d)) bs (centralPassages R Z) E
            (listGens (cupsList r s ++ sg)) ∧
          ∀ i U j V, H (fullSpaces D (DaggerKaroubi.monoidalDagger d)) bs i U j V = ⊤ := by
  obtain ⟨D, Z, r, s, κ, hκ, R, E, hc, hx, hE, hP, h⟩ :=
    pairSharpData fixedTensorsStatement ordinaryFibreStatement U lt sums Pc hPD selfDual hunit
  refine ⟨D, Z, r, s, κ, hκ, R, E, hc, hx, hE, hP, fun p hsize => ?_⟩
  obtain ⟨bs, ι, hι, gs, hfin, hA, hH⟩ := h p hsize
  obtain ⟨sg, hsg⟩ := exists_listGens Z r s gs
  have e : listGens (cupsList r s ++ sg) = fun U V => Set.range fun x : Std (finGen gs) U V =>
      evalW Z r s (finGenMap gs) (.gen x) := by
    rw [listGens_append_of_mem (cups_mem Z r s gs hsg)]
    exact funext fun U => funext fun V => hsg U V
  exact ⟨bs, sg, hfin, e ▸ hA, hH⟩

end SymPlGH.Decision.Spaces.Pair
