module

public import SymPlGH.Decision.Loops.Cut.DetectorAlphabet

/-!
# A plain wire is a range in fine strings of length at most `2n' + 2`

The alphabet of the pair setup of the detector ranges at a simple unit has chain length at most `2q + 2` when there
are at most `2q` chains and `q ≥ 1`: the two symmetric letters lie in restricted chain words of length at most four,
and the restricted remainders, a remainder letter with the product of a set of chains, in words of length at most
`|Γ| + 2` (`exists_rowIso_letter`, `exists_rowIso_rem`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Tensor.Symmetry SymPlGH.Decision.Compile.Bal

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (Od : OddDetectorData d)
  (o : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) o)]
  (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
  (Q : CentralDuals Od.R.tcRangeCentralLetters) (hs : SimpleUnit (tcDagger Od.Xs Od.gens) o)
  (sc : HasOrthSums (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o)))

/-- **The alphabet has chain length at most `2q + 2`** for at most `2q` chains and `q ≥ 1`: every plain wire is a
range in fine strings of length at most `2q + 2`. -/
theorem alphabetCL_detector_le {q : ℕ} (hq : 1 ≤ q) (hΓ : Fintype.card Od.Γ ≤ 2 * q) :
    AlphabetCL Od o ((detectorPairSetup Od.R rows fin Q hs).letter id sc)
      ((detectorPairSetup Od.R rows fin Q hs).remObjO id sc (tcChain Od)) (2 * q + 2) := by
  refine ⟨fun b => ?_, fun x => ?_⟩
  · obtain ⟨ws, hw, h⟩ := exists_rowIso_letter Od o rows fin Q hs sc b
    exact ⟨ws, fun w hw' => (hw w hw').trans (by omega), h⟩
  · obtain ⟨ws, hw, h⟩ := exists_rowIso_rem Od o rows fin Q hs sc x
    exact ⟨ws, fun w hw' => (hw w hw').trans (by omega), h⟩

end SymPlGH.Decision.Loops.Cut
