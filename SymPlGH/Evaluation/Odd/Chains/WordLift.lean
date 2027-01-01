module

public import SymPlGH.Evaluation.Odd.Chains.ReadWords
public import SymPlGH.Evaluation.Odd.Chains.SeedGauge
public import SymPlGH.Evaluation.Odd.Chains.TransportedModule
public import SymPlGH.Evaluation.Odd.Chains.WireCancel
public import SymPlGH.Evaluation.Odd.Chains.EndLaws
public import SymPlGH.Evaluation.Odd.Chains.ChainR

/-!
# Structures on the readings of words, read in the word category (Section 15)

Section 15 (`N := F(A_L)`, `calA := F(D_L)`, `W := F(V)`: opened objects are
bimodules over the reference, and the chains are stated on words in them). The word category
`ReadWords.Words B` has the maps of `C` between the readings of words, with the tensor product,
coherence maps and adjoint of `C`. So the structures of Section 15 given in `C` on the readings of words
are structures of the word category, with the same maps:

* `liftFrob`: a special dagger Frobenius algebra on the reading of a word;
* `liftPassage`, `liftPassage_mulNatural`, `liftPassage_unitFlip`, `liftPassage_comulNatural`:
  a unitary passage and its squares;
* `liftEnd`, `liftEnd_snake`, `liftEnd_snakeDual`, `liftEnd_evNorm`: an endomorphism algebra
  `E = M Mᵛ` given by its contraction and unit;
* `liftWire`: a wire with cup, cap, snakes and seed;
* `liftUnitCommutes`: an endomorphism of the unit commuting with a reading.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {L : Type} {B : L → C}

local notation "rd" => Words.real B

/-- A map of `C` between readings as a map of words. -/
abbrev hm {X Y : Words B} (f : rd X ⟶ rd Y) : X ⟶ Y := InducedCategory.homMk f

/-- The underlying map of a lifted word map is the map. -/
@[simp] theorem hm_hom {X Y : Words B} (f : rd X ⟶ rd Y) : (hm f).hom = f := rfl

attribute [local simp] InducedCategory.comp_hom InducedCategory.id_hom

end SymPlGH.Evaluation.Odd.Chains.ReadWords
