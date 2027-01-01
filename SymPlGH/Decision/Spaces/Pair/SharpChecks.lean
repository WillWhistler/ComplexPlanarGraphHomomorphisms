module

public import SymPlGH.Decision.Spaces.Sharp.Data
public import SymPlGH.Decision.Spaces.Words.Contextual

/-!
# Every generator passes the slide and context tests in sharp data

See Lemma 43.6: for passages through `R_i` the original half-braidings of the two letters are used,
and the sliding in the context tests holds by centrality.
For the passages given by central letters, the passage of a letter through any general word is
its half-braiding (`pass_letter`), so every map between general words slides (`sharp_slideWord`);
when the spaces `H` are all maps, every context test holds (`sharp_catChecks`). Hence the
generators of the whole category in a certificate built from sharp data can be chosen freely.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ : Type} {R : κ → C} {D : Bool → C} {d : MonoidalDagger C}

/-- The central passage of a letter past a general word is the half braiding of the letter. -/
theorem pass_letter (Z : CentralLetters D d) (a : Bool) :
    ∀ X : Word (Bool ⊕ κ), (centralPassages R Z).pass (.letter a) X = Z.hb a (real (gl R D) X)
  | .empty => (Z.unit a).symm
  | .letter (.inl _) => rfl
  | .letter (.inr _) => rfl
  | .tensor X₁ X₂ => by
    simp only [LetterPassages.pass]
    rw [pass_letter Z a X₁, pass_letter Z a X₂]
    exact (Z.tensor a _ _).symm

/-- **Every map between general words slides** past the letters. -/
theorem sharp_slideWord (Z : CentralLetters D d) {X Y : Word (Bool ⊕ κ)}
    (g : real (gl R D) X ⟶ real (gl R D) Y) (a : Bool) :
    SlideWord (centralPassages R Z) (.letter a) g := by
  unfold SlideWord
  rw [pass_letter, pass_letter]
  exact Z.natural a g

/-- **Every generator passes the tests of the whole category** in sharp data. -/
theorem sharp_catChecks (Z : CentralLetters D d) (bs : RemainderMaps κ Bool R D)
    (E : Decompositions κ Bool R D) (hH : ∀ i U j V, H (fullSpaces D d) bs i U j V = ⊤)
    {X Y : Word (Bool ⊕ κ)} (g : real (gl R D) X ⟶ real (gl R D) Y) :
    (∀ a, SlideWord (centralPassages R Z) (.letter a) g) ∧
      ContextTest (fullSpaces D d) bs (centralPassages R Z) E g := by
  refine ⟨sharp_slideWord Z g, fun i _ q₀ _ q₀' _ => ?_⟩
  rw [hH]
  exact Submodule.mem_top

end SymPlGH.Decision.Spaces.Pair
