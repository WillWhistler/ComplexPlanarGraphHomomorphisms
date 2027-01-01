module

public import SymPlGH.Decision.Spaces.Concrete
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braiding of generated maps by a passage

Section 15 (crossings natural for the family, unitary, with the
hexagons), Lemma 17.16, and Section 17 (the palette passage natural on generators).

On the category `Obj F` of generated maps of a typed alphabet (`Decision.Spaces.Concrete`),
a family of generated unitary matrices `c X Y` on `X ⊗ Y → Y ⊗ X`, natural in both variables
for all generated maps and satisfying the two hexagons, is a braiding (`Obj.braidedOfPassage`);
if moreover `c Y X c X Y = 1`, it is a symmetry (`Obj.symmetricOfPassage`). The passage need
not be the coordinate flip.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Spaces

open CategoryTheory MonoidalCategory
open scoped Matrix Kronecker
open OrderedCoordinateMatrix Word

variable {L : Type} (F : Alphabet L)

local notation "I[" X "]" => Index F.dim X
local notation "M[" X "," Y "]" => Mat F.dim X Y

/-- **A passage on the generated maps** (for Lemma 17.6): generated unitary
crossings, natural in both variables, satisfying both hexagons. -/
structure Passage where
  c : ∀ X Y : Word L, M[.tensor X Y, .tensor Y X]
  mem : ∀ X Y, c X Y ∈ F.homSpan (.tensor X Y) (.tensor Y X)
  unitary_left : ∀ X Y, (c X Y)ᴴ * c X Y = 1
  unitary_right : ∀ X Y, c X Y * (c X Y)ᴴ = 1
  natural_right : ∀ (X : Word L) {Y Z : Word L} {f : M[Y,Z]}, f ∈ F.homSpan Y Z →
    c X Z * ((1 : Matrix I[X] I[X] ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix I[X] I[X] ℂ)) * c X Y
  natural_left : ∀ {X Y : Word L} {f : M[X,Y]}, f ∈ F.homSpan X Y → ∀ Z : Word L,
    c Y Z * (f ⊗ₖ (1 : Matrix I[Z] I[Z] ℂ)) = ((1 : Matrix I[Z] I[Z] ℂ) ⊗ₖ f) * c X Z
  hexagon_forward : ∀ X Y Z : Word L,
    ofEquiv (Equiv.prodAssoc I[Y] I[Z] I[X]) * c X (.tensor Y Z) * ofEquiv (Equiv.prodAssoc I[X] I[Y] I[Z]) =
      ((1 : Matrix I[Y] I[Y] ℂ) ⊗ₖ c X Z) * ofEquiv (Equiv.prodAssoc I[Y] I[X] I[Z]) *
        (c X Y ⊗ₖ (1 : Matrix I[Z] I[Z] ℂ))
  hexagon_reverse : ∀ X Y Z : Word L,
    ofEquiv (Equiv.prodAssoc I[Z] I[X] I[Y]).symm * c (.tensor X Y) Z *
        ofEquiv (Equiv.prodAssoc I[X] I[Y] I[Z]).symm =
      (c X Z ⊗ₖ (1 : Matrix I[Y] I[Y] ℂ)) * ofEquiv (Equiv.prodAssoc I[X] I[Z] I[Y]).symm *
        ((1 : Matrix I[X] I[X] ℂ) ⊗ₖ c Y Z)

namespace Obj

variable {F}

local notation "J[" X "]" => Index F.dim (Obj.word X)

/-- The crossing of two words as an isomorphism of generated maps. -/
def passageIso (T : Passage F) (X Y : Obj F) : X ⊗ Y ≅ Y ⊗ X where
  hom := ofMem (T.c X.word Y.word) (T.mem _ _)
  inv := adjoint (ofMem (T.c X.word Y.word) (T.mem _ _))
  hom_inv_id := read_injective (T.unitary_left _ _)
  inv_hom_id := read_injective (T.unitary_right _ _)

/-- **The braiding by a passage** (Lemma 17.16 and Section 15). -/
@[instance_reducible]
def braidedOfPassage (T : Passage F) : BraidedCategory (Obj F) where
  braiding := passageIso T
  braiding_naturality_right X {Y Z} f := read_injective (T.natural_right X.word f.2)
  braiding_naturality_left {X Y} f Z := read_injective (T.natural_left f.2 Z.word)
  hexagon_forward X Y Z := by
    apply read_injective
    change (ofEquiv (Equiv.prodAssoc J[Y] J[Z] J[X]) * T.c X.word (.tensor Y.word Z.word)) *
        ofEquiv (Equiv.prodAssoc J[X] J[Y] J[Z]) = _
    rw [T.hexagon_forward]
    rfl
  hexagon_reverse X Y Z := by
    apply read_injective
    change ((ofEquiv (Equiv.prodAssoc J[Z] J[X] J[Y]))ᴴ * T.c (.tensor X.word Y.word) Z.word) *
        (ofEquiv (Equiv.prodAssoc J[X] J[Y] J[Z]))ᴴ = _
    rw [ofEquiv_adj, ofEquiv_adj, T.hexagon_reverse, ← ofEquiv_adj]
    rfl

/-- **The symmetry by an involutive passage** (Section 15: `c_(Y,X) c_(X,Y) = 1`). -/
@[instance_reducible]
def symmetricOfPassage (T : Passage F) (involutive : ∀ X Y, T.c Y X * T.c X Y = 1) :
    SymmetricCategory (Obj F) where
  toBraidedCategory := braidedOfPassage T
  symmetry X Y := read_injective (involutive X.word Y.word)

end Obj

end SymPlGH.Decision.Spaces
