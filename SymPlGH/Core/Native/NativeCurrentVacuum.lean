module

public import SymPlGH.Core.Physical.PhysicalPassage

/-!
# Vacuum-preserving maps of current entries

An entry keeps its carrier, its two physical passages and a specified
vacuum. A map of entries preserves the two whole squares and sends the
specified source vacuum to the specified target vacuum.
-/

@[expose] public section

namespace SymPlGH.NativeOwner

open CategoryTheory MonoidalCategory PhysicalPassage FixedReference

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- A carrier with an explicitly marked current vacuum. -/
structure CurrentEntry (host : Bool → C) where
  carrier : C
  passage : Passages host carrier
  vacuum : 𝟙_ C ⟶ carrier

namespace CurrentEntry

variable {host : Bool → C}

/-- The empty slot has the monoidal unit and its identity state. -/
def empty (host : Bool → C) : CurrentEntry host :=
  ⟨𝟙_ C, unit host, 𝟙 (𝟙_ C)⟩

/-- Retain the order of the two carrier words. -/
def cat (A B : CurrentEntry host) : CurrentEntry host :=
  ⟨A.carrier ⊗ B.carrier, pair A.passage B.passage, pairState A.vacuum B.vacuum⟩

/-- A single actual map with its two naturality equations
and its equality on the marked vacuum. -/
structure Map (A B : CurrentEntry host) where
  hom : A.carrier ⟶ B.carrier
  natural : Natural A.passage B.passage hom
  vacuum : A.vacuum ≫ hom = B.vacuum

namespace Map

variable {A B D : CurrentEntry host}

/-- The identity map of a current entry. -/
def id (A : CurrentEntry host) : Map A A :=
  ⟨𝟙 A.carrier, natural_id A.passage, Category.comp_id _⟩

/-- The composite of two vacuum-preserving maps. -/
def comp (f : Map A B) (g : Map B D) : Map A D :=
  ⟨f.hom ≫ g.hom, natural_comp f.natural g.natural, by
    rw [← Category.assoc, f.vacuum, g.vacuum]⟩

/-- The tensor product of two vacuum-preserving maps. -/
def tensor {U V : CurrentEntry host} (f : Map A B) (g : Map U V) : Map (A.cat U) (B.cat V) :=
  ⟨f.hom ⊗ₘ g.hom, natural_tensor f.natural g.natural, by
    change pairState A.vacuum U.vacuum ≫ (f.hom ⊗ₘ g.hom) = pairState B.vacuum V.vacuum
    rw [pairState_comp_tensor, f.vacuum, g.vacuum]⟩

/-- The reverse of an actual isomorphism preserves the marked state
under the same hypotheses as the forward map. -/
def inverse (f : A.carrier ≅ B.carrier) (hf : Natural A.passage B.passage f.hom)
    (vacuum : A.vacuum ≫ f.hom = B.vacuum) : Map B A :=
  ⟨f.inv, natural_inverse f hf, by rw [← vacuum, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

/-- The associator, as a vacuum-preserving map. -/
def assoc (A B D : CurrentEntry host) : Map ((A.cat B).cat D) (A.cat (B.cat D)) :=
  ⟨(α_ A.carrier B.carrier D.carrier).hom, natural_associator A.passage B.passage D.passage, by
    change pairState (pairState A.vacuum B.vacuum) D.vacuum ≫ _ =
      pairState A.vacuum (pairState B.vacuum D.vacuum)
    unfold pairState
    simp only [tensorHom_def', comp_whiskerRight]
    monoidal⟩

/-- The inverse associator, as a vacuum-preserving map. -/
def assocInv (A B D : CurrentEntry host) : Map (A.cat (B.cat D)) ((A.cat B).cat D) :=
  inverse (α_ A.carrier B.carrier D.carrier) (assoc A B D).natural (assoc A B D).vacuum

/-- The left unitor, as a vacuum-preserving map. -/
def leftUnit (A : CurrentEntry host) : Map ((empty host).cat A) A :=
  ⟨(λ_ A.carrier).hom, natural_leftUnitor A.passage, by
    change pairState (𝟙 (𝟙_ C)) A.vacuum ≫ _ = A.vacuum
    simp only [pairState, id_tensorHom, Category.assoc, leftUnitor_naturality,
      Iso.inv_hom_id_assoc]⟩

/-- The right unitor, as a vacuum-preserving map. -/
def rightUnit (A : CurrentEntry host) : Map (A.cat (empty host)) A :=
  ⟨(ρ_ A.carrier).hom, natural_rightUnitor A.passage, by
    change pairState A.vacuum (𝟙 (𝟙_ C)) ≫ _ = A.vacuum
    simp only [pairState, tensorHom_id, Category.assoc, rightUnitor_naturality,
      ← unitors_equal, Iso.inv_hom_id_assoc]⟩

/-- The inverse left unitor, as a vacuum-preserving map. -/
def leftUnitInv (A : CurrentEntry host) : Map A ((empty host).cat A) :=
  inverse (λ_ A.carrier) (leftUnit A).natural (leftUnit A).vacuum

/-- The inverse right unitor, as a vacuum-preserving map. -/
def rightUnitInv (A : CurrentEntry host) : Map A (A.cat (empty host)) :=
  inverse (ρ_ A.carrier) (rightUnit A).natural (rightUnit A).vacuum

end Map
end CurrentEntry
end SymPlGH.NativeOwner
