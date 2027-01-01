module

public import SymPlGH.Decision.Spaces.Concrete
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Swaps of words and the symmetry of generated maps

See Lemma 43.1: with the swaps of two letters among the generated
maps, the swap of any two words is generated (`flip_mem`, cabling letter swaps
by the associators), and the category of generated maps is symmetric with
these swaps (`Obj.symmetric`). The swaps are the coordinate flips.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Spaces

open CategoryTheory MonoidalCategory
open scoped Matrix Kronecker
open OrderedCoordinateMatrix Word

variable {L : Type} (F : Alphabet L)

local notation "I[" X "]" => Index F.dim X

namespace Alphabet

/-- Permutation matrices in the span are closed under composition of the equivalences. -/
theorem ofEquiv_mem_trans {X Y Z : Word L} {e : I[X] ≃ I[Y]} {f : I[Y] ≃ I[Z]}
    (he : ofEquiv e ∈ F.homSpan X Y) (hf : ofEquiv f ∈ F.homSpan Y Z) :
    ofEquiv (e.trans f) ∈ F.homSpan X Z := by
  rw [← ofEquiv_trans]
  exact F.comp_mem he hf

/-- Permutation matrices in the span are closed under products of the equivalences. -/
theorem ofEquiv_mem_prod {X Y Z W : Word L} {e : I[X] ≃ I[Y]} {f : I[Z] ≃ I[W]}
    (he : ofEquiv e ∈ F.homSpan X Y) (hf : ofEquiv f ∈ F.homSpan Z W) :
    ofEquiv (e.prodCongr f) ∈ F.homSpan (.tensor X Z) (.tensor Y W) := by
  rw [← ofEquiv_prod]
  exact F.tensor_mem he hf

/-- Permutation matrices in the span are closed under inverting the equivalence. -/
theorem ofEquiv_mem_symm {X Y : Word L} {e : I[X] ≃ I[Y]} (he : ofEquiv e ∈ F.homSpan X Y) :
    ofEquiv e.symm ∈ F.homSpan Y X := by
  rw [← ofEquiv_adj]
  exact F.adjoint_mem he

/-- The identity permutation matrix lies in the span. -/
theorem ofEquiv_refl_mem (X : Word L) : ofEquiv (Equiv.refl I[X]) ∈ F.homSpan X X := by
  rw [ofEquiv_refl]
  exact F.one_mem X

/-- The permutation matrix of the associator lies in the span. -/
theorem assoc_mem (X Y Z : Word L) :
    ofEquiv (Equiv.prodAssoc I[X] I[Y] I[Z]) ∈
      F.homSpan (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z)) :=
  F.read_mem (.assoc X Y Z)

/-- The permutation matrix of the left unit lies in the span. -/
theorem unitL_mem (X : Word L) :
    ofEquiv (Equiv.uniqueProd I[X] Unit) ∈ F.homSpan (.tensor .empty X) X :=
  F.read_mem (.unitL X)

/-- The permutation matrix of the right unit lies in the span. -/
theorem unitR_mem (X : Word L) :
    ofEquiv (Equiv.prodUnique I[X] Unit) ∈ F.homSpan (.tensor X .empty) X :=
  F.read_mem (.unitR X)

/-- Swaps of two letters are generated. -/
def HasLetterFlips : Prop :=
  ∀ a b : L, ofEquiv (Equiv.prodComm I[.letter a] I[.letter b]) ∈
    F.homSpan (.tensor (.letter a) (.letter b)) (.tensor (.letter b) (.letter a))

variable {F}

private theorem flip_letter_mem (flips : F.HasLetterFlips) (a : L) :
    ∀ Y : Word L, ofEquiv (Equiv.prodComm I[.letter a] I[Y]) ∈
      F.homSpan (.tensor (.letter a) Y) (.tensor Y (.letter a))
  | .empty => by
    have e : Equiv.prodComm I[.letter a] I[.empty] =
        (Equiv.prodUnique I[.letter a] Unit).trans (Equiv.uniqueProd I[.letter a] Unit).symm := by
      exact Equiv.ext fun ⟨x, ⟨⟩⟩ => rfl
    rw [e]
    exact F.ofEquiv_mem_trans (F.unitR_mem _) (F.ofEquiv_mem_symm (F.unitL_mem _))
  | .letter b => flips a b
  | .tensor Y₁ Y₂ => by
    have h₁ := flip_letter_mem flips a Y₁
    have h₂ := flip_letter_mem flips a Y₂
    have e : Equiv.prodComm I[.letter a] I[.tensor Y₁ Y₂] =
        ((((Equiv.prodAssoc I[.letter a] I[Y₁] I[Y₂]).symm.trans
          ((Equiv.prodComm I[.letter a] I[Y₁]).prodCongr (Equiv.refl I[Y₂]))).trans
          (Equiv.prodAssoc I[Y₁] I[.letter a] I[Y₂])).trans
          ((Equiv.refl I[Y₁]).prodCongr (Equiv.prodComm I[.letter a] I[Y₂]))).trans
          (Equiv.prodAssoc I[Y₁] I[Y₂] I[.letter a]).symm := by
      exact Equiv.ext fun ⟨x, y₁, y₂⟩ => rfl
    rw [e]
    exact F.ofEquiv_mem_trans (F.ofEquiv_mem_trans (F.ofEquiv_mem_trans (F.ofEquiv_mem_trans
      (F.ofEquiv_mem_symm (F.assoc_mem _ _ _)) (F.ofEquiv_mem_prod h₁ (F.ofEquiv_refl_mem _)))
      (F.assoc_mem _ _ _)) (F.ofEquiv_mem_prod (F.ofEquiv_refl_mem _) h₂))
      (F.ofEquiv_mem_symm (F.assoc_mem _ _ _))

/-- **Swaps of words** (Lemma 43.1): the swap of any two words is generated
by letter swaps and rebracketing. -/
theorem flip_mem (flips : F.HasLetterFlips) :
    ∀ X Y : Word L, ofEquiv (Equiv.prodComm I[X] I[Y]) ∈ F.homSpan (.tensor X Y) (.tensor Y X)
  | .empty, Y => by
    have e : Equiv.prodComm I[.empty] I[Y] =
        (Equiv.uniqueProd I[Y] Unit).trans (Equiv.prodUnique I[Y] Unit).symm := by
      exact Equiv.ext fun ⟨⟨⟩, y⟩ => rfl
    rw [e]
    exact F.ofEquiv_mem_trans (F.unitL_mem _) (F.ofEquiv_mem_symm (F.unitR_mem _))
  | .letter a, Y => flip_letter_mem flips a Y
  | .tensor X₁ X₂, Y => by
    have h₁ := flip_mem flips X₁ Y
    have h₂ := flip_mem flips X₂ Y
    have e : Equiv.prodComm I[.tensor X₁ X₂] I[Y] =
        ((((Equiv.prodAssoc I[X₁] I[X₂] I[Y]).trans
          ((Equiv.refl I[X₁]).prodCongr (Equiv.prodComm I[X₂] I[Y]))).trans
          (Equiv.prodAssoc I[X₁] I[Y] I[X₂]).symm).trans
          ((Equiv.prodComm I[X₁] I[Y]).prodCongr (Equiv.refl I[X₂]))).trans
          (Equiv.prodAssoc I[Y] I[X₁] I[X₂]) := by
      exact Equiv.ext fun ⟨⟨x₁, x₂⟩, y⟩ => rfl
    rw [e]
    exact F.ofEquiv_mem_trans (F.ofEquiv_mem_trans (F.ofEquiv_mem_trans (F.ofEquiv_mem_trans
      (F.assoc_mem _ _ _) (F.ofEquiv_mem_prod (F.ofEquiv_refl_mem _) h₂))
      (F.ofEquiv_mem_symm (F.assoc_mem _ _ _))) (F.ofEquiv_mem_prod h₁ (F.ofEquiv_refl_mem _)))
      (F.assoc_mem _ _ _)

end Alphabet

namespace Obj

variable {F}

local notation "J[" X "]" => Index F.dim (Obj.word X)

/-- The swap of two words as an isomorphism. -/
def swapIso (flips : F.HasLetterFlips) (X Y : Obj F) : X ⊗ Y ≅ Y ⊗ X :=
  isoOfEquivRead (X := X ⊗ Y) (Y := Y ⊗ X) _ (Alphabet.flip_mem flips X.word Y.word)
    (Equiv.prodComm J[X] J[Y]) rfl

/-- The swap of two words reads as the matrix of the swap of indices. -/
@[simp] theorem read_swapIso_hom (flips : F.HasLetterFlips) (X Y : Obj F) :
    read (swapIso flips X Y).hom = ofEquiv (Equiv.prodComm J[X] J[Y]) := rfl

theorem ofEquiv_one {α : Type*} [Fintype α] [DecidableEq α] :
    (1 : Matrix α α ℂ) = ofEquiv (Equiv.refl α) := ofEquiv_refl.symm

/-- **Symmetry** (Lemma 43.1): the coordinate swaps make the generated maps a
symmetric monoidal category. -/
@[instance_reducible]
def symmetric (flips : F.HasLetterFlips) : SymmetricCategory (Obj F) where
  braiding := swapIso flips
  braiding_naturality_right X {Y Z} f := by
    apply read_injective
    change ofEquiv (Equiv.prodComm J[X] J[Z]) * ((1 : Matrix J[X] J[X] ℂ) ⊗ₖ read f) =
      (read f ⊗ₖ (1 : Matrix J[X] J[X] ℂ)) * ofEquiv (Equiv.prodComm J[X] J[Y])
    rw [ofEquiv_mul, mul_ofEquiv]
    ext ⟨z, x⟩ ⟨x', y⟩
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.swap_prod_mk, id]
    exact mul_comm _ _
  braiding_naturality_left {X Y} f Z := by
    apply read_injective
    change ofEquiv (Equiv.prodComm J[Y] J[Z]) * (read f ⊗ₖ (1 : Matrix J[Z] J[Z] ℂ)) =
      ((1 : Matrix J[Z] J[Z] ℂ) ⊗ₖ read f) * ofEquiv (Equiv.prodComm J[X] J[Z])
    rw [ofEquiv_mul, mul_ofEquiv]
    ext ⟨z, y⟩ ⟨x, z'⟩
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.swap_prod_mk, id]
    exact mul_comm _ _
  hexagon_forward X Y Z := by
    apply read_injective
    change (ofEquiv (Equiv.prodAssoc J[Y] J[Z] J[X]) *
        ofEquiv (Equiv.prodComm J[X] (J[Y] × J[Z]))) * ofEquiv (Equiv.prodAssoc J[X] J[Y] J[Z]) =
      (((1 : Matrix J[Y] J[Y] ℂ) ⊗ₖ ofEquiv (Equiv.prodComm J[X] J[Z])) *
        ofEquiv (Equiv.prodAssoc J[Y] J[X] J[Z])) *
          (ofEquiv (Equiv.prodComm J[X] J[Y]) ⊗ₖ (1 : Matrix J[Z] J[Z] ℂ))
    rw [ofEquiv_one, ofEquiv_one, ofEquiv_prod, ofEquiv_prod, ofEquiv_trans, ofEquiv_trans,
      ofEquiv_trans, ofEquiv_trans]
    exact congrArg ofEquiv (Equiv.ext fun _ => rfl)
  hexagon_reverse X Y Z := by
    apply read_injective
    change ((ofEquiv (Equiv.prodAssoc J[Z] J[X] J[Y]))ᴴ *
        ofEquiv (Equiv.prodComm (J[X] × J[Y]) J[Z])) *
          (ofEquiv (Equiv.prodAssoc J[X] J[Y] J[Z]))ᴴ =
      ((ofEquiv (Equiv.prodComm J[X] J[Z]) ⊗ₖ (1 : Matrix J[Y] J[Y] ℂ)) *
        (ofEquiv (Equiv.prodAssoc J[X] J[Z] J[Y]))ᴴ) *
          ((1 : Matrix J[X] J[X] ℂ) ⊗ₖ ofEquiv (Equiv.prodComm J[Y] J[Z]))
    rw [ofEquiv_adj, ofEquiv_adj, ofEquiv_adj, ofEquiv_one, ofEquiv_one, ofEquiv_prod,
      ofEquiv_prod, ofEquiv_trans, ofEquiv_trans, ofEquiv_trans, ofEquiv_trans]
    exact congrArg ofEquiv (Equiv.ext fun _ => rfl)
  symmetry X Y := by
    apply read_injective
    change ofEquiv (Equiv.prodComm J[Y] J[X]) * ofEquiv (Equiv.prodComm J[X] J[Y]) =
      (1 : Matrix (J[X] × J[Y]) (J[X] × J[Y]) ℂ)
    rw [ofEquiv_trans, ofEquiv_one]
    exact congrArg ofEquiv (Equiv.ext fun _ => rfl)

end Obj

end SymPlGH.Decision.Spaces
