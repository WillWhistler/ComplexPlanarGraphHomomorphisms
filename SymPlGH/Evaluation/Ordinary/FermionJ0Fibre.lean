module

public import SymPlGH.Evaluation.Ordinary.FermionicTensor

/-!
# The fermionic fibre as a regular fibre over the pairs

See Section 17. The fermionic fibre of a regular fibre with the move of a fermion
is a faithful tensor functor to Hilbert bimodules over `k^{J₀}` whose tensor structure carries no Koszul sign
(8.1 (b)(i)): forgetting its grading it is a regular fibre over the pairs `J₀` (`RegularFermionFibre.pairFibre`),
with the coordinates `fermionIdx`, the maps `fermionMap` and the tensor structure `fermionJ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix

namespace RegularFermionFibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (R : RegularFermionFibre F J₀)

/-- **The fermionic fibre over the pairs, its grading forgotten** (Lemma 17.16): a regular fibre over `J₀`. -/
abbrev pairFibre : RegularFibre F J₀ where
  Idx := R.fermionIdx
  idxFintype _ _ _ := inferInstance
  idxDecEq _ _ _ := inferInstance
  map f := R.fermionMap f
  J := R.fermionJ
  map_add := R.fermionMap_add
  map_smul := R.fermionMap_smul
  faithful f h := R.fermionMap_faithful f h
  map_one := R.fermionMap_one
  map_comp := R.fermionMap_comp
  map_adjoint := R.fermionMap_adjoint
  j_unitary X Y a c := ⟨R.fermionJ_isometry X Y a c, R.fermionJ_coisometry X Y a c⟩
  j_natural f g a c b x y := R.fermionJ_natural f g a c b x y
  J_assoc X Y Z a b c d x y z := R.fermionJ_assoc X Y Z a b c d x y z
  unitPt := R.fermionUnitPt
  J_unitL := R.fermionJ_unitL
  J_unitR := R.fermionJ_unitR
  unit_dim := R.fermion_unit_dim
  closed := R.fermion_closed

/-- The fibre map over pairs is block-diagonal, with the maps into both exponents along the
    diagonal. -/
theorem pairFibre_map {X Y : Word L} (f : F.homSpan X Y) (a b : J₀) :
    R.pairFibre.map f a b = blockDiagonal' fun s : Bool => R.map f (a, false) (b, s) :=
  rfl

end RegularFermionFibre

end SymPlGH.Evaluation.Ordinary
