module

public import SymPlGH.Evaluation.Odd.Fine.WordBridge
public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsRanges

/-!
# A vacuum with realizable structure maps is carried along a realization of words

Let `B` be a realization of words between two balanced word categories (`WordBridge`). A vacuum on the
range of a projection of an object `X` (`RangeCentre`) whose projection, product, unit and self-passage
are realizable is carried to a vacuum on the same word in the second category (`RangeCentre.carried`):
its structure maps are the realizations, and every law is the realization of the old law. The
separability projection is carried to the separability projection (`map_sepMorW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces

variable {𝕂 𝕂' : Type} [Ring 𝕂] [Algebra ℂ 𝕂] [StarRing 𝕂] [Ring 𝕂'] [Algebra ℂ 𝕂'] [StarRing 𝕂']
  {F : RefFrobenius 𝕂} {F' : RefFrobenius 𝕂'} {L : Type} {A : L → BimCat F} {A' : L → BimCat F'}
  {R : PositiveRead (BalObj.monoidalDagger A)} {R' : PositiveRead (BalObj.monoidalDagger A')}
  (B : WordBridge A A' R R')

/-- **The separability projection of realizable maps is realizable.** -/
theorem bridge_nat_sepMorW {X : BalObj A} {m : X ⊗ X ⟶ X} {η : 𝟙_ (BalObj A) ⟶ X} {c : X ⊗ X ⟶ X ⊗ X}
    (hm : B.Nat m) (hη : B.Nat η) (hc : B.Nat c) : B.Nat (sepMorW (BalObj.monoidalDagger A) m η c) :=
  B.nat_comp (B.nat_leftUnitor_inv X) (B.nat_comp (B.nat_whiskerRight X (B.nat_comp hη (B.nat_adjoint hm)))
    (B.nat_comp (B.nat_assoc X X X) (B.nat_comp (B.nat_whiskerLeft X (B.nat_comp hc hm)) hm)))

/-- **The separability projection is carried to the separability projection.** -/
theorem bridge_map_sepMorW {X : BalObj A} {m : X ⊗ X ⟶ X} {η : 𝟙_ (BalObj A) ⟶ X} {c : X ⊗ X ⟶ X ⊗ X}
    (hm : B.Nat m) (hη : B.Nat η) (hc : B.Nat c) :
    sepMorW (BalObj.monoidalDagger A') (B.map m hm) (B.map η hη) (B.map c hc) =
      B.map (sepMorW (BalObj.monoidalDagger A) m η c) (bridge_nat_sepMorW B hm hη hc) := by
  unfold sepMorW
  rw [B.fold_adjoint, B.fold_comp, B.fold_whiskerRight, B.fold_comp, B.fold_whiskerLeft, B.fold_leftUnitor_inv,
    B.fold_assoc, B.fold_comp, B.fold_comp, B.fold_comp, B.fold_comp]

namespace RangeCentre

variable {X : BalObj A} (V : RangeCentre (BalObj.monoidalDagger A) X)

/-- The structure maps of a vacuum are realizable. -/
structure BridgeNat (B : WordBridge A A' R R') (V : RangeCentre (BalObj.monoidalDagger A) X) : Prop where
  e : B.Nat V.e
  mul : B.Nat V.mul
  unit : B.Nat V.unit
  self : B.Nat V.self

variable {B V} (h : BridgeNat B V)
include h

/-- **The vacuum carried along a realization of words.** -/
def carried : RangeCentre (BalObj.monoidalDagger A') (wcast A' X) where
  e := B.map V.e h.e
  e_idem := by rw [B.fold_comp]; exact B.map_eq _ _ V.e_idem
  e_adj := by rw [B.fold_adjoint]; exact B.map_eq _ _ V.e_adj
  mul := B.map V.mul h.mul
  mul_supp := by
    rw [B.fold_tensorHom, B.fold_comp, B.fold_comp]; exact B.map_eq _ _ V.mul_supp
  unit := B.map V.unit h.unit
  unit_supp := by rw [B.fold_comp]; exact B.map_eq _ _ V.unit_supp
  mul_assoc := by
    rw [B.fold_whiskerRight, B.fold_comp, B.fold_whiskerLeft, B.fold_comp, B.fold_assoc, B.fold_comp]
    exact B.map_eq _ _ V.mul_assoc
  unit_mul := by
    rw [B.fold_whiskerRight, B.fold_comp, B.fold_leftUnitor_inv, B.fold_comp]
    exact B.map_eq _ _ V.unit_mul
  mul_unit := by
    rw [B.fold_whiskerLeft, B.fold_comp, B.fold_rightUnitor_inv, B.fold_comp]
    exact B.map_eq _ _ V.mul_unit
  special := by rw [B.fold_adjoint, B.fold_comp]; exact B.map_eq _ _ V.special
  frobenius := by
    rw [B.fold_adjoint, B.fold_whiskerLeft, B.fold_whiskerRight, B.fold_assoc_inv, B.fold_comp, B.fold_comp,
      B.fold_comp]
    exact B.map_eq _ _ V.frobenius
  self := B.map V.self h.self
  self_supp := by
    rw [B.fold_tensorHom, B.fold_comp, B.fold_comp]; exact B.map_eq _ _ V.self_supp
  self_unitary := by
    rw [B.fold_adjoint, B.fold_comp, B.fold_tensorHom]; exact B.map_eq _ _ V.self_unitary
  self_adjoint := by rw [B.fold_adjoint]; exact B.map_eq _ _ V.self_adjoint
  self_mul := by
    rw [B.fold_whiskerRight, B.fold_comp, B.fold_whiskerLeft, B.fold_whiskerRight, B.fold_whiskerLeft,
      B.fold_assoc, B.fold_assoc_inv, B.fold_comp, B.fold_comp, B.fold_comp, B.fold_comp, B.fold_comp]
    exact B.map_eq _ _ V.self_mul
  self_unit := by
    rw [B.fold_whiskerRight, B.fold_whiskerLeft, B.fold_leftUnitor_inv, B.fold_rightUnitor_inv, B.fold_comp,
      B.fold_comp, B.fold_comp, B.fold_comp]
    exact B.map_eq _ _ V.self_unit
  self_braid := by
    rw [B.fold_whiskerRight, B.fold_whiskerLeft, B.fold_assoc, B.fold_assoc_inv]
    simp only [B.fold_comp]
    exact B.map_eq _ _ V.self_braid
  dB := V.dB
  dB_pos := V.dB_pos
  centre_adjoint := by
    rw [bridge_map_sepMorW B h.mul h.unit h.self, B.fold_adjoint]
    exact B.map_eq _ _ V.centre_adjoint
  centre_column := by
    rw [bridge_map_sepMorW B h.mul h.unit h.self, B.fold_adjoint, B.fold_whiskerLeft, B.fold_comp, B.fold_comp,
      B.fold_smul]
    exact B.map_eq _ _ V.centre_column

theorem carried_e : (carried h).e = B.map V.e h.e := rfl
theorem carried_mul : (carried h).mul = B.map V.mul h.mul := rfl
theorem carried_unit : (carried h).unit = B.map V.unit h.unit := rfl
theorem carried_self : (carried h).self = B.map V.self h.self := rfl
theorem carried_dB : (carried h).dB = V.dB := rfl

/-- **The centre projection of the carried vacuum is the realization of the centre projection.** -/
theorem carried_sepMorW :
    sepMorW (BalObj.monoidalDagger A') (carried h).mul (carried h).unit (carried h).self =
      B.map (sepMorW (BalObj.monoidalDagger A) V.mul V.unit V.self) (bridge_nat_sepMorW B h.mul h.unit h.self) :=
  bridge_map_sepMorW B h.mul h.unit h.self

end RangeCentre

end SymPlGH.Paper.Section15
