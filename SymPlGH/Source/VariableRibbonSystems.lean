module

public import SymPlGH.Source.VariableRibbonFaces
public import SymPlGH.Source.Permutation.PermutationInvariantPartPlanarity

/-!
# Euler measure of occurrence-dependent parallel ribbons

The lifted system has the same vertices and components. Every new
occurrence adds exactly one inner face, preserving the total genus.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

open scoped BigOperators Classical

variable {E : Type*}

/-- The base permutation system of the turn and the dart reversal. -/
def ribbonBaseSystem (turn : Equiv.Perm (E × Bool)) : PermutationSystem (E × Bool) :=
  ⟨turn,reverseDart⟩

/-- The permutation system of the parallel ribbons. -/
def variableRibbonSystem (turn : Equiv.Perm (E × Bool)) (extra : E → ℕ) :
    PermutationSystem (VariableRibbonDart extra) :=
  ⟨variableRibbonRotation turn extra,variableRibbonPairing extra⟩

variable (turn : Equiv.Perm (E × Bool)) (extra : E → ℕ)

private def vertexEquiv [Finite E] :
    OrbitQuotient (variableRibbonRotation turn extra) ≃ OrbitQuotient turn where
  toFun := Quotient.lift (fun dart => ⟦dart.1⟧)
    (fun a b same => Quotient.sound ((variableRibbonRotation_sameCycle turn extra a b).mp same))
  invFun := Quotient.lift (fun dart => ⟦variableRibbonBoundary extra dart⟧)
    (fun _ _ same => Quotient.sound ((variableRibbonRotation_sameCycle turn extra _ _).mpr same))
  left_inv orbit := Quotient.inductionOn orbit (fun _ =>
    Quotient.sound ((variableRibbonRotation_sameCycle turn extra _ _).mpr (Equiv.Perm.SameCycle.refl _ _)))
  right_inv orbit := Quotient.inductionOn orbit (fun _ => rfl)

/-- The ribbon rotation has the orbits of the base rotation. -/
theorem variableRibbonRotation_orbitCount [Fintype E] :
    orbitCount (variableRibbonRotation turn extra) = orbitCount turn :=
  orbitCount_eq_of_orbitQuotient_equiv (vertexEquiv turn extra)

private theorem projects [Finite E] (a b : VariableRibbonDart extra)
    (step : (variableRibbonSystem turn extra).Step a b) : (ribbonBaseSystem turn).Connected a.1 b.1 := by
  rcases step with step | step
  · change variableRibbonRotation turn extra a = b at step
    subst b
    exact (ribbonBaseSystem turn).connected_of_left_sameCycle
      ((variableRibbonRotation_sameCycle turn extra _ _).mp
        (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)))
  · change variableRibbonPairing extra a = b at step
    subst b
    exact Relation.EqvGen.rel _ _ (Or.inr rfl)

private theorem lifts [Finite E] (a b : E × Bool) (step : (ribbonBaseSystem turn).Step a b) :
    (variableRibbonSystem turn extra).Connected (variableRibbonBoundary extra a) (variableRibbonBoundary extra b) := by
  rcases step with step | step
  · change turn a = b at step
    subst b
    exact (variableRibbonSystem turn extra).connected_of_left_sameCycle
      ((variableRibbonRotation_sameCycle turn extra _ _).mpr
        (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)))
  · change reverseDart a = b at step
    subst b
    refine Relation.EqvGen.trans _ (variableRibbonPairing extra (variableRibbonBoundary extra a)) _ ?_ ?_
    · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    · exact (variableRibbonSystem turn extra).connected_of_left_sameCycle
        ((variableRibbonRotation_sameCycle turn extra _ _).mpr (Equiv.Perm.SameCycle.refl _ _))

private def componentEquiv [Finite E] :
    (variableRibbonSystem turn extra).ComponentQuotient ≃ (ribbonBaseSystem turn).ComponentQuotient where
  toFun := Quotient.lift (fun dart => ⟦dart.1⟧)
    (fun _ _ same => Quotient.sound (eqvGen_map_of_rel Sigma.fst (projects turn extra) same))
  invFun := Quotient.lift (fun dart => ⟦variableRibbonBoundary extra dart⟧)
    (fun _ _ same => Quotient.sound (eqvGen_map_of_rel (variableRibbonBoundary extra) (lifts turn extra) same))
  left_inv orbit := Quotient.inductionOn orbit (fun _ =>
    Quotient.sound ((variableRibbonSystem turn extra).connected_of_left_sameCycle
      ((variableRibbonRotation_sameCycle turn extra _ _).mpr (Equiv.Perm.SameCycle.refl _ _))))
  right_inv orbit := Quotient.inductionOn orbit (fun _ => rfl)

/-- The ribbon system has the components of the base system. -/
theorem variableRibbonSystem_componentCount [Finite E] :
    (variableRibbonSystem turn extra).componentCount = (ribbonBaseSystem turn).componentCount :=
  Nat.card_congr (componentEquiv turn extra)

/-- Adding variable ribbon lanes keeps the planar Euler measure of the base system. -/
theorem variableRibbonSystem_planarEulerMeasure [Fintype E] :
    (variableRibbonSystem turn extra).planarEulerMeasure = (ribbonBaseSystem turn).planarEulerMeasure := by
  have vertex : orbitCount (variableRibbonSystem turn extra).left = orbitCount (ribbonBaseSystem turn).left :=
    variableRibbonRotation_orbitCount turn extra
  have faces : orbitCount ((variableRibbonSystem turn extra).left * (variableRibbonSystem turn extra).right) =
      orbitCount ((ribbonBaseSystem turn).left * (ribbonBaseSystem turn).right) + ∑ e, extra e :=
    variableRibbonFace_orbitCount turn extra
  have old : Fintype.card (E × Bool) / 2 = Fintype.card E := by
    simp [Fintype.card_prod]
  have expanded : Fintype.card (VariableRibbonDart extra) / 2 = Fintype.card E + ∑ e, extra e := by
    rw [Fintype.card_congr (variableRibbonOccurrence extra),Fintype.card_prod,Fintype.card_bool,
      Nat.mul_div_cancel _ (by decide),Fintype.card_sigma]
    simp [Finset.sum_add_distrib,Nat.add_comm]
  unfold PermutationSystem.planarEulerMeasure PermutationSystem.eulerPotential
  rw [variableRibbonSystem_componentCount,vertex,faces,old,expanded]
  push_cast
  ring

end SymPlGH.Source.Permutation
