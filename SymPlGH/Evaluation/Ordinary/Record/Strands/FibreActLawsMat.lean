module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreActAdjoint

/-!
# The laws of a left and a right action of the strand on a letter, from matrix identities

Section 17 (the balanced actions, their associativity), Lemma 17.27.

Let `act : N ⊗ X → X` and `ν : X ⊗ N → X` be generated maps acting on a word `X` on the left and on the right, for a
product `μ` with unit `η` of `N`. When, as matrices, both actions are associative over `μ` and with each other, the
unit acts on both sides by a projection `P` of `X`, and the adjoint of each action is the action on a leg of the cup
`μ† η`, their fibres satisfy the laws `ActLaws` used by the matrix units (`actLawsOfMat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Kronecker BigOperators

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {N X : Word L} (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N)
  (act : F.homSpan (.tensor N X) X) (ν : F.homSpan (.tensor X N) X) (P : F.homSpan X X)

/-- **The laws of a left and a right action of `N` on `X`, from the corresponding matrix identities.** -/
def actLawsOfMat
    (hL : act.1 * ((1 : Mat F.dim N N) ⊗ₖ act.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N)
      (Index F.dim X)) = act.1 * (μ.1 ⊗ₖ (1 : Mat F.dim X X)))
    (hR : ν.1 * (ν.1 ⊗ₖ (1 : Mat F.dim N N)) = ν.1 * ((1 : Mat F.dim X X) ⊗ₖ μ.1) *
      ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim N) (Index F.dim N)))
    (hLR : act.1 * ((1 : Mat F.dim N N) ⊗ₖ ν.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim X)
      (Index F.dim N)) = ν.1 * (act.1 ⊗ₖ (1 : Mat F.dim N N)))
    (huL : act.1 * (η.1 ⊗ₖ (1 : Mat F.dim X X)) = P.1 * ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit))
    (huR : ν.1 * ((1 : Mat F.dim X X) ⊗ₖ η.1) = P.1 * ofEquiv (Equiv.prodUnique (Index F.dim X) Unit))
    (hdL : act.1ᴴ = ((1 : Mat F.dim N N) ⊗ₖ act.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N)
      (Index F.dim X)) * ((cupOf μ η).1 ⊗ₖ (1 : Mat F.dim X X)) *
        (ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit))ᴴ)
    (hdR : ν.1ᴴ = (ν.1 ⊗ₖ (1 : Mat F.dim N N)) * (ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim N)
      (Index F.dim N)))ᴴ * ((1 : Mat F.dim X X) ⊗ₖ (cupOf μ η).1) *
        (ofEquiv (Equiv.prodUnique (Index F.dim X) Unit))ᴴ) :
    ActLaws (R.mulFam μ) (R.cupVec μ η) (R.unitVec η) (fun a c => R.map act a c) (fun a c => R.map ν a c)
      (fun a c => R.map P a c) where
  mL₁ := fun a c => R.map ⟨μ.1 ⊗ₖ (1 : Mat F.dim X X), F.tensor_mem μ.2 (F.one_mem X)⟩ a c
  mR₁ := fun a c => R.map ⟨(1 : Mat F.dim X X) ⊗ₖ μ.1, F.tensor_mem (F.one_mem X) μ.2⟩ a c
  actL₁ := fun a c => R.map ⟨(1 : Mat F.dim N N) ⊗ₖ act.1, F.tensor_mem (F.one_mem N) act.2⟩ a c
  actR₁ := fun a c => R.map ⟨ν.1 ⊗ₖ (1 : Mat F.dim N N), F.tensor_mem ν.2 (F.one_mem N)⟩ a c
  actRL₁ := fun a c => R.map ⟨(1 : Mat F.dim N N) ⊗ₖ ν.1, F.tensor_mem (F.one_mem N) ν.2⟩ a c
  actLR₁ := fun a c => R.map ⟨act.1 ⊗ₖ (1 : Mat F.dim N N), F.tensor_mem act.2 (F.one_mem N)⟩ a c
  eL₁ := fun a c => R.map ⟨η.1 ⊗ₖ (1 : Mat F.dim X X), F.tensor_mem η.2 (F.one_mem X)⟩ a c
  eR₁ := fun a c => R.map ⟨(1 : Mat F.dim X X) ⊗ₖ η.1, F.tensor_mem (F.one_mem X) η.2⟩ a c
  κL₁ := fun a c => R.map ⟨(cupOf μ η).1 ⊗ₖ (1 : Mat F.dim X X), F.tensor_mem (cupOf μ η).2 (F.one_mem X)⟩ a c
  κR₁ := fun a c => R.map ⟨(1 : Mat F.dim X X) ⊗ₖ (cupOf μ η).1, F.tensor_mem (F.one_mem X) (cupOf μ η).2⟩ a c
  hmL := R.natL_map μ
  hmR := R.natR_map μ
  hactL := R.natR_map act
  hactR := R.natL_map ν
  hactRL := R.natR_map ν
  hactLR := R.natL_map act
  heL := R.natPt_map η
  heR := R.natPtR_map η
  hκL := R.natPt_map (cupOf μ η)
  hκR := R.natPtR_map (cupOf μ η)
  assocL a c := by
    rw [← R.map_comp, ← R.map_comp, ← R.map_comp]
    exact R.map_congr_val (by rw [← hL]; simp only [Matrix.mul_assoc]; rfl) _ _ a c
  assocR a c := by
    rw [← R.map_comp, ← R.map_comp, ← R.map_comp]
    exact R.map_congr_val (by rw [hR]; simp only [Matrix.mul_assoc]; rfl) _ _ a c
  assocLR a c := by
    rw [← R.map_comp, ← R.map_comp, ← R.map_comp]
    exact R.map_congr_val (by rw [← hLR]; simp only [Matrix.mul_assoc]; rfl) _ _ a c
  unitL b c := by
    rw [← R.map_comp, ← R.map_comp]
    exact R.map_congr_val huL _ _ b c
  unitR a b := by
    rw [← R.map_comp, ← R.map_comp]
    exact R.map_congr_val huR _ _ a b
  dagL a c := by
    rw [← R.map_adjoint, ← R.map_comp, ← R.map_comp, ← R.map_comp]
    exact R.map_congr_val (by rw [hdL]; simp only [Matrix.mul_assoc]; rfl) _ _ a c
  dagR a c := by
    rw [← R.map_adjoint, ← R.map_comp, ← R.map_comp, ← R.map_comp]
    exact R.map_congr_val (by rw [hdR]; simp only [Matrix.mul_assoc]; rfl) _ _ a c

end RegularFibre

end SymPlGH.Evaluation.Ordinary
