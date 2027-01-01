module

public import SymPlGH.Evaluation.Odd.Chains.FullSupport

/-!
# The chains of one pair of slots with the trivial positions (Section 15)

See Lemmas 15.16 and 15.17 (proof: the realisation of a lift at a pair of slots).

At one pair of slots kept last the chains of Lemma 15.16 are a `ChainCore`: the positions of the copied points at
the two slots do not resolve the identity. The data of the chains do not involve the positions
beyond their commuting with the
probes, and a corner is a field of its own wherever it is used (`ChainData.JointCorner.e`); so the same chains with the
trivial position on each side are a `ChainData` (`ChainCore.unitPositions`), whose wires keep their full support
(`ChainCore.unitPositions_fullSupport`: a position `z` with `z W e ≠ 0` gives `W e ≠ 0`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ChainCore

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

/-- The identity of the unit commutes with every object. -/
theorem unitCommutes_id (X : C) : UnitCommutes (𝟙 (𝟙_ C)) X := by
  unfold UnitCommutes
  simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

/-- **The chains with the trivial position on each side** (Lemma 15.16 at one pair of slots): the data of the core, with
the identity of the unit as the only position of each shore. -/
def unitPositions (Ch : ChainCore d act) : ChainData d act where
  toChainCore :=
    { Ch with
      hL := 1
      hR := 1
      zL := fun _ => 𝟙 (𝟙_ C)
      zR := fun _ => 𝟙 (𝟙_ C)
      zL_idem := fun i j => by
        rw [Subsingleton.elim i j, ite_eq_left rfl, Category.comp_id]
      zR_idem := fun i j => by
        rw [Subsingleton.elim i j, ite_eq_left rfl, Category.comp_id]
      zL_actual := fun _ => act.id_mem _
      zR_actual := fun _ => act.id_mem _
      P_positions := ⟨fun _ => unitCommutes_id _, fun _ => unitCommutes_id _⟩
      Q_positions := ⟨fun _ => unitCommutes_id _, fun _ => unitCommutes_id _⟩ }
  zL_sum := by simp
  zR_sum := by simp

/-- The action of the identity of the unit is the identity. -/
theorem lact_id (X : C) : lact (𝟙 (𝟙_ C)) X = 𝟙 X := by
  unfold lact
  simp only [id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

end SymPlGH.Evaluation.Odd.Chains.ChainCore
