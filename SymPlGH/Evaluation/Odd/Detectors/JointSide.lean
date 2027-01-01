module

public import SymPlGH.Evaluation.Odd.Detectors.WordDensity
public import SymPlGH.Evaluation.Odd.Fine.HostFrobenius
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftBlockFacts
public import SymPlGH.Evaluation.Odd.Record.Cut.CutHostChart
public import SymPlGH.Evaluation.Odd.Chains.BraidedStrands

/-!
# The joint side of the two chains (Section 15)

Section 15 (the chains `R: P W → W P`, `S : Q W → W Q` with their genuine mates,
natural for the products and units of the probes), Section 15 (the joint crossing passes the
wire), Section 15 (the host of the two
probes and its vacuum), Section 15 (the twisted product of the two probes).

For the chain data and a crossing `τ : P Q → Q P` of the two probes passing their products and units
(`Fine.TwistPassage`):

* the host `Q P` with the twisted product `(m_Q ⊗ m_P)(1 ⊗ τ ⊗ 1)` and the unit `η_Q ⊗ η_P` is a special dagger
  Frobenius algebra (`ChainData.jointProbe`);
* with the passages `S ⊗ R` through `W` and `Sᵛ ⊗ Rᵛ` through `Wᵛ` (the right probe passing after the left) it is a
  probe side (`ChainData.jointSide`);
* when `τ` passes the wire and its dual (Section 15), the joint side has the laws of a side: its passages are natural
  for the twisted product and its unit, and the cup of `Wᵛ ⊗ W` passes their cable (`jointSide_laws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)
  {τ : D.P.obj ⊗ D.Q.obj ⟶ D.Q.obj ⊗ D.P.obj} (hτ : TwistPassage D.Q D.P τ)

/-- The passage of a tensor product of two passages with actual maps is actual. -/
theorem tensorLeft_actual {A B Z : C} {p : Passage d A Z} {q : Passage d B Z} (hp : p.map ∈ act.actual)
    (hq : q.map ∈ act.actual) : (p.tensorLeft q).map ∈ act.actual := by
  simp only [Passage.tensorLeft]
  exact act.comp_mem (act.associator_mem _ _ _) (act.comp_mem (act.whiskerLeft_mem _ hq)
    (act.comp_mem (Detectors.actual_associator_inv' _ _ _) (act.comp_mem (act.whiskerRight_mem _ hp)
      (act.associator_mem _ _ _))))

end SymPlGH.Evaluation.Odd.Chains.ChainData

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Fine

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)
  {τ : D.P.obj ⊗ D.Q.obj ⟶ D.Q.obj ⊗ D.P.obj} (hτ : TwistPassage D.Q D.P τ)

end SymPlGH.Evaluation.Odd.Detectors
