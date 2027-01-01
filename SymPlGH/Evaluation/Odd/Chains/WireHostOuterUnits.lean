module

public import SymPlGH.Evaluation.Odd.Chains.WireHostOuter
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.NestedCup
public import SymPlGH.Evaluation.Odd.Chains.WireHostAction
public import SymPlGH.Evaluation.Odd.Chains.PositionSeed
public import SymPlGH.Evaluation.Odd.Chains.BimImageRange
/-!
# The unit of a pair of hosts acting from the exterior of the dual-then-direct pair (Section 10)

Section 15 and Lemma 15.16 (the realized units of the probes), Section 15 (the
chains pass the units of the probes literally).

* `legsPass`, `legsPass_unit`: the passage of a host `X₁ ⊗ X₂` through an object, cabled from the passages of its two
  legs, passes the product of two literally passed states literally;
* `objPass`, `objPass_unit`: the passage of an object through a pair of objects, from its passages through each, passes
  a literally passed state literally;
* `ChainData.hostPairPass`: the passage of the host of two probe sides through the pair `Wᵛ ⊗ W` (the chains through
  `Wᵛ`, then through `W`), actual (`hostPairPass_actual`), passing the unit of the host literally
  (`hostPairPass_unit`);
* `ChainData.hostOuter`: **the action of a pair of hosts of two realized probes from the exterior of `Wᵛ ⊗ W`**: the
  second host passes the pair, the first acts on `Wᵛ` from the left and the second on `W` from the right; actual
  (`hostOuter_actual`); its unit acts by `κ₁κ₂κ₂κ₁` times one cut of the middle region of the pair by the cut loops of
  the positions of the two realized units (`hostOuter_unitReal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

section Passages

variable {X X₁ X₂ Y Y' : C}

/-- The passage of a host `X₁ ⊗ X₂` through `Y`, cabled from the passages of its two legs. -/
def legsPass (q₁ : X₁ ⊗ Y ⟶ Y ⊗ X₁) (q₂ : X₂ ⊗ Y ⟶ Y ⊗ X₂) : (X₁ ⊗ X₂) ⊗ Y ⟶ Y ⊗ (X₁ ⊗ X₂) :=
  (α_ X₁ X₂ Y).hom ≫ (X₁ ◁ q₂) ≫ (α_ X₁ Y X₂).inv ≫ (q₁ ▷ X₂) ≫ (α_ Y X₁ X₂).hom

/-- The passage of `X` through a pair `Y ⊗ Y'`, from its passages through each. -/
def objPass (r : X ⊗ Y ⟶ Y ⊗ X) (r' : X ⊗ Y' ⟶ Y' ⊗ X) : X ⊗ (Y ⊗ Y') ⟶ (Y ⊗ Y') ⊗ X :=
  (α_ X Y Y').inv ≫ (r ▷ Y') ≫ (α_ Y X Y').hom ≫ (Y ◁ r') ≫ (α_ Y Y' X).inv

end Passages

namespace ChainData

variable (D : ChainData d act)

/-- **The passage of the host of two probe sides through the pair `Wᵛ ⊗ W`** (for Lemma 10.4): the cabled chains
through `Wᵛ`, then through `W`. -/
def hostPairPass (s₁ s₂ : D.ProbeSide) :
    (s₁.probe.obj ⊗ s₂.probe.obj) ⊗ (D.Wd ⊗ D.W) ⟶ (D.Wd ⊗ D.W) ⊗ (s₁.probe.obj ⊗ s₂.probe.obj) :=
  objPass (legsPass s₁.toWd.map s₂.toWd.map) (legsPass s₁.toW.map s₂.toW.map)

variable {D}

variable (D)

/-- **The action of a pair of hosts of two realized probes from the exterior of the pair `Wᵛ ⊗ W`**
(for Lemma 10.4): the second host passes the pair by the chains, the first acts on `Wᵛ` from the left and the second on
`W` from the right, each probe through its realized unit. -/
def hostOuter {s₁ s₂ : D.ProbeSide} {T₁ T₂ : List Bool} (ι₁ : s₁.probe.obj ⟶ D.wordObj T₁)
    (ι₂ : s₂.probe.obj ⟶ D.wordObj T₂) :
    ((s₁.probe.obj ⊗ s₂.probe.obj) ⊗ (s₁.probe.obj ⊗ s₂.probe.obj)) ⊗ (D.Wd ⊗ D.W) ⟶ D.Wd ⊗ D.W :=
  D.pairOuter (D.hostLeft ι₁ ι₂) (D.hostRight ι₁ ι₂) (D.hostPairPass s₁ s₂)

variable {D}

end ChainData

end SymPlGH.Evaluation.Odd.Chains
