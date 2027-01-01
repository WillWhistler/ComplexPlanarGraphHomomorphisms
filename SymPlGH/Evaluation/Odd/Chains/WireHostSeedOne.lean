module

public import SymPlGH.Evaluation.Odd.Chains.WireHostSeed
public import SymPlGH.Evaluation.Odd.Chains.WireHostAction
/-!
# The actions of a host on the wire and the dual wire fed with the seeds (Section 15)

Lemmas 15.16 and 15.17 and Section 15.

On the chains of a support pair, for a host realized in alternating words `T₁`, `T₂`:

* `hostLeft_seed`, `hostRight_seed`: the action of the realization words on the dual wire (on the wire), fed with the
  seed tensors, gives the dual seed (the seed);
* `leftCut`, `rightCut`: these actions as maps of words, with `leftCut_seed`, `rightCut_seed`, `leftCut_actual`,
  `rightCut_actual`;
* `wRetr`, `wdRetr`: the left inverses of the seed tensors of the words of one letter;
* `adjoint_hostLeft_eq`, `adjoint_hostRight_eq`: an action of the host read through an isometric realization of its
  source is the range projection followed by the action of the realization words;
* `pairMiddleOne_eq_comp`: the action in the middle of `Wᵛ W` is the passages of the hosts followed by the product of
  the two actions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Detectors.Alpha

universe u v

namespace ChainData

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  (D : ChainData d act)

/-- **The left action of the realization words of a host on the dual wire, as a map of words.** -/
def leftCut (T₁ T₂ : List Bool) : D.wordObj ((T₁ ++ T₂) ++ [true]) ⟶ D.wordObj [true] :=
  (D.appendIso (T₁ ++ T₂) [true]).hom ≫ ((D.appendIso T₁ T₂).hom ⊗ₘ D.wdIso.hom) ≫
    D.hostLeft (𝟙 (D.wordObj T₁)) (𝟙 (D.wordObj T₂)) ≫ D.wdIso.inv

/-- **The right action of the realization words of a host on the wire, as a map of words.** -/
def rightCut (T₁ T₂ : List Bool) : D.wordObj ([false] ++ (T₁ ++ T₂)) ⟶ D.wordObj [false] :=
  (D.appendIso [false] (T₁ ++ T₂)).hom ≫ (D.wIso.hom ⊗ₘ (D.appendIso T₁ T₂).hom) ≫
    D.hostRight (𝟙 (D.wordObj T₁)) (𝟙 (D.wordObj T₂)) ≫ D.wIso.inv

end ChainData

end SymPlGH.Evaluation.Odd.Chains
