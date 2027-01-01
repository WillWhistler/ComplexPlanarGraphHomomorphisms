module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftPassageLaws
public import SymPlGH.Evaluation.Odd.Chains.BimRange

@[expose] public section

attribute [local simp] Function.swap

/-!
# The lifts of the neutral ranges from their readings on the opened words

Lemma 15.17 (the half-passages of the bundles; the passage of neutral objects through `Y` is the restriction of their
passage through the whole pair), Lemma 15.16, Section 42 (a range is given by an isometry `j` into a sum of words).

The data of `LiftPassageData` are determined by their readings on the opened words. Let `P a` be self-adjoint
idempotent maps of the opened pairs `[a, a^v]` and `ρ a b : [a, a^v] b → b [a, a^v]` maps of opened words, unitary
from the range of `P a ⊗ 1` onto the range of `1 ⊗ P a` and fixed by `P a ⊗ 1` on their input. The range of `P a`
(`Chains.BimCat.rangeObj`) with its isometric inclusion `ι`, and the compression `(ι ⊗ 1) ρ (1 ⊗ ι^*)` as half-passage, form
lifts (`LiftPassageData.ofHat`) whose readings are `ρ` and `P` (`ofHat_ρhat`, `ofHat_Phat`). Their naturality is the
naturality of `ρ` (`natural_ofHat`). So the lifts are given by maps of opened words with the passage laws on the
readings (`HatPassageLaws`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {p : ℕ} {base : Fin p → Fin R.letters}

namespace LiftPassageData

variable (P : ∀ a : Fin p, R.openedObj laws [base a, R.dual (base a)] ⟶ R.openedObj laws [base a, R.dual (base a)])
  (idem : ∀ a, P a ≫ P a = P a) (sa : ∀ a, Chains.BimCat.adj (P a) = P a)
  (ρ : ∀ (a : Fin p) (b : Fin R.letters),
    R.openedObj laws ([base a, R.dual (base a)] ++ [b]) ⟶ R.openedObj laws ([b] ++ [base a, R.dual (base a)]))
  (hproj : ∀ a b, ρ a b = ptmap laws (P a) (𝟙 (R.openedObj laws [b])) ≫ ρ a b)
  (hul : ∀ a b, ρ a b ≫ Chains.BimCat.adj (ρ a b) = ptmap laws (P a) (𝟙 (R.openedObj laws [b])))
  (hur : ∀ a b, Chains.BimCat.adj (ρ a b) ≫ ρ a b = ptmap laws (𝟙 (R.openedObj laws [b])) (P a))

end LiftPassageData

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
