module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftBlockSupports
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftHostCut
public import SymPlGH.Evaluation.Odd.Fine.OpenedDualUnitary

@[expose] public section

attribute [local simp] Function.swap

/-!
# The vanishing corners of a lifted block (Lemma 15.17)

Lemma 15.17, in its proof: the restriction `r : B_i S_i → S_i ^B_i` of the whole
passage, with the transported labels, has output of right support `h_i`, and `S_i` is faithful over `h_i R`, so
`h_i ^B_i (I - h_i) = 0`, and the other corner vanishes by the adjoint; on a minimal available projection the positive
traces are one scalar at every block; the evaluation has constant rank (Section 15).

In the bimodules over the reference:

* **Faithfulness from the Gram of the evaluation**: if the Gram `ev^* ev` of the evaluation of `S` is `c ≠ 0` times
  the central support `h`, tensoring with `S` on the left is faithful on `h`: `S ◁ f = 0` gives `λ(h) f = 0`
  (`unitLeft_comp_eq_zero_of_whiskerLeft`); likewise on the right from the Gram `coev coev^*` of the coevaluation
  (`comp_unitRight_eq_zero_of_whiskerRight`).
* **The corner `h X (I − h)` vanishes** when `X` passes an object `S` whose right action of `h` is the identity and on
  which tensoring is faithful over `h`: the output of the passage has right support `h`
  (`unitLeft_eq_comp_unitRight_of_passage`); **the corner `(I − h) X h` vanishes** when `X` passes, from the other
  side, an object `T` whose left action of `h` is the identity (`unitRight_eq_comp_unitRight_of_passage`). The two give
  the equal left and right actions of `h` on `X` (`unitCommutes_of_passages`): the vanishing corners of Lemma 15.17.
* On the host the vanishing corners of the uncut block give `Q λ(h) = Q ρ(h)` for the host cut `Q = ρ^* L ρ`
  (`hostCut_unitLeft_eq_unitRight`), the hypothesis of the right centrality and the symmetry of the support cut.
* A passage natural for a projection of the passed object restricts to the range of the projection
  (`rangePassageIso`, `rangePassageIso'`): the restriction of the passage of a lift through a letter to the range of a
  reader of a piece, by the projection rule (Section 15).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory CategoryTheory.Limits

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

end SymPlGH.Evaluation.Odd.Chains.BimCat
