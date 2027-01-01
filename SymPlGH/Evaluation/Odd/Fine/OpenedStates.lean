module

public import SymPlGH.Evaluation.Odd.Fine.HostOpened
public import SymPlGH.Evaluation.Odd.Detectors.DensityGrading

/-!
# States, readers and cables through opened passages (Lemma 13.19; the proof of Lemma 15.16)

Lemma 13.19 (`F` is a strong monoidal dagger functor; the opening of
a map natural for the codes), the proof of Lemma 15.16 for (o) (`R`, `R_(p_t)`, `p_t` and
`P^+` are natural for the code passages, so they are morphisms of the opening; cabling letter by
letter).

On a slot resolution at a passing component, the opened maps built from natural matrices by states,
passages, readers and cables are openings of natural matrices, read through the tensor comparisons:

* `opened_stateThrough`: a natural state `v` of `Q` inserted on the right of `P` and passed by the opening
  of `g : P ⊗ Q → Q ⊗ P` is the opening of `g (1 ⊗ v)`;
* `opened_stateLeft`: a natural state inserted on the left is the opening of `v ⊗ 1`;
* `cableMat`, `hom_cableMat`, `opened_cable`: the cable of `P ⊗ P` through `Q` from the opened passage
  of `P` is the opening of the cable of the matrices (`tensorLeftMap` on the openings);
* `opened_readerState`: a natural state `w` of `Q ⊗ K` followed by the opening of a natural map
  `ρ : K ⊗ P → P` on the last two factors is the opening of `(1 ⊗ ρ)(w ⊗ 1)`;
* `opened_pairReading`: if the opened cable of `P ⊗ P` through `Q` passes the opened state of `v`
  literally on the opening of a natural `E`, then `cable (1 ⊗ v) E` and `(v ⊗ 1) E` have equal openings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Evaluation.Odd.Detectors (tensorLeftMap ReadsOn)
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z]

variable {R hV hp}

/-- **The cable of `P ⊗ P` through `Q`** from a passage `g` of `P` through `Q`:
`(P ⊗ P) ⊗ Q → P ⊗ (P ⊗ Q) → P ⊗ (Q ⊗ P) → (P ⊗ Q) ⊗ P → (Q ⊗ P) ⊗ P → Q ⊗ (P ⊗ P)`. -/
def cableMat (g : Matrix (Y × X) (X × Y) ℂ) : Matrix (Y × (X × X)) ((X × X) × Y) ℂ :=
  (Carrier.assocMat Y X X)ᴴ * ((g ⊗ₖ (1 : Matrix X X ℂ)) * (Carrier.assocMat X Y X *
    (((1 : Matrix X X ℂ) ⊗ₖ g) * (Carrier.assocMat X X Y)ᴴ)))

end SymPlGH.Evaluation.Odd.Fine
