module

public import SymPlGH.Evaluation.Odd.Record.ChainPairing
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerNode
/-!
# Bounded windows of the three-cycle tests at a cut

Lemma 15.24 (the three neutral inputs are carried along the
word to their actions, the remaining inputs passing the earlier letters by their supplied passages, so that at most
three moving factors are needed; at every interval cut its two end indices and those of the at most two
other moving inputs are kept, so that at an interval boundary there are at most three moving bounded
indices together with the ordinary balance ends).

* `WindowSplits A B Z Z₁ Z₂`: the operator `Z` of `A ++ B` acts on chain composites of right-linear maps as
  `∑_m (Z₁ₘ ⋆ Z₂ₘ)`.
* `CycleWindow V w₀` (statement): the action of the state of every class three-cycle of a word `A ++ B` splits at the
  cut through a window of at most `w₀` terms, `w₀` depending only on the fixed data.
* `windowSplits_of_juxt`: a state of `A ++ B` acting as the tensor product of the actions of a state `p` of `A` at the
  member `Cᵢ` and a state `q` of `B` at the member `Cⱼ` (the juxtaposition) splits through the window of one term
  `(act p, act q)`: the case of a three-cycle inside one half, with the unit state on the other half.
* `pairing_window_of_splits`: with a split, the matrix elements of the test on chain composites are contractions of
  the matrix elements of the window operators of the halves (`pairing_chainOn_window`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators

namespace VerificationData
open VerShared (chainOn opCoords permOp)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

variable (laws) in
/-- **A split of an operator of `A ++ B` at the cut through a window**: on chain composites of right-linear maps,
`Z (X₁ ⋆ X₂) = ∑_m (Z₁ₘ X₁) ⋆ (Z₂ₘ X₂)`. -/
def WindowSplits (A B : List (Fin V.pieces)) {w : ℕ}
    (Z : Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K)
    (Z₁ : Fin w → Matrix (R.Reg × WordIdx R.letterDim (A.map V.base))
      (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K)
    (Z₂ : Fin w → Matrix (R.Reg × WordIdx R.letterDim (B.map V.base))
      (R.Reg × WordIdx R.letterDim (B.map V.base)) L.K) :
    Prop :=
  ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
    Z * chainOn A B X₁ X₂ = ∑ m, chainOn A B (Z₁ m * X₁) (Z₂ m * X₂)

variable (V) in
/-- **The bounded window of the three-cycle tests** (Lemma 15.24; statement): there is a bound `w₀`
on the fixed data such that for every word `A ++ B`, class map, class three-cycle `g` and state `S` with fibre operator
the graded place permutation of `g`, the action of `S` splits at the cut through a window of at most `w₀` terms. -/
def CycleWindow (w₀ : ℕ) : Prop :=
  ∀ (A B : List (Fin V.pieces)) (C : Type) [DecidableEq C] (cls : Fin (A ++ B).length → C),
    ∀ g ∈ classThreeCycles cls, ∀ S : V.NMor [] (A ++ B), S.ω = opCoords (A ++ B) (V.permOp (A ++ B) g) →
      ∃ (w : ℕ) (Z₁ : Fin w → Matrix (R.Reg × WordIdx R.letterDim (A.map V.base))
          (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K)
        (Z₂ : Fin w → Matrix (R.Reg × WordIdx R.letterDim (B.map V.base))
          (R.Reg × WordIdx R.letterDim (B.map V.base)) L.K),
        w ≤ w₀ ∧ WindowSplits laws A B (V.stateMat (A ++ B) S) Z₁ Z₂

end VerificationData

end SymPlGH.Evaluation.Odd.Record
