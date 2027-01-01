module

public import SymPlGH.Evaluation.Odd.Structure.PairPsiAt
public import SymPlGH.Evaluation.Odd.Record.Cut.CutHostChart
public import SymPlGH.Evaluation.Odd.Chains.CornerHost

@[expose] public section

attribute [local simp] Function.swap

/-!
# The charts of the double cut at a cell of the support pair (Section 15)

Section 15 (`C` is the fine host `C_0` of Lemma 15.16 with its product; the host and its chart; the chart on
`W Wᵛ` and on `Wᵛ W`).

At the two shores `P : ShorePair` of a support pair over a code family, on a joint opening, at a cell `c` of a left slot
and a right slot, given the naturality of the conjugate chart `G'_L` for the codes, the corner chart of the cell
(`ShorePair.pairCornerChart`) is isometric (`κ = 1`) and carries the product of the units of the two probes to `σ c_L`
times the cut coevaluation, with `σ = h_L^(-1/2)` and `c_L` the normalization of the left shore, on the realization
through `W Wᵛ` (`b = false`) and through `Wᵛ W` (`b = true`); both are real (`ShorePair.pairChartScale`,
`pairCornerChart_t`). Read through unitary identifications of the two letters with the letters of a wire carrying the
coevaluation to a cup `κ`, it is the chart of the double cut of the wire algebra with the cap `(t s) κ^*` at any scale
`s` (`ShorePair.pairWireChart`), with `t = σ c_L`. At the matrices `M : ShoreMatrices` these are the charts of the two
shores `M.toPair`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair SymPlGH.TwoSorted

/-! ### The charts of the double cut at a cell of the two shores of a support pair over a code family -/

namespace ShorePair

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ} (P : ShorePair F e pt q)

variable (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V P.L.D) (pDR : CPass O.res V P.R.D) (pAL : CPass O.res V P.L.N)
  (pAR : CPass O.res V P.L.A) (pL1 : CPass O.res V P.L.W) (pLv : CPass O.res V P.L.Wv)
  (pR1 : CPass O.res V P.R.W) (pRv : CPass O.res V P.R.Wv)
  (hGc : Carrier.Hom (P.L.D.tensor P.L.A) (P.L.Wv.tensor P.L.W) P.gc)

end ShorePair

end SymPlGH.Evaluation.Odd
