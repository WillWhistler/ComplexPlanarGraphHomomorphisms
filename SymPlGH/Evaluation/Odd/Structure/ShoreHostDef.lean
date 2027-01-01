module

public import SymPlGH.Evaluation.Odd.Structure.ShoreHostAt
public import SymPlGH.Evaluation.Odd.Structure.OuterWireLaws
public import SymPlGH.Evaluation.Odd.Chains.BalancingProjection

/-!
# The S-host at a support pair (Lemma 15.16)

Let `Z_R := G_L(D_L ⊗ A_R)` be the range of the chart `G_L` and `E_p := M Mᵛ = End_K(M)`; the passage
`c^S := (I ⊗ S)(R_L ⊗ I)` of `D_L` through `Z_R` is the S-host: `F(Z_R)` is the sum over the right positions `j` of
the `E_(z^R_j)`, and the `p`-corner of `F(c^S)` is a passage of `P_p := p calA` through `E_p` (Lemma 15.16); here at
the matrices `M : ShoreMatrices` of the left shore.

On a joint old opening of the outer code family of `M`, at a component passing the carriers
`V = L1`, `Vᵛ = Lv`, `D_L`, `A_R`, and at the right position `p = z^R_j` of the copied point of `O_R`
at a right slot `i`:

* `ShoreMatrices.shoreEnd`: the cut endomorphism algebra `E_p = M Mᵛ` of `M = pW`, `W = F(V)`, with
  `d = a^(-1/2) ev_M`, `a^(1/2) = |S|^(1/2)` the scale of the chart unit;
* `ShoreMatrices.shoreHost`: **the S-host**: the host `Z = F(D_L ⊗ A_R)` with the product and unit of
  the chart `G_L`, `calA = F(D_L)`, the opened passage `F(c^S)` of `calA` through `Z`, the host map
  `s : M Mᵛ → F(Z)` of the chart (an isometry onto `pZ`, multiplicative and unital: the chart sends
  the product of the host to `a^(-1/2)` times the composition and the unit to `a^(1/2)` times the
  identity, and `p F(V ⊗ Vᵛ) p` lies in the range of the opened chart), and the splitting of
  `p calA` by the range of the left action of `p`;
* `ShoreMatrices.shoreHost_p`, `shoreHost_s`: its position is `p` and its host map is that of the chart.

These are the left shore `M.leftSide` of the constructions over a side (`ShoreSide`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv)

/-- **The cut endomorphism algebra `E_p = M Mᵛ`** of the cut wire `M = pW`, `W = F(V)`, with the scale
`a^(1/2) = |S|^(1/2)` of the chart unit (Lemma 15.16). -/
abbrev shoreEnd : EndAlgebra (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) :=
  M.leftSide.shoreEnd O hV hp i pL1

/-- The passes of the host words `D_L`, `A_R`. -/
abbrev hostPasses : SHostPasses O.res (V := V) M.DL M.AR :=
  M.leftSide.hostPasses O hV hp pDL pAR

/-- **The host map of the chart `G_L`**: `s = (ι ⊗ jd) Φ F(G_L)^* : M Mᵛ → F(D_L ⊗ A_R)`. -/
abbrev shoreHostMap :
    BimCat.cutObj (M.pos O hV i) (M.pos_central O hV i) (carrierData O.res M.L1 hV hp pL1).letter
        (M.pos_idem O hV i) (M.pos_star O hV i) ⊗
      BimCat.dualObj (BimCat.cutObj (M.pos O hV i) (M.pos_central O hV i)
        (carrierData O.res M.L1 hV hp pL1).letter (M.pos_idem O hV i) (M.pos_star O hV i)) ⟶
      (carrierData O.res (M.DL.tensor M.AR) hV hp (passesCarrier_tensor O.res hV hp _ _ pDL pAR)).letter :=
  M.leftSide.shoreHostMap O hV hp i pDL pAR pL1 pLv

/-- **The corner `p F(V ⊗ Vᵛ) p` lies in the range of the opened chart** (Lemma 15.16). -/
theorem shore_cornerRange (hi : O.sort i = true) :
    unitLeft (BimCat.centralUnit (M.pos O hV i) (M.pos_central O hV i))
        (carrierData O.res (M.L1.tensor M.Lv) hV hp (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)).letter ≫
      unitRight (BimCat.centralUnit (M.pos O hV i) (M.pos_central O hV i))
        (carrierData O.res (M.L1.tensor M.Lv) hV hp (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)).letter ≫
      BimCat.adj (carrierHom O.res hV hp M.chart_hom (passesCarrier_tensor O.res hV hp _ _ pDL pAR)
        (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)) ≫
      carrierHom O.res hV hp M.chart_hom (passesCarrier_tensor O.res hV hp _ _ pDL pAR)
        (passesCarrier_tensor O.res hV hp _ _ pL1 pLv) =
    unitLeft (BimCat.centralUnit (M.pos O hV i) (M.pos_central O hV i))
        (carrierData O.res (M.L1.tensor M.Lv) hV hp (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)).letter ≫
      unitRight (BimCat.centralUnit (M.pos O hV i) (M.pos_central O hV i))
        (carrierData O.res (M.L1.tensor M.Lv) hV hp (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)).letter :=
  M.leftSide.shore_cornerRange O hV hp i pDL pAR pL1 pLv hi

/-- **The S-host** (Lemma 15.16). -/
def shoreHost (hi : O.sort i = true) : ShoreHost (M.shoreEnd O hV hp i pL1) :=
  M.leftSide.shoreHost O hV hp i pDL pAR pL1 pLv hi

/-- The projection of the S-host of the shore is the position unit. -/
theorem shoreHost_p (hi : O.sort i = true) :
    (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).p = M.posUnit O hV i := rfl

/-- The structure map of the S-host of the shore is the S-host map of the shore. -/
theorem shoreHost_s (hi : O.sort i = true) :
    (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).s = M.shoreHostMap O hV hp i pDL pAR pL1 pLv := rfl

/-- **The rank fraction of the right position on the wire** (Lemma 15.16):
`Tr_W(l(p) r(k)) = |S| τ(k)`. -/
theorem shore_trace (hi : O.sort i = true) (k : cornerAlg hV) :
    ((carrierData O.res M.L1 hV hp pL1).letter.bim.left (M.pos O hV i) *
      (carrierData O.res M.L1 hV hp pL1).letter.bim.right (op k)).trace =
      (pair.rightSupport.card : ℂ) * (cornerRefFrobenius hV).τ k :=
  M.leftSide.shore_trace O hV hp i pL1 hi k

/-- **The laws of `E_p = M Mᵛ`** at the right position (Lemma 15.16). -/
theorem shoreEnd_laws (hi : O.sort i = true) : (M.shoreEnd O hV hp i pL1).Laws :=
  M.leftSide.shoreEnd_laws O hV hp i pL1 hi

/-- The endomorphism algebra of the shore wire satisfies the snake identity. -/
theorem shoreEnd_snake : (M.shoreEnd O hV hp i pL1).Snake :=
  M.leftSide.shoreEnd_snake O hV hp i pL1

/-- The endomorphism algebra of the shore wire satisfies the dual snake identity. -/
theorem shoreEnd_snakeDual : (M.shoreEnd O hV hp i pL1).SnakeDual :=
  M.leftSide.shoreEnd_snakeDual O hV hp i pL1

/-- The evaluation of the shore wire is normalized. -/
theorem shoreEnd_evNorm (hi : O.sort i = true) : (M.shoreEnd O hV hp i pL1).EvNorm :=
  M.leftSide.shoreEnd_evNorm O hV hp i pL1 hi

/-- The wire module `D M` of `E_p` transported by the S-host (Lemma 15.16). -/
abbrev shoreModule (hi : O.sort i = true) :
    DaggerModule ((M.shoreEnd O hV hp i pL1).toFrobenius (M.shoreEnd_laws O hV hp i pL1 hi)) :=
  M.leftSide.shoreModule O hV hp i pDL pAR pL1 pLv hi

/-- **The descended probe** `P = Mᵛ ⊗_(E_p) (D M)` (Lemma 15.16): the range of the balancing projection. -/
abbrev shoreProbeObj (hi : O.sort i = true) : BimCat (cornerRefFrobenius hV) :=
  M.leftSide.shoreProbeObj O hV hp i pDL pAR pL1 pLv hi

/-- The splitting `P → Mᵛ ⊗ (D M)` of the balancing projection. -/
abbrev shoreProbeι (hi : O.sort i = true) :
    M.shoreProbeObj O hV hp i pDL pAR pL1 pLv hi ⟶
      (M.shoreEnd O hV hp i pL1).Md ⊗ ((M.shoreHost O hV hp i pDL pAR pL1 pLv hi).corner.DF.obj ⊗
        (M.shoreEnd O hV hp i pL1).M) :=
  M.leftSide.shoreProbeι O hV hp i pDL pAR pL1 pLv hi

/-- **The descended probe at the S-host** (Lemma 15.16). -/
abbrev shoreProbe (hi : O.sort i = true) :
    (M.shoreEnd O hV hp i pL1).FrobeniusProbe (M.shoreEnd_laws O hV hp i pL1 hi)
      (M.shoreEnd_snake O hV hp i pL1) :=
  M.leftSide.shoreProbe O hV hp i pDL pAR pL1 pLv hi

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
