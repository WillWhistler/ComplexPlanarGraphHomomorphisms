module

public import SymPlGH.Evaluation.Odd.Structure.ShoreHostDef
public import SymPlGH.Evaluation.Odd.Structure.CornerCarrier
public import SymPlGH.Evaluation.Odd.Chains.HostStatePass
public import SymPlGH.Evaluation.Odd.Fine.SHostCornerKeep
public import SymPlGH.Evaluation.Odd.Fine.CornerActNatural
public import SymPlGH.Evaluation.Odd.Fine.ShoreHostSeedCurry

/-!
# The S-host fixes the seed line (Lemma 15.16)

Lemma 15.16 (the S-host fixes the seed line of the corner: the normalised seed `p v : pK → pWp` lies in the corner
as `I ⊗ U w / |U w|`, and the corner of `E_p` over it is `pK ⊗ End(U Y)`, on which `c_p` is `I ⊗ U ĉ U^*`; `c` fixes
`w`, so `ĉ` fixes `|w⟩⟨w|` and `c_p` fixes the seed line).

At the matrices `M : ShoreMatrices` of the left shore, with the seed `w = U w₀ / |U w₀|` of `V` (the matrix facts
`seed_masked`, …, `seedHost_keep` are in `ShoreLeftSide`), the left shore `M.leftSide` of the constructions over a
side (`ShoreSide`):

* `ShoreMatrices.seedHostState`, `shostPassage_seedHost`, `shoreHost_passes_seedHost`: the opened S-host passes the
  opened seed host vector literally;
* `ShoreMatrices.seedState_host`: the host map sends `|v⟩⟨v|` to `a^(1/2)` times the cut seed host vector;
* `ShoreMatrices.shore_fixed`: **the S-host fixes the seed state** `|v⟩⟨v|` of the cut seed
  `v = σ ι^*`: the field `fixed` of the shore packages.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker ComplexOrder

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

variable (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv)

/-- **The opened seed host vector**: `U F(t)` in `F(D_L ⊗ A_R)`. -/
abbrev seedHostState : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶
    (carrierData O.res (M.DL.tensor M.AR) hV hp (passesCarrier_tensor O.res hV hp _ _ pDL pAR)).letter :=
  M.leftSide.seedHostState O hV hp pDL pAR

/-- **The opened S-host passes the opened seed host vector literally** (from the other side). -/
theorem shostPassage_seedHost :
    (ρ_ (carrierData O.res M.DL hV hp pDL).letter).inv ≫
      ((carrierData O.res M.DL hV hp pDL).letter ◁ M.seedHostState O hV hp pDL pAR) ≫
      (shostPassage M.RL_hom M.fourCycle_hom M.shostLaws (M.hostPasses O hV hp pDL pAR)).map =
    (λ_ (carrierData O.res M.DL hV hp pDL).letter).inv ≫
      (M.seedHostState O hV hp pDL pAR ▷ (carrierData O.res M.DL hV hp pDL).letter) :=
  M.leftSide.shostPassage_seedHost O hV hp pDL pAR

/-- **The passage of the S-host passes the opened seed host vector literally.** -/
theorem shoreHost_passes_seedHost (hi : O.sort i = true) :
    PassesState (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).c (M.seedHostState O hV hp pDL pAR) :=
  Passage.passesState_reverse _ (M.shostPassage_seedHost O hV hp pDL pAR)

/-- The cut seed `v = σ ι^*` of the cut wire `M = pW`. -/
abbrev cutSeed : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ (M.shoreEnd O hV hp i pL1).M :=
  O.wireSeed M.L1 hV hp pL1 M.w_literal ≫
    BimCat.adj (BimCat.cutι (M.pos O hV i) (M.pos_central O hV i) (carrierData O.res M.L1 hV hp pL1).letter
      (M.pos_idem O hV i) (M.pos_star O hV i))


/-- **The host image of the seed state** (Lemma 15.16): the host map sends `|v⟩⟨v|` to `a^(1/2)` times
the opened seed host vector cut by `p` on both sides. -/
theorem seedState_host (hi : O.sort i = true) :
    (M.shoreEnd O hV hp i pL1).seedState (M.cutSeed O hV hp i pL1) ≫
        (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).s =
      chartUnitScale (Fin q) pair.rightSupport • (M.seedHostState O hV hp pDL pAR ≫
        unitLeft (M.posUnit O hV i)
          (carrierData O.res (M.DL.tensor M.AR) hV hp (passesCarrier_tensor O.res hV hp _ _ pDL pAR)).letter ≫
        unitRight (M.posUnit O hV i)
          (carrierData O.res (M.DL.tensor M.AR) hV hp (passesCarrier_tensor O.res hV hp _ _ pDL pAR)).letter) :=
  M.leftSide.seedState_host O hV hp i pDL pAR pL1 pLv hi

/-- **The S-host fixes the seed line** (Lemma 15.16): the field `fixed` of the shore
packages at the left shore. -/
theorem shore_fixed (hi : O.sort i = true) :
    EndAlgebra.FixesState (M.shoreProbe O hV hp i pDL pAR pL1 pLv hi).c
      ((M.shoreEnd O hV hp i pL1).seedState (M.cutSeed O hV hp i pL1)) :=
  M.leftSide.shore_fixed O hV hp i pDL pAR pL1 pLv hi

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
