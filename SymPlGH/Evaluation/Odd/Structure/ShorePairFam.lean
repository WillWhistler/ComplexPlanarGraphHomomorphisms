module

public import SymPlGH.Evaluation.Odd.Structure.ShorePairAt
public import SymPlGH.Evaluation.Odd.Chains.FamWords

/-!
# The inputs of the two shores at every cell of the support pair (Section 44; Lemma 15.16)

Section 44 (for every old position, on each shore, the full chain at that position is fixed), Lemma 15.16 (one
wire `W` is used, with the same seed and duality at both shores).

At the matrices `M : ShoreMatrices`, on a joint old opening, at a component passing the carriers of both shores:

* `ShoreMatrices.pairFam`: **the inputs at every cell** (Lemma 15.16): the packages and the squares of the left shore
  at
  the right position of every slot of sort `true` and of the mirror shore at the left position of every slot of sort
  `false`, the mirror shores read on `W = F(V_(L,1))` along the source identification, with the positions of the
  slots;
* `ShoreMatrices.pairFam_cell`: the inputs of its cell `c` are the inputs (Lemma 15.16) at the two slots of `c`
  (`ShoreMatrices.pairPre`), by definition.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pDR : CPass O.res V M.DR) (pAL : CPass O.res V M.AL) (pAR : CPass O.res V M.AR)
  (pL1 : CPass O.res V M.L1) (pLv : CPass O.res V M.Lv) (pR1 : CPass O.res V M.R1) (pRv : CPass O.res V M.Rv)

/-- **The inputs at every cell of the support pair** (Section 44, Lemma 15.16): the
packages and the squares of the left shore on `W = F(V_(L,1))` at the right position of every slot of sort `true`
and of the mirror shore on `W' = F(V_(R,-1))` at the left position of every slot of sort `false`, the mirror shores
read on `W` along the source identification `u = q^(-1/2) F(H) : W' → W`, with the left positions `z^L_l` and the
right positions `z^R_r` of the slots. -/
def pairFam : ReadWords.SupportPairFamPre (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) BimCat.allMaps where
  Wi := BimCat.wireDataOf (carrierData O.res M.L1 hV hp pL1).letter (M.shoreSeed O hV hp pL1)
    (M.shoreSeed_iso O hV hp pL1)
  cup_actual := BimCat.allMaps_mem _
  cap_actual := BimCat.allMaps_mem _
  seed_actual := BimCat.allMaps_mem _
  hL := M.outerFamily.slotCount O.sort false
  hR := M.outerFamily.slotCount O.sort true
  zL := M.leftPosS O hV
  zR := M.rightPosS O hV
  zL_idem := M.leftPosS_comp O hV
  zR_idem := M.rightPosS_comp O hV
  zL_sum := M.sum_leftPosS O hV
  zR_sum := M.sum_rightPosS O hV
  zL_actual _ := BimCat.allMaps_mem _
  zR_actual _ := BimCat.allMaps_mem _
  dim := BimCat.bimDimData
  left j := (M.shorePkgsL O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv pAL
      (M.outerFamily.sort_slotAt true j)).toShoreData
    (M.shoreSquaresL O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv pAL
      (M.outerFamily.sort_slotAt true j))
  right l := BimCat.shoreDataT (M.shorePkgsR O hV hp (M.outerFamily.slotAt O.sort false l) pDR pAL pR1 pRv pAR
      (M.outerFamily.sort_slotAt false l))
    (M.shoreSquaresR O hV hp (M.outerFamily.slotAt O.sort false l) pDR pAL pR1 pRv pAR
      (M.outerFamily.sort_slotAt false l))
    (M.srcWire O hV hp pR1 pL1) (M.srcWire_iso O hV hp pR1 pL1) (M.srcWire_coiso O hV hp pR1 pL1)
    (M.shoreSeedR_srcWire O hV hp pR1 pL1) (M.shoreSeed_iso O hV hp pL1)

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
