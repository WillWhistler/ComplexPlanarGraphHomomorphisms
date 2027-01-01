module

public import SymPlGH.Evaluation.Odd.Structure.ShorePairFamLifts
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The total-zero lifts at every shore included in the squares of the probes (Lemma 15.16)

Lemma 15.16 (the lift of `P_B B` is the range of the projection that `P_B` induces on the corresponding word in
`P`; for the total-zero pairs the word is the square `P P`).

* `ShoreMatrices.famLiftSqIncl`: **the inclusion of the total-zero lift at a shore into the square `P ⊗ (P ⊗ 𝟙)` of
  the probe**: the inclusion of the lift, whose word has length two; an actual isometry (`famLiftSqIncl_iso`,
  `famLiftSqIncl_actual`), equal to the inclusion of the lift carried along the length (`famLiftSqIncl_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.ReadWords
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.TwoSorted

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (d : FineCodeData M.X charts.right charts.left)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pDR : CPass O.res V M.DR) (pAL : CPass O.res V M.AL) (pAR : CPass O.res V M.AR)
  (pL1 : CPass O.res V M.L1) (pLv : CPass O.res V M.Lv) (pR1 : CPass O.res V M.R1) (pRv : CPass O.res V M.Rv)

open scoped Record.Notation.Fm

variable {L₀ : Type} {read₀ : L₀ → BimCat (cornerRefFrobenius hV)}
  (act₀ : ActualClass (dagger read₀ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))))
  (rl : ∀ a, RangeLetterData act₀ ((M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.read a))
  (cup_actual : (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.liftWire.cup ∈
    ((M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.rangeAct act₀ rl).actual)
  (cap_actual : (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.liftWire.cap ∈
    ((M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.rangeAct act₀ rl).actual)
  (seed_actual : (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.liftWire.seed ∈
    ((M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.rangeAct act₀ rl).actual)
  (zL_actual : ∀ i, (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.hmU
    ((M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).zL i) ∈
      ((M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.rangeAct act₀ rl).actual)
  (zR_actual : ∀ j, (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.hmU
    ((M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).zR j) ∈
      ((M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.rangeAct act₀ rl).actual)
  (ha : ∀ k, (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.ShoreActual k
    ((M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.rangeAct act₀ rl))
  (h₀ : ActualFiniteRays act₀)
  (c₀ : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))

set_option hygiene false in
local notation "LiftF" => M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv act₀ rl cup_actual cap_actual seed_actual
  zL_actual zR_actual ha h₀ c₀ hb

set_option hygiene false in
local notation "SidesF" => famExtSides (Fm) act₀ rl cup_actual cap_actual seed_actual zL_actual zR_actual ha h₀ c₀

variable (hb : ∀ k, (M.famCoords d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv act₀ rl cup_actual cap_actual
  seed_actual zL_actual zR_actual ha h₀ c₀ k).bank (M.famPDD d k.isLeft))

/-- **The inclusion of the total-zero lift at a shore into the square of the probe** (Lemma 15.16): the inclusion of the
lift, whose word `P ⊗ (P ⊗ 𝟙)` has length two. -/
def famLiftSqIncl (k : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    ((LiftF) k).range ⟶ ((SidesF) k).probe.obj ⊗ (((SidesF) k).probe.obj ⊗ 𝟙_ _) :=
  ((LiftF) k).incl

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
