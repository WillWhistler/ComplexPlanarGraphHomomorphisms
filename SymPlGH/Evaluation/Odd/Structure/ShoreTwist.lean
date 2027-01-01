module

public import SymPlGH.Evaluation.Odd.Structure.ShoreHostDef
public import SymPlGH.Evaluation.Odd.Structure.ShoreRightSide
public import SymPlGH.Evaluation.Odd.Fine.OpenedTwist
public import SymPlGH.Evaluation.Odd.Structure.MixedFourCycle
public import SymPlGH.Evaluation.Odd.Fine.TwistPassageCut

/-!
# The crossing of the two shores at a component: the opened mixed exchange (Section 15)

Lemma 15.17 (the crossing `C_0 := e F(tau)` is an actual unitary with both unit flips, and `F(tau)` is a
morphism of the opening, `tau` being natural for the passages of the reference), Lemma 15.16 (`tau` is the
double fine compression of the four-cycle of the core, natural for the COPY of `D_L` and of `D_R`, with both
unit flips).

At the matrices `M` of the shores:

* `mixedExchange_eq`: the mixed exchange `τ` of the fine family is the transit `T` of the S-host compressed by the right
  fine incidence, `τ = (J_Rᴴ ⊗ 1) T (1 ⊗ J_R)` (`family_twist`, `doubleFineFourCycle_conj`);
* `mixed_hom`: hence `τ` is natural for the passages of the outer codes through `D_L ⊗ D_R`, a composite of the natural
  maps `J_R`, `T` and `J_R^*`;
* `shoreTwist`, `shoreTwistPassage`: at a component of a joint old opening of the outer code family, the opening `F(τ)`
  is a twist of the algebra `calD` of the mirror shore and the algebra `calA` of the left shore. These are the opened
  COPY letters of `D_R` and `D_L`, and the laws of `τ` are those of a native probe exchange (`copyTwistPassage`);
* `shoreCutTwistPassage`: for central splits of the two algebras onto the action of a central `e` commuting with both
  (the corners `e·calA` and `e·calD`), the cut of `F(τ)` is a twist of the cut algebras (`TwistPassage.cut_positions`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i i' : Fin (O.n + 2))
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pDR : CPass O.res V M.DR) (pAL : CPass O.res V M.AL)
  (pR1 : CPass O.res V M.R1) (pRv : CPass O.res V M.Rv)

/-- **The mixed exchange is the transit compressed by the right fine incidence** (Lemma 15.16):
`τ = (J_Rᴴ ⊗ 1) T (1 ⊗ J_R)`. -/
theorem mixedExchange_eq :
    (M.family.exchange false true).exchange =
      ((fineIncidence charts.left)ᴴ ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
        transitS charts.right charts.rightForm M.hadamard *
          ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ fineIncidence charts.left) := by
  rw [M.family_twist]
  exact doubleFineFourCycle_conj charts.right charts.rightForm charts.left charts.leftForm M.hadamard

/-- **The mixed exchange is natural for the outer codes** (Lemma 15.17): the composite of `1 ⊗ J_R`, the transit `T`
and `J_R^* ⊗ 1`. -/
theorem mixed_hom :
    Carrier.Hom (M.DL.tensor M.DR) (M.DR.tensor M.DL) (M.family.exchange false true).exchange := by
  rw [M.mixedExchange_eq]
  exact ((Carrier.Hom.id M.DL).kron M.fineR_hom).comp
    (M.transit_hom.comp (M.fineR_hom.adjoint.kron (Carrier.Hom.id M.DL)))

/-- **The opened mixed exchange of the two shores**: the opening `F(τ)` at the component of the mixed exchange `τ` of
the fine family, from `F(D_L) ⊗ F(D_R)` to `F(D_R) ⊗ F(D_L)`. -/
abbrev shoreTwist :
    FO O.res hV hp M.DL pDL ⊗ FO O.res hV hp M.DR pDR ⟶ FO O.res hV hp M.DR pDR ⊗ FO O.res hV hp M.DL pDL :=
  tensorOpened O.res hV hp M.mixed_hom pDL pDR (passesCarrier_tensor O.res hV hp _ _ pDL pDR) pDR pDL
    (passesCarrier_tensor O.res hV hp _ _ pDR pDL)

/-- **The opened mixed exchange twists the algebras `calD` and `calA` of the two shores** (Lemmas 15.16 and 15.17):
`F(τ)` is unitary, passes the product and the unit of `calD = F(D_R)`, and its adjoint those of `calA = F(D_L)`. -/
theorem shoreTwistPassage (hi : O.sort i = true) (hi' : O.sort i' = false) :
    TwistPassage (M.rightSide.shoreHost O hV hp i' pDR pAL pR1 pRv hi').cA
      (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA (M.shoreTwist O hV hp pDL pDR) :=
  copyTwistPassage O.res hV hp pDL pDR M.mixed_hom coordinateCopy_specialDaggerFrobenius
    (Carrier.hom_copy_of_carrierMagic M.DL M.DL_magic) (hom_onesCol M.DL M.DL_rowUnit)
    coordinateCopy_specialDaggerFrobenius (Carrier.hom_copy_of_carrierMagic M.DR M.DR_magic)
    (hom_onesCol M.DR M.DR_rowUnit) (M.family.exchange false true).iso (M.family.exchange false true).coiso
    (M.family.exchange false true).copyLeft (M.family.exchange false true).copyRight
    (M.family.exchange false true).units

/-- **The cut of the opened mixed exchange at a central `e`** (Lemma 15.17): for central splits
of `calA` and `calD` onto the action of an endomorphism `e` of the unit commuting with both, the cut of `F(τ)` is
a twist
of the cut algebras `e·calD` and `e·calA`. -/
theorem shoreCutTwistPassage (hi : O.sort i = true) (hi' : O.sort i' = false) {e : 𝟙_ _ ⟶ 𝟙_ _}
    (SA : CentralSplit (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA)
    (SD : CentralSplit (M.rightSide.shoreHost O hV hp i' pDR pAL pR1 pRv hi').cA)
    (heA : UnitCommutes e (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA.obj)
    (heD : UnitCommutes e (M.rightSide.shoreHost O hV hp i' pDR pAL pR1 pRv hi').cA.obj)
    (hA : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint SA.j ≫ SA.j =
      unitLeft e (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).cA.obj)
    (hD : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint SD.j ≫ SD.j =
      unitLeft e (M.rightSide.shoreHost O hV hp i' pDR pAL pR1 pRv hi').cA.obj) :
    TwistPassage SD.retract.alg SA.retract.alg (cutTwist SD SA (M.shoreTwist O hV hp pDL pDR)) :=
  (M.shoreTwistPassage O hV hp i i' pDL pAR pL1 pLv pDR pAL pR1 pRv hi hi').cut_positions heA heD hD hA

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
