module

public import SymPlGH.Evaluation.Odd.Structure.ShoreActions
public import SymPlGH.Evaluation.Odd.Structure.ShoreSideSquares

/-!
# The squares of the left shore at a support pair (Lemma 15.17)

Lemma 15.17: for every right position `k`, `z^R_k P = P z^R_k`; and `l := z^L_i` commutes with `N`
and acts centrally on `calA`.

At the matrices `M : ShoreMatrices` of the left shore and the right position `p` of a right slot, the instance
`M.leftSide` of `ShoreSideSquares`:

* `ShoreMatrices.leftPos`: the own positions `z^L_l` of the copied point of `O_L`; they act equally on
  both sides of `calA = F(D_L)` and of `N = F(A_L)` (`leftPos_calA`, `leftPos_N`): `O_L` passes its
  copied point through `D_L` and `A_L` literally (Theorem 15.11, Lemma 15.16); the same at the left slots
  (`leftPosS_calA`, `leftPosS_N`);
* `ShoreMatrices.shorePkgs`: the packages of the left shore with the own positions `z^L_l`, `l < h_L`,
  and the opposite positions `z^R_r`, `r < h_R`, of the slots;
* `shoreRetract`, `shoreRetract_split`: a retraction of the unit of `N`;
* `shore_splitDual`: the split dual of the wire (Lemma 15.17, `W^v = M^v ⊗_A pN`), with the scalar
  `a^(1/2)`;
* `ShoreMatrices.HΓ`: the statement of the left square of the compressed action of `N` with the twist
  `b` (Step 6), the field `hΓ`;
* `ShoreMatrices.shoreSquares`: **the squares of the left shore**, from `HΓ` and `OppFixed`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker Classical

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

variable (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL)

/-- **The own positions of the left shore**: the positions `z^L_l` of the copied point of `O_L`. -/
abbrev leftPos (l : Fin (O.n + 2)) : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)) :=
  O.unitPos hV M.flipsL l

/-- **The own positions act equally on both sides of `calA = F(D_L)`** (Lemma 15.17). -/
theorem leftPos_calA (l : Fin (O.n + 2)) :
    UnitCommutes (M.leftPos O hV l) (carrierData O.res M.DL hV hp pDL).letter :=
  M.leftSide.otherPos_calA O hV hp pDL l

/-- **The own positions commute with `N = F(A_L)`** (Lemma 15.17). -/
theorem leftPos_N (l : Fin (O.n + 2)) :
    UnitCommutes (M.leftPos O hV l) (M.shoreN O hV hp pAL).obj :=
  M.leftSide.otherPos_N O hV hp pAL l

/-- **The left positions act equally on both sides of `calA = F(D_L)`** (Lemma 15.17). -/
theorem leftPosS_calA (l : Fin (M.outerFamily.slotCount O.sort false)) :
    UnitCommutes (M.leftPosS O hV l) (carrierData O.res M.DL hV hp pDL).letter :=
  M.leftPos_calA O hV hp pDL _

/-- **A retraction of the unit of `N`**: `|η|⁻² η^*`. -/
abbrev shoreRetract : (M.shoreN O hV hp pAL).obj ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)) :=
  M.leftSide.shoreRetract O hV hp pAL

include M in
/-- The all-ones column is nonzero. -/
theorem onesCol_ne_zero : onesCol (Fin q) ≠ 0 :=
  M.leftSide.onesCol_ne_zero

include M in
/-- The unit of the shore algebra followed by its retraction is the identity. -/
theorem shoreRetract_split :
    (M.shoreN O hV hp pAL).unit ≫ M.shoreRetract O hV hp pAL = 𝟙 _ :=
  M.leftSide.shoreRetract_split O hV hp pAL

/-- **The packages of the left shore** with the own positions `z^L_l`, `l < h_L`, and the opposite
positions `z^R_r`, `r < h_R`, of the slots. -/
abbrev shorePkgs (hi : O.sort i = true) (hcpi : M.HcPi O hV hp i pDL pAR pL1 pLv pAL hi) :
    BimCat.ShorePackages (M.pos O hV i) (M.pos_central O hV i) (carrierData O.res M.L1 hV hp pL1).letter
      (M.pos_idem O hV i) (M.pos_star O hV i) (chartUnitScale (Fin q) pair.rightSupport)
      (M.shoreSeed O hV hp pL1) BimCat.bimDimData (M.leftPosS O hV) (M.rightPosS O hV) :=
  M.leftSide.shorePkgs O hV hp i pDL pAR pL1 pLv pAL hi hcpi

include M in
/-- Scalar identity for the split dual of the shore. -/
theorem splitDual_scalar :
    (chartUnitScale (Fin q) pair.rightSupport)⁻¹ * star (chartUnitScale (Fin q) pair.rightSupport)⁻¹ *
        (chartUnitScale (Fin q) pair.rightSupport * star (chartUnitScale (Fin q) pair.rightSupport) * q *
          (classCountR (pair := pair))⁻¹ * q) =
      star (chartUnitScale (Fin q) pair.rightSupport) * chartUnitScale (Fin q) pair.rightSupport * q :=
  M.leftSide.splitDual_scalar

/-- The dimension count for the split dual of the shore. -/
theorem splitDual_dim (hi : O.sort i = true) :
    (q : ℂ) * ((carrierData O.res M.L1 hV hp pL1).letter.bim.left (M.pos O hV i)).trace =
      star (chartUnitScale (Fin q) pair.rightSupport) * chartUnitScale (Fin q) pair.rightSupport * q *
        (cornerRefFrobenius hV).k :=
  M.leftSide.splitDual_dim O hV hp i pL1 hi

/-- **The split dual of the wire at the left shore** (Lemma 15.17, `W^v = M^v ⊗_A pN`), with the scalar
`a^(1/2)` (the fields `ιd`, `ιd_iso`, `hc₁`, `hc₂` of the shore squares). -/
theorem shore_splitDual (hi : O.sort i = true) (hcpi : M.HcPi O hV hp i pDL pAR pL1 pLv pAL hi) :
    ∃ ιd : BimCat.dualObj (carrierData O.res M.L1 hV hp pL1).letter ⟶
        (M.shorePkgs O hV hp i pDL pAR pL1 pLv pAL hi hcpi).A.Md ⊗
          (M.shorePkgs O hV hp i pDL pAR pL1 pLv pAL hi hcpi).N.obj, ιd ≫ BimCat.adj ιd = 𝟙 _ ∧
      (BimCat.wireDataOf (carrierData O.res M.L1 hV hp pL1).letter (M.shoreSeed O hV hp pL1)
          (M.shorePkgs O hV hp i pDL pAR pL1 pLv pAL hi hcpi).hseed).cup ≫
          (ιd ▷ (carrierData O.res M.L1 hV hp pL1).letter) =
        (star (chartUnitScale (Fin q) pair.rightSupport) •
          splitCup ((M.shorePkgs O hV hp i pDL pAR pL1 pLv pAL hi hcpi).N.unit ≫
            BimCat.adj (M.shorePkgs O hV hp i pDL pAR pL1 pLv pAL hi hcpi).N.mul)
            (BimCat.adj (M.shorePkgs O hV hp i pDL pAR pL1 pLv pAL hi hcpi).A.ev)) ≫
          (((M.shorePkgs O hV hp i pDL pAR pL1 pLv pAL hi hcpi).A.Md ⊗
            (M.shorePkgs O hV hp i pDL pAR pL1 pLv pAL hi hcpi).N.obj) ◁
            BimCat.adj (M.shorePkgs O hV hp i pDL pAR pL1 pLv pAL hi hcpi).wireSplit) ∧
      (star (chartUnitScale (Fin q) pair.rightSupport) •
          splitCup ((M.shorePkgs O hV hp i pDL pAR pL1 pLv pAL hi hcpi).N.unit ≫
            BimCat.adj (M.shorePkgs O hV hp i pDL pAR pL1 pLv pAL hi hcpi).N.mul)
            (BimCat.adj (M.shorePkgs O hV hp i pDL pAR pL1 pLv pAL hi hcpi).A.ev)) ≫
          (BimCat.adj ιd ▷ ((M.shorePkgs O hV hp i pDL pAR pL1 pLv pAL hi hcpi).N.obj ⊗
            (M.shorePkgs O hV hp i pDL pAR pL1 pLv pAL hi hcpi).A.M)) =
        (BimCat.wireDataOf (carrierData O.res M.L1 hV hp pL1).letter (M.shoreSeed O hV hp pL1)
          (M.shorePkgs O hV hp i pDL pAR pL1 pLv pAL hi hcpi).hseed).cup ≫
          (BimCat.dualObj (carrierData O.res M.L1 hV hp pL1).letter ◁
            (M.shorePkgs O hV hp i pDL pAR pL1 pLv pAL hi hcpi).wireSplit) :=
  M.leftSide.shore_splitDual O hV hp i pDL pAR pL1 pLv pAL hi hcpi

/-- **The statement of the left square of the compressed action** (Lemma 15.17, the field `hΓ` of the
shore squares): the corner passage satisfies the left square of the compressed left action
`Γ(n ⊗ m) = p n m` of `N` on `M = pW` with the twist `b` of the right-action passage. -/
def HΓ (hi : O.sort i = true) (hcpi : M.HcPi O hV hp i pDL pAR pL1 pLv pAL hi) : Prop :=
  M.leftSide.HΓ O hV hp i pDL pAR pL1 pLv pAL hi hcpi

/-- **The squares of the left shore** (Lemma 15.17) at the right position `p`
of a right slot, from the left square `HΓ` and the fixed curries `OppFixed` of the right positions. -/
def shoreSquares (hi : O.sort i = true) (hcpi : M.HcPi O hV hp i pDL pAR pL1 pLv pAL hi)
    (hΓ : M.HΓ O hV hp i pDL pAR pL1 pLv pAL hi hcpi) (hopp : M.OppFixed O hV hp i pDL pAR pL1 pLv hi) :
    BimCat.ShoreSquares (M.shorePkgs O hV hp i pDL pAR pL1 pLv pAL hi hcpi) :=
  M.leftSide.shoreSquares O hV hp i pDL pAR pL1 pLv pAL hi hcpi hΓ hopp

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
