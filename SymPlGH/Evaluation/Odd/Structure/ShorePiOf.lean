module

public import SymPlGH.Evaluation.Odd.Structure.ShoreLeftSquare

/-!
# The projection onto `A` at the left shore is the projection onto the left action of `p calA`
(Lemma 15.16)

`A := pNp = p calA` and `M := pW` is an invertible `A`-`N` bimodule; `M ⊗_N -` is `p(W ⊗_N -)`, with
`W ⊗_N -` an autoequivalence of left `N`-modules and `X ↦ pX` an equivalence from left `N`-modules to left
`A`-modules; the host passage maps `D ⊗ A` onto `A ⊗ D` by the opened `R_L`, `A` sitting in `E_p` as the left action
of the opened fine algebra (Lemma 15.16).

On the cut wire `M = pW` with the cut right action `r` of `N = F(A_L)`, the bent right inner product
`Θ(x ⊗ ξ ⊗ m) = x ⟨ξ, m⟩_N` is the left action of `p calA` through its inner product (`shore_morita`):
`x ⟨ξ, m⟩_N = |c|⁻² _A⟨x, ξ⟩ m`, `_A⟨x, ξ⟩ = j_A^*(x ⊗ ξ)` for the curry `j_A` of the corner action. This is the
imprimitivity identity of the uncut wire (`Fine.wire_imprimitivity`, `shore_wireImprimitivity`) cut by `p`; the monoidal
lemmas below are in `ShoreSideCorner`, and the statements here are the instances at the left shore (`M.leftCorner`):

* `cut_rInner`, `jcurry_cut`: the right inner product of `M` is the one of `W` through `ῑ ⊗ ι`;
* `jA_cut`: `j_A` read through `ι ⊗ ῑ` is the corner followed by the curry of the left action on `W`
  (`curry_corner_tensor`, `curry_whiskerRight`);
* `cut_theta`, `cut_cornerAct`, `whisker_tensor_cut`: both sides of the identity, read through `(ι ⊗ ῑ) ⊗ ι`;
* `corner_lands`: the left inner product of `M` lands in `pNp`, on which `F(J_L)^* F(J_L)` is the identity;
* `morita_cut`: the Morita identity on a cut wire, from these.

Consequences:

* `piOf_of_morita`, `shore_piOf_eq`: **the projection `π` of the right-action data is a multiple of
  `j_A^* j_A`**;
* `commutes_of_hostSquare`, `shore_hcpi`: **the field `hcpi` of the shore packages** (Step 6): the S-host
  carries `j_A` past the probe by the unitary `R_E` (`cornerCurry_host`), so it commutes with `j_A^* j_A`.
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
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL)

/-- **The right inner product of the wire** `⟨ξ, w⟩_N`: the adjoint curry of the right action of `N` against
the genuine evaluation of `W`. -/
abbrev wireRInner : BimCat.dualObj (carrierData O.res M.L1 hV hp pL1).letter ⊗
      (carrierData O.res M.L1 hV hp pL1).letter ⟶ (M.shoreN O hV hp pAL).obj :=
  M.leftSide.wireRInner O hV hp pL1 pAL

/-- **The curry of the left action of `N` on the wire** against the genuine coevaluation of `W`; its adjoint is
the left inner product `_N⟨x, ξ⟩`. -/
abbrev wireLCurry : (M.shoreN O hV hp pAL).obj ⟶
    (carrierData O.res M.L1 hV hp pL1).letter ⊗ BimCat.dualObj (carrierData O.res M.L1 hV hp pL1).letter :=
  M.leftSide.wireLCurry O hV hp pL1 pAL

include pLv in
/-- **The wire of the left shore is an imprimitivity bimodule** (Lemma 15.16):
`x ⟨ξ, w⟩_N = _N⟨x, ξ⟩ w` on `W = F(V_(L,1))`, `N = F(A_L)`. -/
theorem shore_wireImprimitivity :
    (α_ _ _ _).hom ≫ ((carrierData O.res M.L1 hV hp pL1).letter ◁ M.wireRInner O hV hp pL1 pAL) ≫
        M.shoreRW O hV hp pL1 pAL =
      (BimCat.adj (M.wireLCurry O hV hp pL1 pAL) ▷ (carrierData O.res M.L1 hV hp pL1).letter) ≫
        M.shoreLamW O hV hp pL1 pAL :=
  M.leftSide.shore_wireImprimitivity O hV hp pL1 pLv pAL

/-- The cut of the dual wire is supported on the right action of `p`: `ῑ r(p) = ῑ`. -/
theorem conjWire_supp :
    BimCat.conjHom (M.wireι O hV hp i pL1) ≫
        unitRight (M.posUnit O hV i) (BimCat.dualObj (carrierData O.res M.L1 hV hp pL1).letter) =
      BimCat.conjHom (M.wireι O hV hp i pL1) :=
  M.leftSide.conjWire_supp O hV hp i pL1

include pLv in
/-- **The Morita identity at the left shore** (Lemma 15.16): on `M = pW`,
`x ⟨ξ, m⟩_N = |c|⁻² _A⟨x, ξ⟩ m`, `_A⟨x, ξ⟩ = j_A^*(x ⊗ ξ)` for the curry `j_A` of the corner action of `p calA`. -/
theorem shore_morita (hi : O.sort i = true) :
    (α_ _ _ _).hom ≫ ((M.shoreEnd O hV hp i pL1).M ◁ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
        (EndAlgebra.jcurry (M.shoreEnd O hV hp i pL1) (M.shoreCutAct O hV hp i pL1 pAL))) ≫
        M.shoreCutAct O hV hp i pL1 pAL =
      (chartUnitScale (Fin q) pair.rightSupport * star (chartUnitScale (Fin q) pair.rightSupport))⁻¹ •
        (((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (M.cornerCurry O hV hp i pDL pL1 pAL) ▷
          (M.shoreEnd O hV hp i pL1).M) ≫ M.cornerLam O hV hp i pDL pL1 pAL) :=
  M.leftCorner.shore_morita O hV hp i pDL pL1 pLv pAL hi

include pLv in
/-- **The projection onto `A` is a multiple of the range projection of `j_A`** (Lemma 15.16):
`π = c_R |c|⁻² j_A^* j_A`. -/
theorem shore_piOf_eq (hi : O.sort i = true) :
    EndAlgebra.piOf (M.shoreEnd O hV hp i pL1) (M.shoreCutAct O hV hp i pL1 pAL)
        (EndAlgebra.phiOf (M.shoreEnd O hV hp i pL1) (M.shoreCutAct O hV hp i pL1 pAL) (shoreCR (pair := pair))) =
      (shoreCR (pair := pair) * (chartUnitScale (Fin q) pair.rightSupport *
          star (chartUnitScale (Fin q) pair.rightSupport))⁻¹) •
        ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (M.cornerCurry O hV hp i pDL pL1 pAL) ≫
          M.cornerCurry O hV hp i pDL pL1 pAL) :=
  M.leftCorner.shore_piOf_eq O hV hp i pDL pL1 pLv pAL hi

include pLv in
/-- **The S-host commutes with the projection onto `A`** (Lemma 15.16: the host passage maps
`D ⊗ A` onto `A ⊗ D` by the opened `R_L`): the field `hcpi` of the shore packages. -/
theorem shore_hcpi (hi : O.sort i = true) : M.HcPi O hV hp i pDL pAR pL1 pLv pAL hi :=
  M.leftCorner.shore_hcpi O hV hp i pDL pAR pL1 pLv pAL hi

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
