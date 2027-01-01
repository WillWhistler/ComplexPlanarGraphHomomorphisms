module

public import SymPlGH.Evaluation.Odd.Structure.ShorePairFam
public import SymPlGH.Decision.Compile.Bal.OddRefBound
public import SymPlGH.Decision.Compile.Bal.OrdinaryRealization

/-!
# The sizes of the detector data at a support pair (Section 44)

Section 44 (`dim K^+ = h_L^{h_L} h_R^{h_R} ≤ k`; at most `2q` lifts), Corollary 15.10 (the classes of the charts).

At the matrices `M : ShoreMatrices` of a support pair, on a joint old opening `O` of the two outer codes:

* `pairFam_hR_add_hL`: the shores of the family of Section 15 (`pairFam`) are the slots of the opening, as many as the
  classes of the two outer codes;
* `card_outerFamily_X_le`: every outer code has at most `q` classes (Corollary 15.10: the classes of the charts number
  `q / |S|` and `q / |T|`);
* `card_famShores_le`: there are at most `2Q` shores, hence lifts, when both codes have at most `Q` classes (Section
  44);
* `cornerRefFrobenius_k_le_oddTableK`: the reference of the corner `V` has dimension at most `Q^{2Q}` (Section
44)Section
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted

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

/-- **The shores of the family of Section 15 are the slots of the opening**, as many as the classes of the two outer
codes. -/
theorem pairFam_hR_add_hL :
    (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR + (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL =
      Fintype.card (M.outerFamily.X true) + Fintype.card (M.outerFamily.X false) :=
  congrArg₂ (· + ·) (O.full true) (O.full false)

/-- **Every outer code has at most `q` classes** (Corollary 15.10: the classes of the charts number `q / |S|` and
`q / |T|`). -/
theorem card_outerFamily_X_le (b : Bool) : Fintype.card (M.outerFamily.X b) ≤ q := by
  cases b
  · show Fintype.card (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) ≤ q
    rw [Fintype.card_fin, Fintype.card_fin]
    exact Nat.div_le_self _ _
  · show Fintype.card (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) ≤ q
    rw [Fintype.card_fin, Fintype.card_fin]
    exact Nat.div_le_self _ _

/-- **At most `2Q` shores** (Section 44) when both outer codes have at most `Q` classes: the lifts of the detector
data are indexed by the shores. -/
theorem card_famShores_le {Q : ℕ} (hX : ∀ b, Fintype.card (M.outerFamily.X b) ≤ Q) :
    Fintype.card (Lex (Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR ⊕
      Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL)) ≤ 2 * Q := by
  have h := M.pairFam_hR_add_hL O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv
  have h1 := hX true
  have h2 := hX false
  simp only [Fintype.card_lex, Fintype.card_sum, Fintype.card_fin]
  omega

/-- **The reference of the corner has dimension at most `Q^{2Q}`** (Section 44: `dim K^+ = h_L^{h_L} h_R^{h_R} ≤ k`)
when both outer codes have at most `Q` classes. -/
theorem cornerRefFrobenius_k_le_oddTableK {Q : ℕ} (hX : ∀ b, Fintype.card (M.outerFamily.X b) ≤ Q) :
    (cornerRefFrobenius hV).k ≤ Decision.Compile.Bal.oddTableK Q :=
  (Decision.Compile.Bal.cornerRefFrobenius_k_le (matrixRefFrobenius O.res.refAlg) hV).trans
    (O.refFrobenius_k_le_oddTableK (matrixRefFrobenius O.refAlg) hX)

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
