module

public import SymPlGH.Evaluation.Odd.Structure.ShoreLeftSide

/-!
# The S-host at the support pair (Lemma 15.16)

Lemma 15.16 (`Z_R := G_L(D_L ⊗ A_R)`; the passage `c^S := (I ⊗ S)(R_L ⊗ I)` of `D_L` through `Z_R`; `F(Z_R)` is
the sum over the right positions `j` of the `E_(z^R_j)`, and the `p`-corner of `F(c^S)` is a passage of
`P_p := p calA` through `E_p`, the S-host).

On a joint old opening of the outer code family of `M : ShoreMatrices`, at a component passing the carriers
`V = L1`, `Vᵛ = Lv`, `A_L`, `A_R`, `D_L`, and at the right position `p` of the copied point of `O_R` at a
right slot: the left shore `M.leftSide` (`ShoreSide`, where `OuterOpening.position_herm`,
`OuterOpening.cornerPos_star`, `OuterOpening.cornerPos_idem` and `shostPasses_of` are proved).

* `ShoreMatrices.pos`, `posUnit`, `pos_host`, `pos_calA`: the right position, a self-adjoint central idempotent of the
  corner acting equally on both sides of the opened host `F(D_L ⊗ A_R)` and of `calA = F(D_L)`.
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

/-- **The right position** `p = z^R_j` of the copied point of `O_R` at the slot `i`. -/
abbrev pos : cornerAlg hV := M.leftSide.pos O hV i

/-- The position is central. -/
theorem pos_central : ∀ a, M.pos O hV i * a = a * M.pos O hV i := M.leftSide.pos_central O hV i

/-- The position is idempotent. -/
theorem pos_idem : M.pos O hV i * M.pos O hV i = M.pos O hV i := M.leftSide.pos_idem O hV i

/-- The position is self-adjoint. -/
theorem pos_star : star (M.pos O hV i) = M.pos O hV i := M.leftSide.pos_star O hV i

/-- The position as an endomorphism of the unit bimodule. -/
abbrev posUnit : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)) :=
  M.leftSide.posUnit O hV i

variable (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR)

/-- **The right position acts equally on both sides of the opened host** `F(D_L ⊗ A_R)`
(Lemma 15.16: `F(Z_R)` is the sum of the `E_(z^R_j)`; Lemma 15.16). -/
theorem pos_host :
    UnitCommutes (M.posUnit O hV i)
      (carrierData O.res (M.DL.tensor M.AR) hV hp (passesCarrier_tensor O.res hV hp _ _ pDL pAR)).letter :=
  M.leftSide.pos_host O hV hp i pDL pAR

/-- **The right position acts equally on both sides of `calA = F(D_L)`** (Lemma 15.16: `O_R` passes
`D_L` by the literal exchange). -/
theorem pos_calA :
    UnitCommutes (M.posUnit O hV i) (carrierData O.res M.DL hV hp pDL).letter :=
  M.leftSide.pos_calA O hV hp i pDL

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
