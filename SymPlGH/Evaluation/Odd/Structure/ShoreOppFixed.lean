module

public import SymPlGH.Evaluation.Odd.Structure.ShoreSideOpp
public import SymPlGH.Evaluation.Odd.Structure.ShoreActions

/-!
# The S-host fixes the curries of the right positions (Lemma 15.16)

Lemma 15.16 (for a right position `k`, with `s := z^R_k` and `u_s` in `E_p` the curry of the right multiplication
by `s` on `M`, `c_p` fixes `u_s`; the right multiplication by a position on `M = zW` is read by merging that slot, and
in
the first chart the multiplier is fixed by the host, using the unit on the fine factor).

At the matrices `M : ShoreMatrices` of the left shore and a slot `i` of sort `true`, the instance `M.leftSide` of
the readers of `ShoreSideOpp`:

* `ShoreMatrices.leftOpp`: the readers of the right positions, the class indicators `1_J` with the cup reading of
  `refReader_cup` and the four-cycle passing them (`fourCycleS_classCol`);
* `ShoreMatrices.oppCable`, `oppCable_hom`, `oppCable_keep`, `oppCable_passes`: the opposite cable of the left
  shore;
* `ShoreMatrices.DL_L1_refBlock`: the reader of `D_L ⊗ V` at the reference point is `1 ⊗` the reader
  of `V` (`O_R` passes `D_L` by the literal exchange);
* `ShoreMatrices.oppState`: the state `U F(η) Φ⁻¹ (r(w) ▷ F(Vᵛ)) Φ F(G_L)^*` of `F(D_L ⊗ A_R)`, the
  middle action of `w` at the opened cup read through the chart;
* `ShoreMatrices.shostPassage_oppState`: at a right slot the opened S-host passes the state of the
  right position literally (from the other side);
* `ShoreMatrices.oppCurry_host`: the host map sends the curry of `r_M(w)` to `c` times the state of
  `w` cut by `p` on the left;
* `ShoreMatrices.posUnit_eq_zero`: the right position vanishes at a slot of sort `false`;
* `ShoreMatrices.oppFixed_slot`: the S-host fixes the curry of `r_M(z^R_k)` at every right slot;
* `ShoreMatrices.shore_oppFixed`: **the field `opp_fixed` of the shore packages**, `OppFixed`.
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

/-- **The readers of the right positions at the left shore** (Theorem 15.11, Lemma 15.16): the class
indicators `1_J`, read at the cup through `G_L` with `c = q^(-1/2) h_R^(1/2)` and passed by the four-cycle. -/
def leftOpp : M.leftSide.Opp where
  k J := charts.right.classCol J
  c := hadamardClassScale (Fin q) *
    (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)))⁻¹
  reader_cup J := by
    have hw : charts.right.classHost J = Matrix.of fun (ly : pair.rightSupport × Fin q) (_ : Unit) =>
        onesCol pair.rightSupport ly.1 () * charts.right.classCol J ly.2 () := by
      ext ly u
      simp [onesCol]
    have h := M.refReader_cup J
    rw [hw] at h
    exact h
  sm_passes J := M.fourCycleS_classCol J

/-- **The opposite cable**: the S-host read on `End(V) = V ⊗ Vᵛ` through the chart,
`(G_L ⊗ 1) (I ⊗ S)(R_L ⊗ I) (1 ⊗ G_L^*)`, a natural passage of `D_L` through `V ⊗ Vᵛ`. -/
abbrev oppCable : Matrix ((Fin q × Fin q) × pair.rightSupport) (pair.rightSupport × (Fin q × Fin q)) ℂ :=
  M.leftSide.oppCable

/-- The opposite cable is a carrier map. -/
theorem oppCable_hom :
    Carrier.Hom (M.DL.tensor (M.L1.tensor M.Lv)) ((M.L1.tensor M.Lv).tensor M.DL) M.oppCable :=
  M.leftSide.oppCable_hom

/-- **The S-host keeps the chart**: the matrix identity of `shostPassage_keep` for `t = G_L^*` and the
opposite cable (`G_L^* G_L = 1`). -/
theorem oppCable_keep :
    Carrier.assocMat pair.rightSupport (Fin q) pair.rightSupport *
        ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ fourCycleS charts.right charts.rightForm M.hadamard) *
        (Carrier.assocMat pair.rightSupport pair.rightSupport (Fin q))ᴴ *
        ((M.family.exchange false false).exchange ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        Carrier.assocMat pair.rightSupport pair.rightSupport (Fin q) *
        ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ
          (outerChartL (core D.presentation) (fineIncidence charts.right))ᴴ) =
      ((outerChartL (core D.presentation) (fineIncidence charts.right))ᴴ ⊗ₖ
        (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * M.oppCable :=
  M.leftSide.oppCable_keep

/-- **The opposite cable passes the curry of every reader at the cup** (Lemma 15.16: in the first
chart the multiplier is fixed by the host, using the unit on the fine factor). -/
theorem oppCable_passes (J : Fin (Fintype.card (Fin q) / pair.rightSupport.card)) :
    M.oppCable * (((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ
        (((passageBlock (M.L1.pass true) charts.right.referenceClass J)ᴴ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
          (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ))) *
        (Carrier.rightUnitorMat pair.rightSupport)ᴴ) =
      ((((passageBlock (M.L1.pass true) charts.right.referenceClass J)ᴴ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
          (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ)) ⊗ₖ
          (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * (Carrier.leftUnitorMat pair.rightSupport)ᴴ :=
  M.leftSide.oppCable_passes M.leftOpp J

variable (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv)

/-- **The opposite state of `w`**: the middle action of `w` on `F(V) ⊗ F(Vᵛ) ≅ F(V ⊗ Vᵛ)` at the opened
cup, read through the chart into `F(D_L ⊗ A_R)`. -/
abbrev oppState (w : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))) :
    𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶
      (carrierData O.res (M.DL.tensor M.AR) hV hp (passesCarrier_tensor O.res hV hp _ _ pDL pAR)).letter :=
  M.leftSide.oppState O hV hp pDL pAR pL1 pLv w

/-- **The opened S-host passes the opposite state of a right position literally** (Lemma 15.16), from the other side:
the chart carries the S-host to the opposite cable, which passes
the curry at the cup of every reader of the right position. -/
theorem shostPassage_oppState (j : Fin ((outerCodeFamily _ _ M.hL M.hR).slotCount O.sort true)) :
    (ρ_ (carrierData O.res M.DL hV hp pDL).letter).inv ≫
      ((carrierData O.res M.DL hV hp pDL).letter ◁
        M.oppState O hV hp pDL pAR pL1 pLv
          (M.posUnit O hV ((outerCodeFamily _ _ M.hL M.hR).slotAt O.sort true j))) ≫
      (shostPassage M.RL_hom M.fourCycle_hom M.shostLaws (M.hostPasses O hV hp pDL pAR)).map =
    (λ_ (carrierData O.res M.DL hV hp pDL).letter).inv ≫
      (M.oppState O hV hp pDL pAR pL1 pLv
          (M.posUnit O hV ((outerCodeFamily _ _ M.hL M.hR).slotAt O.sort true j)) ▷
        (carrierData O.res M.DL hV hp pDL).letter) :=
  M.leftSide.shostPassage_oppState O hV hp pDL pAR pL1 pLv M.leftOpp j

/-- **The host image of the curry of a right multiplication** (Lemma 15.16): the host map sends the
curry of `r_M(w)` on the cut wire to `c` times the opposite state of `w`, cut by `p` on the left. -/
theorem oppCurry_host (hi : O.sort i = true)
    (w : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))) :
    EndAlgebra.FrobeniusProbe.curryOf (A := M.shoreEnd O hV hp i pL1)
        ((λ_ (M.shoreEnd O hV hp i pL1).M).hom ≫ unitRight w (M.shoreEnd O hV hp i pL1).M) ≫
      (M.shoreHost O hV hp i pDL pAR pL1 pLv hi).s =
    chartUnitScale (Fin q) pair.rightSupport • (M.oppState O hV hp pDL pAR pL1 pLv w ≫
      unitLeft (M.posUnit O hV i)
        (carrierData O.res (M.DL.tensor M.AR) hV hp (passesCarrier_tensor O.res hV hp _ _ pDL pAR)).letter) :=
  M.leftSide.oppCurry_host O hV hp i pDL pAR pL1 pLv hi w

/-- **The right position vanishes at a slot of sort `false`**: the image of a point of sort `true` at a
slot of the other sort is `0` Lemma 13.19. -/
theorem posUnit_eq_zero (k : Fin (O.n + 2)) (hk : O.sort k ≠ true) : M.posUnit O hV k = 0 :=
  M.leftSide.posUnit_eq_zero O hV k hk

/-- **The S-host fixes the curry of a right position** (Lemma 15.16: `c_p` fixes `u_s`): at a
right slot `k`, the curry of `r_M(z^R_k)` acts as `r_M(z^R_k)` on the cut wire and is fixed by the
S-host. -/
theorem oppFixed_slot (hi : O.sort i = true)
    (j : Fin ((outerCodeFamily _ _ M.hL M.hR).slotCount O.sort true)) :
    ∃ t, EndAlgebra.FixesState (M.shoreProbe O hV hp i pDL pAR pL1 pLv hi).c t ∧
      (M.shoreEnd O hV hp i pL1).stateAct t =
        unitRight (M.posUnit O hV ((outerCodeFamily _ _ M.hL M.hR).slotAt O.sort true j))
          (M.shoreEnd O hV hp i pL1).M :=
  M.leftSide.oppFixed_slot O hV hp i pDL pAR pL1 pLv M.leftOpp hi j

/-- **The S-host fixes the curries of the right positions** (Lemma 15.16): the field `opp_fixed`
of the shore packages. At a slot of sort `false` the right position vanishes and the zero state serves. -/
theorem shore_oppFixed (hi : O.sort i = true) : M.OppFixed O hV hp i pDL pAR pL1 pLv hi :=
  M.leftSide.shore_oppFixed O hV hp i pDL pAR pL1 pLv M.leftOpp hi

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
