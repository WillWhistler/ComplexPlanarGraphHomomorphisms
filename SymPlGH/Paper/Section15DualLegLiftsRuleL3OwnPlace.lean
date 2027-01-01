module

public import SymPlGH.Paper.Section15DualLegPlaceLaws
public import SymPlGH.Paper.Section15StepsLiftsRuleL3OwnPlace
public import SymPlGH.Paper.Section15DualLegLiftsRuleL3PlacePassages
public import SymPlGH.Paper.Section15StepsLiftsWireCross
public import SymPlGH.Paper.Section15StepsLiftsHostLawsGen
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyKeepsGen
public import SymPlGH.Paper.Section15StepsLiftsJunctionsAtPlaceGen
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsRuleL3ActionsGen
public import SymPlGH.Paper.Section15StepsLiftsRuleL3PlaceGen
public import SymPlGH.Paper.Section15StepsLiftsRuleL3PlaceWitnessGen
public import SymPlGH.Paper.Section15StepsLiftsWireCrossGen


/-!
# Lemma 15.17(a): rule (L3) at the dual leg, the clauses of the own place for objects and strings with cut passages

At the charts of the shore with the dual leg in the place of the leg, with the laws of the legs at the place
(`LegPlaceLaws`), for an object (or a string of fine classes) whose passages are the compressed cut passages
`cutComp` of the letters of its string:

* `cutComp_hostProductK'`, `hostUnit_of_transparentK'`: it passes the product and the unit of the host when the
  letters do;
* `own_place_actionsK'`: the two actions of a central element agree if and only if `ŷ` is transparent, and the two
  actions of the place agree when `p̂` is transparent;
* `own_place_cutK'`: at a lift on which the two actions of the place agree, the identification `W : p 𝒩 ⊗ X → p X^♮`
  of the corner, and the passage `R_T`, cut by the place at both ends, is the cut passage `c_T`.

Paper: Lemma 15.17(a); Lemma 15.43.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section CutGeneric

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL) {Xo Tw : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Tw] [DecidableEq Tw]

end CutGeneric

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "QV" => returning (dualLegCharts M) sort pc [true]

section Host

/-- **The unit of the host passes an object for which it is transparent.** -/
theorem hostUnit_of_transparentK' {s : Matrix ((Gs × strType q (padded [])) × Xo) (Xo × (Gs × strType q (padded []))) ℂ}
    (h : Transparent s (hostUnitGen M (dualLegCharts M) sort pc)) : HostUnitGen M (dualLegCharts M) sort pc s :=
  fun x => transparent_carry_mulVec s (hostUnitGen M (dualLegCharts M) sort pc) h x

/-- **An object with compressed cut passages passes the product of the host** when its letters do. -/
theorem cutComp_hostProductK' {L : List FineLetter} {ι : Matrix (stringWire d L) Xo ℂ} (hι : ιᴴ * ι = 1)
    (W : FinePasses (dualLegCharts M) sort (shoreFineWires M d) pc (padded []))
    (hk : CutKeeps d L ι (finePassOfGen W) (returning (dualLegCharts M) sort pc (padded [])))
    (hletter : ∀ b, HostProductGen M (dualLegCharts M) sort pc (finePassOfGen W b)) :
    HostProductGen M (dualLegCharts M) sort pc (cutComp d L ι (finePassOfGen W) (returning (dualLegCharts M) sort pc (padded []))) := by
  have hQ := (returning_proj_atK' W).2
  exact cutComp_passes d hι (finePassOfGen W) (finePassOfGen W) (finePassOfGen W) (hostMulGen M (dualLegCharts M) sort pc)
    (fun b => (finePassOf_onRangeGen W b).hostSupply_herm) (fun b => (finePassOf_onRangeGen W b).hostSupply_herm)
    (fun b => (finePassOf_onRangeGen W b).hostSupply_herm) hk (fun b => hletter b)
    (by unfold hostMulGen; exact cut_base hQ hQ hQ _ _)

end Host

section Actions

/-- **(L3), the second and third clauses** (Lemma 15.43): for an object whose passage through the host is unitary on
the host and passes its product and its unit, the two actions of a central element `y` on the lift agree if and only
if `ŷ` is transparent; and those of the place `p` agree when `p̂` is transparent. -/
theorem own_place_actionsK' (hpc : IsPlace M sort pc) (legs : LegPlaceLaws (dualLegCharts M) sort pc) (Y : PlaceLiftGen (M := M) (K := dualLegCharts M) (sort := sort) (pc := pc) Xo cX)
    (hU : HostUnitaryGen M (dualLegCharts M) sort pc (cX [])) (hP : HostProductGen M (dualLegCharts M) sort pc (cX [])) (hu : HostUnitGen M (dualLegCharts M) sort pc (cX []))
    (ht : Transparent (cX []) (hostHatGen M (dualLegCharts M) sort pc pc)) :
    (∀ y : Gs → ℂ, ListCentral M sort y →
      (Y.Λ.bim.l y = Y.Λ.bim.r y ↔ Transparent (cX []) (hostHatGen M (dualLegCharts M) sort pc y))) ∧
    Y.Λ.bim.l pc = Y.Λ.bim.r pc := by
  have hR0 := liftPassage_empty_of_placeGen hpc legs Y
  refine ⟨fun y hy => lift_actions_iffGen hpc legs Y hR0 hU hP hu y hy, ?_⟩
  have hcen : ListCentral M sort pc := (isPlace_facts hpc).2.2
  exact (lift_actions_iffGen hpc legs Y hR0 hU hP hu pc hcen).mpr ht

end Actions

section Cut

/-- **(L3), the last clause** (Lemma 15.43): for an object with cut passages `c_T` through the strings `T^c`, unitary
on `T^c` and passing the junctions at the place, whose padded passages are those of the lift, at a lift on which
the two actions of the place agree: `p X^♮ = p 𝒩 ⊗ X` by `W`, and the passage `R_T`, cut by `p` at both ends, is
`c_T`. -/
theorem own_place_cutK' (hpc : IsPlace M sort pc) (legs : LegPlaceLaws (dualLegCharts M) sort pc) (Y : PlaceLiftGen (M := M) (K := dualLegCharts M) (sort := sort) (pc := pc) Xo cX)
    (cp : ∀ T : List Bool, Matrix ((Gs × strType q T) × Xo) (Xo × (Gs × strType q T)) ℂ)
    (hcut : ∀ T, cp T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (dualLegCharts M) sort pc T) = cp T)
    (hunit : ∀ T, cp T * (cp T)ᴴ = returning (dualLegCharts M) sort pc T ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hunit' : ∀ T, (cp T)ᴴ * cp T = (1 : Matrix Xo Xo ℂ) ⊗ₖ returning (dualLegCharts M) sort pc T)
    (hpadT : ∀ T, cX T = cp (padded T))
    (hJ : ∀ T T' : List Bool, cp (T ++ T') * ((1 : Matrix Xo Xo ℂ) ⊗ₖ junctionCutGen M (dualLegCharts M) sort pc T T') =
      (junctionCutGen M (dualLegCharts M) sort pc T T' ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp T) (cp T'))
    (hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc) :
    ∃ W : Matrix Y.Λ.L (Gs × Xo) ℂ, Wᴴ * W = listLeft (shoreFamily M) sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ) ∧
      W * Wᴴ = Y.Λ.bim.l pc ∧
      (∀ η, W * (listLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) = Y.Λ.bim.l η * W) ∧
      ∀ T : List Bool,
        Y.R T * (balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort) *
            ((W * Matrix.of fun (p : Gs × Xo) (x : Xo) => pc p.1 * if p.2 = x then (1 : ℂ) else 0) ⊗ₖ
              (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ))) *
          ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (dualLegCharts M) sort pc T) =
        balanceWith sort (adjRight (shoreFamily M) sort ((dualLegCharts M).strCarrier T)) Y.Λ.bim.l *
            ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ
              (W * Matrix.of fun (p : Gs × Xo) (x : Xo) => pc p.1 * if p.2 = x then (1 : ℂ) else 0)) *
          cp T := by
  obtain ⟨c₀, hc, hgram, hpp, -, -, -, -, -⟩ := place_dataGen hpc legs
  have hj : cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ cornerCutGen M (dualLegCharts M) sort pc) =
      (cornerCutGen M (dualLegCharts M) sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp [true]) (cp [false]) :=
    hJ [true] [false]
  have hpad : cX [] = cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (dualLegCharts M) sort pc (padded [])) := by
    rw [hpadT, hcut]
  have hC : (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)) * (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ =
      QV ⊗ₖ (1 : Matrix Xo Xo ℂ) := by rw [hcut]; exact hunit [true]
  have hC' : (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ * (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)) =
      (1 : Matrix Xo Xo ℂ) ⊗ₖ QV := by rw [hcut]; exact hunit' [true]
  obtain ⟨h1, h2, h3, h4⟩ := placeIso_cornerGen hpc legs Y cp hj hpad hC hC' c₀ hc hgram hlr
  set v := Y.Λ.bim.l pc * cornerWGen Y c₀ (cp [false]) with hvdef
  have hv : Y.Λ.bim.l pc * v = v := by
    rw [hvdef, ← Matrix.mul_assoc, ← (Y.Λ.bim.isLeftActionOf).mul, hpp]
  have hphi := phi_cut_cornerGen hpc legs Y cp hj hpad hC c₀ hc hgram
  rw [hcut] at hphi
  have hpsi := psi_cornerGen hpc legs Y cp hj hpad hC c₀ hc hgram
  refine ⟨placeIsoGen Y v, h1, h2, h3, fun T => ?_⟩
  have hR := Y.isPass T
  have hRB : Y.R T * balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort) = Y.R T := by
    have k := fixed_of_partialIsometry (Y.R T) (by
      rw [hR.1]; exact balanceWith_idem Y.Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := sort)))
    rw [← hR.1, ← Matrix.mul_assoc, k]
  rw [h4, ← Matrix.mul_assoc, hRB, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  exact cut_passage_ruleK' hpc legs Y cp hcut hunit hpadT hJ hlr v hv hphi hpsi T

end Cut

end SymPlGH.Paper.Section15Steps
