module

public import SymPlGH.Paper.Section15DualLegPlaceLaws
public import SymPlGH.Paper.Section15StepsLiftsRuleL3PlacePassages
public import SymPlGH.Paper.Section15StepsLiftsRuleL3PlaceWitness
public import SymPlGH.Paper.Section15DualLegLiftsRuleL3CutPassages
public import SymPlGH.Paper.Section15StepsBothSidesContractionK'
public import SymPlGH.Paper.Section15StepsLiftsHostSandwichGen
public import SymPlGH.Paper.Section15StepsLiftsJunctionsAtPlaceGen
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsOfMapsGen
public import SymPlGH.Paper.Section15StepsLiftsRuleL3PlaceWitnessGen


/-!
# Lemma 15.17(a): rule (L3) at the dual leg, the passage of the lift cut by the place is the passage of the object

At the charts of the shore with the dual leg in the place of the leg, with the laws of the legs at the place
(`LegPlaceLaws`), at a place `p = p_c`: for an object `X` with its cut passages `c_T` through the strings `T^c`
returning to the place, unitary on `T^c` and passing the junctions at the place, a lift `X^♮` whose passages through
the padded strings are those of `X`, and the identification `v : X → p X^♮` of the corner, the passage of the lift
through every string `T` cut by the place is that of `X`: `R_T (v ⊗ Q_T) = B (1 ⊗ v) c_T` (`cut_passage_ruleK'`).

* `returning_place_factsK'`, `padding_corner_junctionK'`, `padding_corner_liftK'`: the projections at the place, and
  the padding of `R_T` restricted to the corners read as the passage of `X` through two junctions at the place;
* `balance_psi_legWireK'`, `ptrR_psi_cutK'`: the partial traces over the legs;
* `cut_passage_ruleK'`: the passage of the lift, cut by the place.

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
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section PeelGeneric

variable {Mt Ut Ht Lt Xt : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut] [Fintype Ht]
  [DecidableEq Ht] [Fintype Lt] [DecidableEq Lt] [Fintype Xt] [DecidableEq Xt]

end PeelGeneric

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (dualLegCharts M) sort pc
local notation "QV" => returning (dualLegCharts M) sort pc [true]
local notation "QW" => returning (dualLegCharts M) sort pc [false]
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (dualLegCharts M) [true])
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort

section Cut

/-- The projection of a string returning to the place: idempotent, self-adjoint, fixed by the place on both
sides. -/
theorem returning_place_factsK' (hpc : IsPlace M sort pc) (legs : LegPlaceLaws (dualLegCharts M) sort pc) (T : List Bool) :
    returning (dualLegCharts M) sort pc T * returning (dualLegCharts M) sort pc T =
        returning (dualLegCharts M) sort pc T ∧
      (returning (dualLegCharts M) sort pc T)ᴴ = returning (dualLegCharts M) sort pc T ∧
      adjLeft (Y := strType q T) (shoreFamily M) sort pc * returning (dualLegCharts M) sort pc T =
        returning (dualLegCharts M) sort pc T ∧
      adjRight (shoreFamily M) sort ((dualLegCharts M).strCarrier T) pc * returning (dualLegCharts M) sort pc T =
        returning (dualLegCharts M) sort pc T := by
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  have hc := adjLeft_adjRight_comm (shoreFamily M) sort ((dualLegCharts M).strCarrier T) pc pc
  obtain ⟨a1, a2, a3, a4⟩ := proj_prod_facts (hl (strType q T)).1 (hl (strType q T)).2
    (hr (strType q T) ((dualLegCharts M).strCarrier T)).1 (hr (strType q T) ((dualLegCharts M).strCarrier T)).2 hc
  refine ⟨a1, a2, a3, ?_⟩
  show adjRight (shoreFamily M) sort ((dualLegCharts M).strCarrier T) pc *
      (adjLeft (Y := strType q T) (shoreFamily M) sort pc *
        adjRight (shoreFamily M) sort ((dualLegCharts M).strCarrier T) pc) =
    adjLeft (Y := strType q T) (shoreFamily M) sort pc * adjRight (shoreFamily M) sort ((dualLegCharts M).strCarrier T) pc
  rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, (hr (strType q T) ((dualLegCharts M).strCarrier T)).1]

end Cut

section Peel

/-- **The padding on the cut corners and the cut string**: by two junctions at the place,
`D_T (1 ⊗ Q_V ⊗ Q_T ⊗ Q_W) = (C^* C (Q_V ⊗ Q_T ⊗ Q_W) ⊗ 1)(c_V then c_T then c_{Vᵛ})`. -/
theorem padding_corner_junctionK' (hpc : IsPlace M sort pc) (legs : LegPlaceLaws (dualLegCharts M) sort pc)
    (cp : ∀ T : List Bool, Matrix ((Gs × strType q T) × Xo) (Xo × (Gs × strType q T)) ℂ)
    (hpadT : ∀ T, cX T = cp (padded T))
    (hJ : ∀ T T' : List Bool, cp (T ++ T') * ((1 : Matrix Xo Xo ℂ) ⊗ₖ junctionCutGen M (dualLegCharts M) sort pc T T') =
      (junctionCutGen M (dualLegCharts M) sort pc T T' ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp T) (cp T'))
    (T : List Bool) :
    liftStringPassGen (M := M) (K := dualLegCharts M) (sort := sort) cX T *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((QV ⊗ₖ returning (dualLegCharts M) sort pc T) ⊗ₖ QW)) =
      (((padConc (dualLegCharts M) sort T)ᴴ * padConc (dualLegCharts M) sort T *
          ((QV ⊗ₖ returning (dualLegCharts M) sort pc T) ⊗ₖ QW)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
        successiveCarrierPassage (successiveCarrierPassage (cp [true]) (cp T)) (cp [false]) := by
  set QT := returning (dualLegCharts M) sort pc T with hQT
  set jA : Matrix (Gs × strType q (padded T)) ((Gs × strType q (true :: T)) × Gh) ℂ :=
    strConcatTo (dualLegCharts M) sort (true :: T) [false] (padded T) rfl *
      (returning (dualLegCharts M) sort pc (true :: T) ⊗ₖ QW) with hjA
  set jB : Matrix (Gs × strType q (true :: T)) (Gm × (Gs × strType q T)) ℂ :=
    strConcatTo (dualLegCharts M) sort [true] T (true :: T) rfl * (QV ⊗ₖ QT) with hjB
  have hA : cp (padded T) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ jA) =
      (jA ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp (true :: T)) (cp [false]) := hJ (true :: T) [false]
  have hB : cp (true :: T) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ jB) =
      (jB ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp [true]) (cp T) := hJ [true] T
  have hret : returning (dualLegCharts M) sort pc (true :: T) * jB = jB :=
    returning_junctionCut_placeK' M sort pc hpc [true] T
  have hW : QW * QW = QW := (returning_place_factsK' hpc legs [false]).1
  have hCQ : padConc (dualLegCharts M) sort T * ((QV ⊗ₖ QT) ⊗ₖ QW) = jA * (jB ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
    unfold padConc
    rw [hjA, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hret,
      Matrix.one_mul, Matrix.mul_one]
  have hS := succ_junction (b := cp [false]) hB
  unfold liftStringPassGen
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hCQ, hpadT T,
    show ((1 : Matrix Xo Xo ℂ) ⊗ₖ (jA * (jB ⊗ₖ (1 : Matrix Gh Gh ℂ)))) =
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ jA) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (jB ⊗ₖ (1 : Matrix Gh Gh ℂ))) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    Matrix.mul_assoc ((padConc (dualLegCharts M) sort T)ᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)),
    ← Matrix.mul_assoc (cp (padded T)), hA, Matrix.mul_assoc, hS, ← Matrix.mul_assoc (jA ⊗ₖ (1 : Matrix Xo Xo ℂ)),
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← hCQ, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.mul_assoc ((padConc (dualLegCharts M) sort T)ᴴ)]

/-- **The padding on the cut corners, read through the lift**: with `φ C_s = (P ⊗ 1) B (1 ⊗ v)` and `v = l(p) v`,
`D_T (1 ⊗ Q_V ⊗ Q_T ⊗ Q_W)(C_s ⊗ 1 ⊗ 1)` is `(P ⊗ 1) B_{M U} (1 ⊗ l(p))` followed by `(1 ⊗ ψ)(R_T (v ⊗ Q_T) ⊗ Q_W)`. -/
theorem padding_corner_liftK' (hpc : IsPlace M sort pc) (legs : LegPlaceLaws (dualLegCharts M) sort pc) (Y : PlaceLiftGen (M := M) (K := dualLegCharts M) (sort := sort) (pc := pc) Xo cX)
    (Cs : Matrix (Xo × Gm) (Gm × Xo) ℂ) (v : Matrix Y.Λ.L Xo ℂ)
    (hCs : ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) * Cs = Cs)
    (hphi : Y.Λ.φ * Cs = (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort rM Y.Λ.bim.l *
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ v))
    (hv : Y.Λ.bim.l pc * v = v) (T : List Bool) :
    liftStringPassGen (M := M) (K := dualLegCharts M) (sort := sort) cX T *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((QV ⊗ₖ returning (dualLegCharts M) sort pc T) ⊗ₖ QW)) * cutSrc Cs =
      threeLeg ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) *
          balanceWith sort rM (adjLeft (Y := strType q T) (shoreFamily M) sort) *
          ((1 : Matrix Gm Gm ℂ) ⊗ₖ adjLeft (Y := strType q T) (shoreFamily M) sort pc))
        (((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.ψ) *
          legWire QW (Y.R T * (v ⊗ₖ returning (dualLegCharts M) sort pc T))) := by
  obtain ⟨hl, -, -⟩ := isPlace_facts hpc
  have hP : Pm * Pm = Pm := (hl _).1
  set QT := returning (dualLegCharts M) sort pc T with hQT
  set lU := adjLeft (Y := strType q T) (shoreFamily M) sort with hlU
  have hRl : ∀ η, Y.R T * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) =
      (lU η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T := fun η => (Y.isPass T).2.2.1 η
  set Z0 := Y.R T * (v ⊗ₖ QT) with hZ0
  set Δ0 := ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.ψ) * legWire QW Z0 with hΔ0
  have hterm : ∀ (a b : Gs), Y.R T * ((Y.Λ.bim.l (Pi.single b 1) * v) ⊗ₖ QT) =
      (lU (Pi.single b 1) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Z0 := by
    intro a b
    rw [hZ0, ← Matrix.mul_assoc, ← hRl, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hexp : Y.Λ.φ * (((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) * Cs) =
      ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        ((Pm * rM (Pi.single p.1 1)) ⊗ₖ (Y.Λ.bim.l (Pi.single p.2 1) * v)) := by
    rw [hCs, hphi]
    unfold balanceWith
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one]
  have hΔ : (lU pc ⊗ₖ (1 : Matrix (Gh × Xo) (Gh × Xo) ℂ)) * Δ0 = Δ0 := by
    rw [hΔ0, kron_psi_legWire, hZ0, ← Matrix.mul_assoc, ← hRl, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hv]
  calc liftStringPassGen (M := M) (K := dualLegCharts M) (sort := sort) cX T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((QV ⊗ₖ QT) ⊗ₖ QW)) * cutSrc Cs
      = padA2 (Mt := Gm) (Ut := Gs × strType q T) Y.Λ.ψ * padA3 (Ht := Gh) (Y.R T) *
          (padA4 (Ut := Gs × strType q T) (Ht := Gh) Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((QV ⊗ₖ QT) ⊗ₖ QW)) *
            cutSrc Cs) := by
        rw [liftStringPass_eqGen Y hP T]; simp only [Matrix.mul_assoc]
    _ = ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
          threeLeg ((Pm * rM (Pi.single p.1 1)) ⊗ₖ lU (Pi.single p.2 1)) Δ0 := by
        rw [padA4_cutSrc, hexp, liftCorner_sum, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.mul_smul, padA2_padA3_liftCorner, hterm p.1 p.2, ← kron_psi_legWire, ← threeLeg_kron]
    _ = threeLeg ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) *
          balanceWith sort rM lU) Δ0 := by
        rw [← threeLeg_sum]
        congr 1
        unfold balanceWith
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    _ = _ := by rw [← threeLeg_mul_right, hΔ]

/-- The balance of `𝒩 ⊗ T` with `H` moves past `1 ⊗ ψ` to the balance of `𝒩 ⊗ T` with the lift. -/
theorem balance_psi_legWireK' (Y : PlaceLiftGen (M := M) (K := dualLegCharts M) (sort := sort) (pc := pc) Xo cX) (T : List Bool)
    (Z : Matrix ((Gs × strType q T) × Y.Λ.L) (Xo × (Gs × strType q T)) ℂ) :
    (balanceWith sort (adjRight (shoreFamily M) sort ((dualLegCharts M).strCarrier T)) lH ⊗ₖ
        (1 : Matrix Xo Xo ℂ)).submatrix (Equiv.prodAssoc (Gs × strType q T) Gh Xo).symm
          (Equiv.prodAssoc (Gs × strType q T) Gh Xo).symm *
        (((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.ψ) * legWire QW Z) =
      ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.ψ) *
        legWire QW (balanceWith sort (adjRight (shoreFamily M) sort ((dualLegCharts M).strCarrier T)) Y.Λ.bim.l * Z) := by
  have hψl : ∀ η, Y.Λ.ψ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) = (lH η ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Y.Λ.ψ :=
    fun η => Y.Λ.ψ_left η
  unfold balanceWith
  rw [sum_smul_kronecker_left, sub_sum_smul, Matrix.sum_mul, Matrix.sum_mul]
  simp only [Matrix.smul_mul]
  rw [legWire_sum, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_smul]
  congr 1
  rw [← kron_kron_one_assoc, ← kron_legWire, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← hψl]

/-- `∂^H (ψ^* ψ (1 ⊗ Q_W)) = m r(p)`. -/
theorem ptrR_psi_cutK' (hpc : IsPlace M sort pc) (legs : LegPlaceLaws (dualLegCharts M) sort pc) (Y : PlaceLiftGen (M := M) (K := dualLegCharts M) (sort := sort) (pc := pc) Xo cX) :
    ptrR (Y.Λ.ψᴴ * Y.Λ.ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ QW)) = legSize M • Y.Λ.bim.r pc := by
  obtain ⟨-, hQi, -, hH, -⟩ := isPlace_legsGen hpc legs
  have hψs : Y.Λ.ψᴴ * Y.Λ.ψ = balanceWith sort Y.Λ.bim.r lH * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) := Y.Λ.ψ_source
  have hW : QW = lH pc * Qh := rfl
  have hcm : Qh * lH pc = lH pc * Qh := (adjLeft_adjRight_comm _ sort _ pc pc).symm
  have e1 : Qh * QW = lH pc * Qh := by rw [hW, ← Matrix.mul_assoc, hcm, Matrix.mul_assoc, hQi]
  have hk : Y.Λ.ψᴴ * Y.Λ.ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ QW) =
      Y.Λ.ψᴴ * Y.Λ.ψ * (Y.Λ.bim.r pc ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
    calc Y.Λ.ψᴴ * Y.Λ.ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ QW)
        = balanceWith sort Y.Λ.bim.r lH * (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ QW)) := by
          rw [hψs, Matrix.mul_assoc]
      _ = balanceWith sort Y.Λ.bim.r lH * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ lH pc) *
            ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, e1]
      _ = balanceWith sort Y.Λ.bim.r lH * (Y.Λ.bim.r pc ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
            ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) := by
          rw [balanceWith_balance Y.Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := sort))]
      _ = _ := by
          rw [hψs, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  rw [hk, ptrR_mul_kron_one, hψs, ptrR_balance sort _ _ Y.Λ.bim.isRightActionOf _ hH, Matrix.smul_mul,
    Matrix.one_mul]

/-- **(L3), the passage cut by the place** (Lemma 15.43): for cut passages `c_T` of `X` through `T^c`, unitary on
`T^c`, passing the junctions at the place, whose padded passages are those of the lift, at a lift on which the two
actions of `p` agree, with the identification `v = l(p) v` of the corner (`φ c_V^* = (P ⊗ 1) B (1 ⊗ v)` and
`ψ (v ⊗ 1)(1 ⊗ Q_W) = (Q_W ⊗ 1) c_{Vᵛ}`): `R_T (v ⊗ Q_T) = B (1 ⊗ v) c_T` for every string `T`. -/
theorem cut_passage_ruleK' (hpc : IsPlace M sort pc) (legs : LegPlaceLaws (dualLegCharts M) sort pc) (Y : PlaceLiftGen (M := M) (K := dualLegCharts M) (sort := sort) (pc := pc) Xo cX)
    (cp : ∀ T : List Bool, Matrix ((Gs × strType q T) × Xo) (Xo × (Gs × strType q T)) ℂ)
    (hcut : ∀ T, cp T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (dualLegCharts M) sort pc T) = cp T)
    (hunit : ∀ T, cp T * (cp T)ᴴ = returning (dualLegCharts M) sort pc T ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hpadT : ∀ T, cX T = cp (padded T))
    (hJ : ∀ T T' : List Bool, cp (T ++ T') * ((1 : Matrix Xo Xo ℂ) ⊗ₖ junctionCutGen M (dualLegCharts M) sort pc T T') =
      (junctionCutGen M (dualLegCharts M) sort pc T T' ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp T) (cp T'))
    (hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc) (v : Matrix Y.Λ.L Xo ℂ) (hv : Y.Λ.bim.l pc * v = v)
    (hphi : Y.Λ.φ * (cp [true])ᴴ = (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort rM Y.Λ.bim.l *
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ v))
    (hpsi : Y.Λ.ψ * (v ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW) = (QW ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cp [false])
    (T : List Bool) :
    Y.R T * (v ⊗ₖ returning (dualLegCharts M) sort pc T) =
      balanceWith sort (adjRight (shoreFamily M) sort ((dualLegCharts M).strCarrier T)) Y.Λ.bim.l *
        ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ v) * cp T := by
  set QT := returning (dualLegCharts M) sort pc T with hQT
  set lU := adjLeft (Y := strType q T) (shoreFamily M) sort with hlU
  set rU := adjRight (shoreFamily M) sort ((dualLegCharts M).strCarrier T) with hrU
  obtain ⟨hTT, hTh, hlT, hrT⟩ := returning_place_factsK' hpc legs T
  obtain ⟨h_vv, hVh, -, -⟩ := returning_place_factsK' hpc legs [true]
  have hm : legSize M ≠ 0 := shore_size_ne_zero M
  -- the cut source of the corner
  have hCs : ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) * (cp [true])ᴴ = (cp [true])ᴴ := by
    have k := congrArg Matrix.conjTranspose (hcut [true])
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hVh] at k
  have hL := padding_corner_liftK' hpc legs Y (cp [true])ᴴ v hCs hphi hv T
  have hJT := padding_corner_junctionK' hpc legs cp hpadT hJ T
  have hS := succ3_cutSrc (cp [true]) (cp T) (cp [false]) (cp [true])ᴴ QV (hunit [true])
  have hcT : (QT ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cp T = cp T := cut_out hTT (hunit T)
  have hgram := padConc_gram (dualLegCharts M) sort T
  -- the two readings of the padding on the cut corners
  have hE : threeLeg ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) * balanceWith sort rM lU *
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ lU pc))
        (((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.ψ) * legWire QW (Y.R T * (v ⊗ₖ QT))) =
      threeLeg ((Pm ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) * balanceWith sort rM lU *
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ lU pc))
        (((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.ψ) *
          legWire QW (balanceWith sort rU Y.Λ.bim.l * (((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ v) *
            cp T))) := by
    rw [← hL, hJT, Matrix.mul_assoc, hS, hgram,
      show ((balanceWith sort rM lU ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
          ((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort rU lH).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
          ((QV ⊗ₖ QT) ⊗ₖ QW)) ⊗ₖ (1 : Matrix Xo Xo ℂ) =
        ((balanceWith sort rM lU ⊗ₖ (1 : Matrix Gh Gh ℂ)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
          (((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort rU lH).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) ⊗ₖ
            (1 : Matrix Xo Xo ℂ)) * (((QV ⊗ₖ QT) ⊗ₖ QW) ⊗ₖ (1 : Matrix Xo Xo ℂ)) by
        simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      Matrix.mul_assoc, Matrix.mul_assoc, cut_threeLeg, h_vv, assoc_threeLeg, kron_one_threeLeg,
      balance_cutGen lU (isLeftActionOf_adjLeft (sort := sort)), cut_pass2, hcT, ← hpsi, pass2_psi,
      balance_psi_legWireK']
  -- the partial trace over the leg `M`
  have h1 := ptrL_threeLeg_cancel _ _ _ hE
  rw [ptrL_cutGen hpc legs lU (isLeftActionOf_adjLeft (sort := sort)), Matrix.smul_kronecker, Matrix.smul_mul,
    Matrix.smul_mul] at h1
  have h2 := smul_right_injective _ hm h1
  simp only at h2
  rw [kron_psi_legWire, kron_psi_legWire] at h2
  -- the partial trace over the leg `H`
  have h3 := congrArg (fun A => ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.ψᴴ) * A) h2
  simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at h3
  have h4 := ptrR_legWire_cancel _ _ _ _ h3
  rw [ptrR_psi_cutK' hpc legs Y, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.smul_mul] at h4
  have h5 := smul_right_injective _ hm h4
  simp only at h5
  -- reading off the cuts
  have hRr : Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ rU pc) =
      ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.bim.r pc) * Y.R T := (Y.isPass T).2.2.2.1 pc
  have hRl : Y.R T * (Y.Λ.bim.l pc ⊗ₖ (1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ)) =
      (lU pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T := (Y.isPass T).2.2.1 pc
  have eL : ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.bim.r pc) *
      ((lU pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (Y.R T * (v ⊗ₖ QT))) = Y.R T * (v ⊗ₖ QT) := by
    rw [← Matrix.mul_assoc (lU pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) (Y.R T), ← hRl, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← hRr]
    simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hv, hrT]
  have hBl : (lU pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort rU Y.Λ.bim.l =
      balanceWith sort rU Y.Λ.bim.l * (lU pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) :=
    balanceWith_commute_left (fun η => adjLeft_adjRight_comm _ sort _ pc η)
  have hBr : ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.bim.r pc) * balanceWith sort rU Y.Λ.bim.l =
      balanceWith sort rU Y.Λ.bim.l * ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.bim.r pc) :=
    balanceWith_commute_right (fun η => (Y.Λ.bim.comm η pc).symm)
  have eR : ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.bim.r pc) *
      ((lU pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (balanceWith sort rU Y.Λ.bim.l *
        (((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ v) * cp T))) =
      balanceWith sort rU Y.Λ.bim.l * ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ v) * cp T := by
    rw [← Matrix.mul_assoc (lU pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) (balanceWith sort rU Y.Λ.bim.l), hBl,
      Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix (Gs × strType q T) (Gs × strType q T) ℂ) ⊗ₖ Y.Λ.bim.r pc), hBr]
    simp only [Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc (lU pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)), ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
    rw [← hlr, hv, ← hcT]
    simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hlT]
  rw [← eL, ← eR]
  simpa only [Matrix.mul_assoc] using h5

end Peel

end SymPlGH.Paper.Section15Steps
