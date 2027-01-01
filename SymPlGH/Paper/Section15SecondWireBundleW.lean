module

public import SymPlGH.Paper.Section15SecondWirePsi

/-!
# Lemma 15.43, (L3), at a bundle: the canonical map of the object into its lift at the place

For a bundle `B₀` (an object of grade zero with its lift at the place of `𝒪`), the map `W` of rule (L3), built from
`ψ` and the cap of the leg (`placeIso`, `cornerW`), with its laws (`bundlePlaceW_spec`) and the relation of `ψ` to the
cut passage of the object through `Vᵛ` (`bundlePlaceW_psi`).

Paper: Lemma 15.43, (L3); Lemma 15.68.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Bundle

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

variable (B₀ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
  (positive := positive) (d := d) hpc)

include lxfer in
/-- **Rule (L3) for the bundle of `J′`**, at the passages of Lemma 15.39. -/
theorem bundle_ruleL3 :
    rule_L3 B₀.base (Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) :=
  (Corner.bothSides_rules M lxfer xfer roots conj keep positive d hpc B₀.base B₀.base).2.2.1

/-- The passages of the object of `J′` through the strings, cut by the place at both ends. -/
abbrev bundleCutPass (T : List Bool) :
    Matrix ((G × strType q T) × B₀.X.Xo) (B₀.X.Xo × (G × strType q T)) ℂ :=
  cutComp d B₀.X.word B₀.X.incl
    (finePassOf ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T))
    (returning (shoreKindCharts M) bundleSort pc T)

/-- The constant `m` of the cap at the place, `ev ev^* = m`. -/
def bundleCapConstW : ℝ := Classical.choose (place_data (M := M) hpc)

/-- **The map `W` of rule (L3) for the bundle of `J′`** (Lemma 15.43, (L3)): `𝒩 ⊗ X → X^♮`, onto the cut of the lift at
the place, built from `ψ` and the cap of the leg (`placeIso`, `cornerW`). -/
def bundlePlaceW : Matrix B₀.base.Λ.L (G × B₀.X.Xo) ℂ :=
  placeIso B₀.base (HMul.hMul (α := Matrix B₀.base.Λ.L B₀.base.Λ.L ℂ) (β := Matrix B₀.base.Λ.L B₀.X.Xo ℂ)
    (γ := Matrix B₀.base.Λ.L B₀.X.Xo ℂ) (B₀.base.Λ.bim.l pc)
    (cornerW B₀.base (bundleCapConstW M hpc) (bundleCutPass M xfer roots conj keep positive d hpc B₀ [false])))

set_option maxHeartbeats 1600000 in
include lxfer in
/-- **Rule (L3) at the map `bundlePlaceW`**: `W^* W = l(p_c) ⊗ 1`, `W W^* = l(p_c)`, `W` carries the left action of
`𝒩`, and the passage of the lift through every string, cut by the place at both ends, is the passage of the
object. -/
theorem bundlePlaceW_spec :
    (bundlePlaceW M xfer roots conj keep positive d hpc B₀)ᴴ * bundlePlaceW M xfer roots conj keep positive d hpc B₀ =
        listLeft (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ∧
      bundlePlaceW M xfer roots conj keep positive d hpc B₀ * (bundlePlaceW M xfer roots conj keep positive d hpc B₀)ᴴ =
        B₀.base.Λ.bim.l pc ∧
      (∀ η, bundlePlaceW M xfer roots conj keep positive d hpc B₀ *
          (listLeft (shoreFamily M) bundleSort η ⊗ₖ (1 : Matrix B₀.X.Xo B₀.X.Xo ℂ)) =
        B₀.base.Λ.bim.l η * bundlePlaceW M xfer roots conj keep positive d hpc B₀) ∧
      ∀ T : List Bool,
        B₀.base.R T * (balanceWith bundleSort B₀.base.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) bundleSort) *
            ((bundlePlaceW M xfer roots conj keep positive d hpc B₀ *
                Matrix.of fun (p : G × B₀.X.Xo) (x : B₀.X.Xo) => pc p.1 * if p.2 = x then (1 : ℂ) else 0) ⊗ₖ
              (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) *
          ((1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc T) =
        balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T))
            B₀.base.Λ.bim.l *
          ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ
            (bundlePlaceW M xfer roots conj keep positive d hpc B₀ *
              Matrix.of fun (p : G × B₀.X.Xo) (x : B₀.X.Xo) => pc p.1 * if p.2 = x then (1 : ℂ) else 0)) *
          bundleCutPass M xfer roots conj keep positive d hpc B₀ T := by
  unfold bundlePlaceW
  have hk : ∀ T, CutKeeps d B₀.X.word B₀.X.incl (finePassOf ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T))
      (returning (shoreKindCharts M) bundleSort pc T) :=
    fun T => B₀.X.cutKeepsAt xfer conj keep ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T)
  have hcut : ∀ T, (bundleCutPass M xfer roots conj keep positive d hpc B₀) T * ((1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc T) = (bundleCutPass M xfer roots conj keep positive d hpc B₀) T := by
    intro T
    simp only [bundleCutPass, cutComp, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      (returning_place_facts hpc T).1]
  have hU : ∀ T, ((bundleCutPass M xfer roots conj keep positive d hpc B₀) T)ᴴ * (bundleCutPass M xfer roots conj keep positive d hpc B₀) T = (1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc T ∧
      (bundleCutPass M xfer roots conj keep positive d hpc B₀) T * ((bundleCutPass M xfer roots conj keep positive d hpc B₀) T)ᴴ = returning (shoreKindCharts M) bundleSort pc T ⊗ₖ (1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) :=
    fun T => cutComp_unitary_at B₀.X.iso ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T) (hk T)
  have hpadT : ∀ T, B₀.X.pass T = (bundleCutPass M xfer roots conj keep positive d hpc B₀) (padded T) := fun T => rfl
  have hJ : ∀ T T' : List Bool, (bundleCutPass M xfer roots conj keep positive d hpc B₀) (T ++ T') * ((1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ junctionCut M bundleSort pc T T') =
      (junctionCut M bundleSort pc T T' ⊗ₖ (1 : Matrix B₀.X.Xo B₀.X.Xo ℂ)) * successiveCarrierPassage ((bundleCutPass M xfer roots conj keep positive d hpc B₀) T) ((bundleCutPass M xfer roots conj keep positive d hpc B₀) T') :=
    fun T T' => cutComp_junction hpc
      (Corner.bothSides_passesJunctionsAtPlace M xfer roots conj keep positive d bundleSort hpc) B₀.X.iso T T' (hk T)
  obtain ⟨-, -, hlr, -⟩ := bundle_ruleL3 M xfer roots conj keep positive d lxfer hpc B₀
  obtain ⟨hc, hgram, hpp, -, -, -, -, -⟩ := Classical.choose_spec (place_data (M := M) hpc)
  have hj : (bundleCutPass M xfer roots conj keep positive d hpc B₀) (padded []) * ((1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ cornerCut M bundleSort pc) =
      (cornerCut M bundleSort pc ⊗ₖ (1 : Matrix B₀.X.Xo B₀.X.Xo ℂ)) * successiveCarrierPassage ((bundleCutPass M xfer roots conj keep positive d hpc B₀) [true]) ((bundleCutPass M xfer roots conj keep positive d hpc B₀) [false]) :=
    hJ [true] [false]
  have hpad : B₀.X.pass [] = (bundleCutPass M xfer roots conj keep positive d hpc B₀) (padded []) *
      ((1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc (padded [])) := by
    rw [hpadT, hcut]
  have hC : ((bundleCutPass M xfer roots conj keep positive d hpc B₀) [true] * ((1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true])) *
      ((bundleCutPass M xfer roots conj keep positive d hpc B₀) [true] * ((1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true]))ᴴ =
      returning (shoreKindCharts M) bundleSort pc [true] ⊗ₖ (1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) := by
    rw [hcut]; exact (hU [true]).2
  have hC' : ((bundleCutPass M xfer roots conj keep positive d hpc B₀) [true] * ((1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true]))ᴴ *
      ((bundleCutPass M xfer roots conj keep positive d hpc B₀) [true] * ((1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true])) =
      (1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true] := by
    rw [hcut]; exact (hU [true]).1
  obtain ⟨h1, h2, h3, h4⟩ := placeIso_corner hpc B₀.base (bundleCutPass M xfer roots conj keep positive d hpc B₀) hj hpad hC hC'
    (bundleCapConstW M hpc) hc hgram hlr
  have hll : B₀.base.Λ.bim.l pc * B₀.base.Λ.bim.l pc = B₀.base.Λ.bim.l pc := by
    obtain ⟨c₁, hc₁⟩ := place_eq_single M hpc
    have hl := leftAct_single_mul (shoreFamily_mixedLiteral (M := M)) B₀.base.Λ.bim.isLeftActionOf c₁ c₁
    rw [if_pos rfl] at hl
    convert hl using 2 <;> exact congrArg _ hc₁
  have hphi := phi_cut_corner hpc B₀.base (bundleCutPass M xfer roots conj keep positive d hpc B₀) hj hpad hC (bundleCapConstW M hpc) hc hgram
  rw [hcut] at hphi
  have hpsi := psi_corner hpc B₀.base (bundleCutPass M xfer roots conj keep positive d hpc B₀) hj hpad hC (bundleCapConstW M hpc) hc hgram
  refine ⟨h1, h2, h3, fun T => ?_⟩
  have hR := B₀.base.isPass T
  have hRB : B₀.base.R T * balanceWith bundleSort B₀.base.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) bundleSort) =
      B₀.base.R T := by
    have k := fixed_of_partialIsometry (B₀.base.R T) (by
      rw [hR.1]; exact balanceWith_idem B₀.base.Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := bundleSort)))
    rw [← hR.1, ← Matrix.mul_assoc, k]
  rw [h4, ← Matrix.mul_assoc, hRB, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  exact cut_passage_rule hpc B₀.base (bundleCutPass M xfer roots conj keep positive d hpc B₀) hcut (fun T => (hU T).2) hpadT hJ hlr _ (by rw [← Matrix.mul_assoc, hll]) hphi hpsi T



/-- **The place map of a bundle is its canonical `W` read at the place**: `W (p_c ⊗ x) = l(p_c) w x`. -/
theorem placeCutV_bundlePlaceW :
    placeCutV B₀.base (bundlePlaceW M xfer roots conj keep positive d hpc B₀) =
      B₀.base.Λ.bim.l pc * cornerW B₀.base (bundleCapConstW M hpc)
        (bundleCutPass M xfer roots conj keep positive d hpc B₀ [false]) := by
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  have hP : (Matrix.of fun (p : G × B₀.X.Xo) (x : B₀.X.Xo) => pc p.1 * if p.2 = x then (1 : ℂ) else 0) =
      colIns c₀ := by
    ext ⟨g, y⟩ x
    simp only [colIns, Matrix.of_apply, hc₀, Pi.single_apply]
    by_cases hg : g = c₀ <;> by_cases hy : y = x <;> simp [hg, hy]
  have hll : B₀.base.Λ.bim.l pc * B₀.base.Λ.bim.l pc = B₀.base.Λ.bim.l pc := by
    have hl := leftAct_single_mul (shoreFamily_mixedLiteral (M := M)) B₀.base.Λ.bim.isLeftActionOf c₀ c₀
    rw [if_pos rfl] at hl
    convert hl using 2 <;> exact congrArg _ hc₀
  unfold placeCutV bundlePlaceW
  rw [hP, placeIso_colIns, ← Matrix.mul_assoc]
  have e : B₀.base.Λ.bim.l (Pi.single c₀ 1) = B₀.base.Λ.bim.l pc := congrArg _ hc₀.symm
  rw [e, hll]

/-- **`ψ` carries the place map to the cut passage through `Vᵛ`** (`psi_corner`):
`ψ (w ⊗ 1) (1 ⊗ Q) = (Q ⊗ 1) c_{X, Vᵛ}` on the cut leg. -/
theorem bundlePlaceW_psi :
    B₀.base.Λ.ψ * (placeCutV B₀.base (bundlePlaceW M xfer roots conj keep positive d hpc B₀) ⊗ₖ
        (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
        ((1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [false]) =
      (returning (shoreKindCharts M) bundleSort pc [false] ⊗ₖ (1 : Matrix B₀.X.Xo B₀.X.Xo ℂ)) *
        bundleCutPass M xfer roots conj keep positive d hpc B₀ [false] := by
  have hk : ∀ T, CutKeeps d B₀.X.word B₀.X.incl (finePassOf ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T))
      (returning (shoreKindCharts M) bundleSort pc T) :=
    fun T => B₀.X.cutKeepsAt xfer conj keep ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T)
  have hcut : ∀ T, (bundleCutPass M xfer roots conj keep positive d hpc B₀) T * ((1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc T) = (bundleCutPass M xfer roots conj keep positive d hpc B₀) T := by
    intro T
    simp only [bundleCutPass, cutComp, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      (returning_place_facts hpc T).1]
  have hU : ∀ T, ((bundleCutPass M xfer roots conj keep positive d hpc B₀) T)ᴴ * (bundleCutPass M xfer roots conj keep positive d hpc B₀) T = (1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc T ∧
      (bundleCutPass M xfer roots conj keep positive d hpc B₀) T * ((bundleCutPass M xfer roots conj keep positive d hpc B₀) T)ᴴ = returning (shoreKindCharts M) bundleSort pc T ⊗ₖ (1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) :=
    fun T => cutComp_unitary_at B₀.X.iso ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T) (hk T)
  have hpadT : ∀ T, B₀.X.pass T = (bundleCutPass M xfer roots conj keep positive d hpc B₀) (padded T) := fun T => rfl
  have hJ : ∀ T T' : List Bool, (bundleCutPass M xfer roots conj keep positive d hpc B₀) (T ++ T') * ((1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ junctionCut M bundleSort pc T T') =
      (junctionCut M bundleSort pc T T' ⊗ₖ (1 : Matrix B₀.X.Xo B₀.X.Xo ℂ)) * successiveCarrierPassage ((bundleCutPass M xfer roots conj keep positive d hpc B₀) T) ((bundleCutPass M xfer roots conj keep positive d hpc B₀) T') :=
    fun T T' => cutComp_junction hpc
      (Corner.bothSides_passesJunctionsAtPlace M xfer roots conj keep positive d bundleSort hpc) B₀.X.iso T T' (hk T)
  obtain ⟨hc, hgram, -, -, -, -, -, -⟩ := Classical.choose_spec (place_data (M := M) hpc)
  have hj : (bundleCutPass M xfer roots conj keep positive d hpc B₀) (padded []) * ((1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ cornerCut M bundleSort pc) =
      (cornerCut M bundleSort pc ⊗ₖ (1 : Matrix B₀.X.Xo B₀.X.Xo ℂ)) * successiveCarrierPassage ((bundleCutPass M xfer roots conj keep positive d hpc B₀) [true]) ((bundleCutPass M xfer roots conj keep positive d hpc B₀) [false]) :=
    hJ [true] [false]
  have hpad : B₀.X.pass [] = (bundleCutPass M xfer roots conj keep positive d hpc B₀) (padded []) *
      ((1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc (padded [])) := by
    rw [hpadT, hcut]
  have hC : ((bundleCutPass M xfer roots conj keep positive d hpc B₀) [true] * ((1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true])) *
      ((bundleCutPass M xfer roots conj keep positive d hpc B₀) [true] * ((1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true]))ᴴ =
      returning (shoreKindCharts M) bundleSort pc [true] ⊗ₖ (1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) := by
    rw [hcut]; exact (hU [true]).2
  have hC' : ((bundleCutPass M xfer roots conj keep positive d hpc B₀) [true] * ((1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true]))ᴴ *
      ((bundleCutPass M xfer roots conj keep positive d hpc B₀) [true] * ((1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true])) =
      (1 : Matrix B₀.X.Xo B₀.X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true] := by
    rw [hcut]; exact (hU [true]).1
  rw [placeCutV_bundlePlaceW]
  exact psi_corner hpc B₀.base (bundleCutPass M xfer roots conj keep positive d hpc B₀) hj hpad hC
    (bundleCapConstW M hpc) hc hgram

end Bundle

end SymPlGH.Paper.Section15Steps
