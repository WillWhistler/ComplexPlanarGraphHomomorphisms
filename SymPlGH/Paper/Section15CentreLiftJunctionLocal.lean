module

public import SymPlGH.Paper.Section15CentreLiftLegCutRight
public import SymPlGH.Paper.Section15CentreLiftTraceSides
public import SymPlGH.Paper.Section15BundlesPassSplit
public import SymPlGH.Paper.Section15BundlesLabelsActStringRead

/-!
# Lemma 15.17(b), Step 6: the lift at the junction, cut from either side, leaves the other leg alone

At a place of the lists of one label of each side, a single point `g₀` of `𝒪`, the corner map `v` of (L3) is an
isometry onto the part `l(p) X^♮` of the lift (`place_corner_facts`). With the passages through the two legs read at
the place (`dualLeg_pass`, `leg_pass`), the lift carried back past `Vᵛ` and then past `Vᵛ` again and cut at the
place is `ε_{g₀} ⊗ v^*`, and the lift carried past `V` and back is `v^* ⊗ ι_{g₀}`: summed over the lists, both cuts
leave the leg they do not touch alone and are the one map `κ = v^*` (`junction_cut_local_proof`).

Paper: Lemma 15.17(b), Step 6 (the partial traces, `υ′ = υ c^*`); Lemma 15.68 (`R^cut`); (L3); (10a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Point

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {M : pair.ShoreMatrices C finite S.charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- **At a point place the corner map is an isometry onto the place part of the lift**: for `p = e_{g₀}` and the
identification `W = placeIso v` of (L3) (`W^* W = L_p ⊗ 1`, `W W^* = l(p)`), `l(e_g) v = 0` off `g₀`, `v^* v = 1`,
`v v^* = l(p)`, `l(η) v = η(g₀) v`, `v^* l(η) = η(g₀) v^*` and `r(e_h) v = [h = g₀] v`. -/
theorem place_corner_facts (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (v : Matrix Y.Λ.L Xo ℂ)
    (g₀ : G) (hg₀ : pc = Pi.single g₀ 1) (hv : Y.Λ.bim.l pc * v = v) (hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc)
    (h1 : (placeIso Y v)ᴴ * placeIso Y v = listLeft (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (h2 : placeIso Y v * (placeIso Y v)ᴴ = Y.Λ.bim.l pc) :
    (∀ g, g ≠ g₀ → Y.Λ.bim.l (Pi.single g 1) * v = 0) ∧ vᴴ * v = 1 ∧ v * vᴴ = Y.Λ.bim.l pc ∧
      (∀ η, Y.Λ.bim.l η * v = η g₀ • v) ∧ (∀ η, vᴴ * Y.Λ.bim.l η = η g₀ • vᴴ) ∧
      (∀ h, Y.Λ.bim.r (Pi.single h 1) * v = if h = g₀ then v else 0) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hl := Y.Λ.bim.isLeftActionOf
  have hr := Y.Λ.bim.isRightActionOf
  set W := placeIso Y v with hW
  have hcol : ∀ g, W * colIns g = Y.Λ.bim.l (Pi.single g 1) * v := fun g => placeIso_colIns Y v g
  have hgram : ∀ g, (Y.Λ.bim.l (Pi.single g 1) * v)ᴴ * (Y.Λ.bim.l (Pi.single g 1) * v) = pc g • 1 := by
    intro g
    rw [← hcol, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, h1]
    ext x x'
    simp only [colIns, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
      listLeft, leftMulM_bundleSort hM, Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type, apply_ite star, star_one, star_zero]
    simp only [ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    by_cases hx : x = x'
    · subst hx; simp
    · simp [hx, Ne.symm hx]
  have hv0 : Y.Λ.bim.l (Pi.single g₀ 1) * v = v := by rw [← hg₀, hv]
  have hoff : ∀ g, g ≠ g₀ → Y.Λ.bim.l (Pi.single g 1) * v = 0 := by
    intro g hg
    have e := hgram g
    have h0 : pc g = 0 := by rw [hg₀]; simp [Pi.single_apply, hg]
    rw [h0, zero_smul] at e
    exact Matrix.conjTranspose_mul_self_eq_zero.mp e
  have hvv : vᴴ * v = 1 := by
    have e := hgram g₀
    have h0 : pc g₀ = 1 := by rw [hg₀]; simp
    rw [hv0, h0, one_smul] at e
    exact e
  have hlv : ∀ η, Y.Λ.bim.l η * v = η g₀ • v := by
    intro η
    rw [hl.expand η, Matrix.sum_mul, Finset.sum_eq_single g₀ (fun g _ hg => by rw [Matrix.smul_mul, hoff g hg,
      smul_zero]) (by simp), Matrix.smul_mul, hv0]
  have hvl : ∀ η, vᴴ * Y.Λ.bim.l η = η g₀ • vᴴ := by
    intro η
    have hs : ∀ g, vᴴ * Y.Λ.bim.l (Pi.single g 1) = (Y.Λ.bim.l (Pi.single g 1) * v)ᴴ := by
      intro g
      rw [Matrix.conjTranspose_mul, bimod_l_single_herm hM Y.Λ.bim g]
    rw [hl.expand η, Matrix.mul_sum, Finset.sum_eq_single g₀ (fun g _ hg => by rw [Matrix.mul_smul, hs, hoff g hg,
      Matrix.conjTranspose_zero, smul_zero]) (by simp), Matrix.mul_smul, hs, hv0]
  have hsum : ∑ g : G, colIns (M := M) (n := 0) (sort := bundleSort) (Xo := Xo) g * (colIns g)ᴴ = 1 := by
    ext ⟨a, x⟩ ⟨b, x'⟩
    simp only [colIns, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, apply_ite star, star_one, star_zero, Prod.mk.injEq]
    by_cases ha : a = b <;> by_cases hx : x = x' <;> simp [ha, hx, ite_and]
  have hWW : v * vᴴ = Y.Λ.bim.l pc := by
    rw [← h2]
    calc v * vᴴ = ∑ g : G, (W * colIns (M := M) (n := 0) (sort := bundleSort) (Xo := Xo) g) *
          (W * colIns (M := M) (n := 0) (sort := bundleSort) (Xo := Xo) g)ᴴ := by
          rw [Finset.sum_eq_single g₀ (fun g _ hg => by simp only [hcol g, hoff g hg, Matrix.zero_mul]) (by simp)]
          simp only [hcol g₀, hv0]
      _ = W * (∑ g : G, colIns (M := M) (n := 0) (sort := bundleSort) (Xo := Xo) g * (colIns g)ᴴ) * Wᴴ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = W * Wᴴ := by rw [hsum, Matrix.mul_one]
  have hrv : ∀ h, Y.Λ.bim.r (Pi.single h 1) * v = if h = g₀ then v else 0 := by
    intro h
    have hv1 : Y.Λ.bim.r (Pi.single g₀ 1) * v = v := by rw [← hg₀, ← hlr, hv]
    rw [← hv1, ← Matrix.mul_assoc, rightAct_single_mul hM hr h g₀]
    split_ifs with e
    · subst e; rw [hv1]
    · rw [Matrix.zero_mul]
  exact ⟨hoff, hvv, hWW, hlv, hvl, hrv⟩

/-- **The left cut at the junction reads the lift at the place** (as in Lemma 15.17(b), Step 6, (10a)). -/
theorem leftJunction_cut_place (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)
    (hpc : IsPlace M bundleSort pc) (hpl : Y.Λ.bim.l pc = Y.Λ.bim.r pc) :
    liftPastDual Y * (bundlePass Y [false])ᴴ =
      liftPastDual Y * (bundlePass Y [false])ᴴ *
        ((1 : Matrix (strType q [false]) (strType q [false]) ℂ) ⊗ₖ Y.Λ.bim.l pc) := by
  obtain ⟨hlf, hrf, -⟩ := isPlace_facts hpc
  have hRh : (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]) pc)ᴴ =
      adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]) pc := (hrf _ _).2
  have hLh : (listLeft (shoreFamily M) bundleSort pc)ᴴ = listLeft (shoreFamily M) bundleSort pc := by
    have h := (hlf Unit).2
    ext i j
    have e := congrFun (congrFun h (i, ())) (j, ())
    simpa [adjLeft, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply] using e
  have hrh : (Y.Λ.bim.r pc)ᴴ = Y.Λ.bim.r pc := Y.Λ.bim.r_adj pc pc hLh
  have h4 := (Y.isPass [false]).2.2.2.1 pc
  have h4' := congrArg Matrix.conjTranspose h4
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hRh, hrh] at h4'
  have hnat := freeL_mul_natural ((shoreKindCharts M).strCarrier [false]) (Y.Λ.bim.r pc)
    (l := Y.Λ.bim.l) (l' := Y.Λ.bim.l) (fun η => (Y.Λ.bim.comm η pc).symm)
  rw [liftPastDual_passDual_cut, ← hpl] at *
  calc Y.Λ.ψ * (Y.R [false])ᴴ * freeL ((shoreKindCharts M).strCarrier [false]) Y.Λ.bim.l
      = Y.Λ.ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ legHs (shoreKindCharts M) bundleSort pc) * (Y.R [false])ᴴ *
          freeL ((shoreKindCharts M).strCarrier [false]) Y.Λ.bim.l := by rw [psi_cut Y hpc]
    _ = Y.Λ.ψ * (Y.R [false])ᴴ * (((1 : Matrix (CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false])
          (CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false]) ℂ) ⊗ₖ Y.Λ.bim.l pc) *
          freeL ((shoreKindCharts M).strCarrier [false]) Y.Λ.bim.l) := by
        rw [Matrix.mul_assoc Y.Λ.ψ, h4']
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hnat]; simp only [Matrix.mul_assoc]

/-- **The right cut at the junction reads the lift at the place** (as in Lemma 15.17(b), Step 6, (10a)). -/
theorem rightJunction_cut_place (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)
    (hpc : IsPlace M bundleSort pc) :
    liftPastLegInv Y * bundlePass Y [true] =
      liftPastLegInv Y * bundlePass Y [true] *
        (Y.Λ.bim.l pc ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ)) := by
  have h3 := (Y.isPass [true]).2.2.1 pc
  have hnat := freeR_natural (F := shoreFamily M) (Yt := strType q [true]) (r := Y.Λ.bim.r) (r' := Y.Λ.bim.r)
    (Y.Λ.bim.l pc) (fun η => Y.Λ.bim.comm pc η)
  unfold liftPastLegInv
  rw [liftPastLegInv_pass_cut]
  calc Y.Λ.φᴴ * Y.R [true] * freeR (strType q [true]) Y.Λ.bim.r
      = Y.Λ.φᴴ * (legMs (q := q) bundleSort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R [true] *
          freeR (strType q [true]) Y.Λ.bim.r := by rw [phi_adj_cut Y hpc]
    _ = Y.Λ.φᴴ * Y.R [true] * ((Y.Λ.bim.l pc ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) bundleSort ×
          strType q [true]) (CodeFamily.Tup (shoreFamily M) bundleSort × strType q [true]) ℂ)) *
          freeR (strType q [true]) Y.Λ.bim.r) := by
        rw [Matrix.mul_assoc Y.Λ.φᴴ, ← h3]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [← hnat]; simp only [Matrix.mul_assoc]

/-- The right action of a point of `𝒪` on the column of a point after the inverse passage. -/
theorem adjRight_point_insHR (T : List Bool) (g h : G) :
    adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier T) (Pi.single g 1) *
      (((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort)ᴴ * insHR (strType q T) h) =
    if g = h then ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort)ᴴ *
      insHR (strType q T) h else 0 := by
  have hM := shoreFamily_mixedLiteral (M := M)
  rw [adjRight_eq_conj, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ (_ᴴ),
    framePassage_mul_adj, Matrix.one_mul, ← insHR_proj hM, Matrix.mul_assoc, insHR_gram]
  split_ifs with e
  · subst e; rw [Matrix.mul_one]
  · rw [Matrix.mul_zero, Matrix.mul_zero]

/-- The lists of a carrier read back from a point: `∑_g (c^{-1}(· ⊗ e_{g₀}))((g, s), s') = δ(s, s')`. -/
theorem sum_framePassage_insHR {Yt : Type} [Fintype Yt] [DecidableEq Yt] (Pc : (shoreFamily M).Carrier Yt) (g₀ : G)
    (s s' : Yt) :
    ∑ g : G, (((shoreFamily M).framePassage Pc bundleSort)ᴴ * insHR Yt g₀) (g, s) s' = if s = s' then 1 else 0 := by
  have e := congrFun (congrFun (framePassage_unitIns (F := shoreFamily M) (sort := bundleSort) Yt Pc) (s', g₀)) s
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, unitIns, unitInsR, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
  have hx : ∀ g, (((shoreFamily M).framePassage Pc bundleSort)ᴴ * insHR Yt g₀) (g, s) s' =
      star ((shoreFamily M).framePassage Pc bundleSort (s', g₀) (g, s)) := by
    intro g
    rw [Matrix.mul_apply, Finset.sum_eq_single (s', g₀)]
    · simp [insHR, Matrix.conjTranspose_apply]
    · rintro ⟨y, h⟩ _ hne
      simp only [insHR, Matrix.of_apply]
      rw [if_neg, mul_zero]
      rintro ⟨rfl, rfl⟩
      exact hne rfl
    · simp
  simp_rw [hx]
  rw [← star_sum, e]
  by_cases h : s = s'
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **The lift carried back past `Vᵛ` twice and cut at a point place is `X_{g₀} ⊗ v^*`**: with the corner map `v` an
isometry onto `l(p) X^♮` and the cut passage `ψ R^* (1 ⊗ v) H = H` of the leg `H`. -/
theorem leftJunction_point (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)
    (hpc : IsPlace M bundleSort pc) (hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc) (v : Matrix Y.Λ.L Xo ℂ) (g₀ : G)
    (hg₀ : pc = Pi.single g₀ 1)
    (hoff : ∀ g, g ≠ g₀ → Y.Λ.bim.l (Pi.single g 1) * v = 0) (hl0 : Y.Λ.bim.l (Pi.single g₀ 1) * v = v)
    (hWW : v * vᴴ = Y.Λ.bim.l pc)
    (hcut1 : Y.Λ.ψ * ((Y.R [false])ᴴ * (((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ v) *
      (legHs (shoreKindCharts M) bundleSort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)))) =
      legHs (shoreKindCharts M) bundleSort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) :
    liftPastDual Y * (bundlePass Y [false])ᴴ =
      (((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier [false]) bundleSort)ᴴ *
        insHR (strType q [false]) g₀) ⊗ₖ vᴴ := by
  set X0 := ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier [false]) bundleSort)ᴴ *
    insHR (strType q [false]) g₀ with hX0
  have hQX : legHs (shoreKindCharts M) bundleSort pc * X0 = X0 := by
    rw [hg₀]
    exact (adjRight_point_insHR (M := M) [false] g₀ g₀).trans (if_pos rfl)
  have hfree : freeL ((shoreKindCharts M).strCarrier [false]) Y.Λ.bim.l *
      ((1 : Matrix (strType q [false]) (strType q [false]) ℂ) ⊗ₖ v) = X0 ⊗ₖ v := by
    rw [freeL, Matrix.sum_mul, Finset.sum_eq_single g₀]
    · rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      exact congrArg _ hl0
    · intro g _ hg
      rw [← Matrix.mul_kronecker_mul]
      rw [show Y.Λ.bim.l (bpt g) * v = 0 from hoff g hg, Matrix.kronecker_zero]
    · simp
  have h1 : liftPastDual Y * (bundlePass Y [false])ᴴ *
      ((1 : Matrix (strType q [false]) (strType q [false]) ℂ) ⊗ₖ v) = X0 ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
    rw [liftPastDual_passDual_cut Y, Matrix.mul_assoc, hfree]
    rw [show X0 ⊗ₖ v = ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ v) *
        (legHs (shoreKindCharts M) bundleSort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (X0 ⊗ₖ (1 : Matrix Xo Xo ℂ)) by
      rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQX, Matrix.mul_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one]]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Y.Λ.ψ, hcut1, ← Matrix.mul_kronecker_mul, hQX, Matrix.mul_one]
  rw [leftJunction_cut_place Y hpc hlr, ← hWW,
    show (1 : Matrix (strType q [false]) (strType q [false]) ℂ) ⊗ₖ (v * vᴴ) =
      ((1 : Matrix (strType q [false]) (strType q [false]) ℂ) ⊗ₖ v) *
        ((1 : Matrix (strType q [false]) (strType q [false]) ℂ) ⊗ₖ vᴴ) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    ← Matrix.mul_assoc, h1, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **The lift carried past `V` and back by `φ^*` at a point place is `v^* ⊗ ι_{g₀}`**: with the corner map `v` an
isometry onto `l(p) X^♮` and the passage `R (r(p) ⊗ M) = φ (v^* ⊗ 1)` through the leg `M`. -/
theorem rightJunction_point (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)
    (hpc : IsPlace M bundleSort pc) (v : Matrix Y.Λ.L Xo ℂ) (g₀ : G) (hg₀ : pc = Pi.single g₀ 1)
    (hr0 : Y.Λ.bim.r (Pi.single g₀ 1) * v = v) (hroff : ∀ g, g ≠ g₀ → Y.Λ.bim.r (Pi.single g 1) * v = 0)
    (hrp : Y.Λ.bim.r pc * v = v) (hvv : vᴴ * v = 1) (hWW : v * vᴴ = Y.Λ.bim.l pc)
    (hleg : Y.R [true] * (Y.Λ.bim.r pc ⊗ₖ legMs (q := q) bundleSort pc) =
      Y.Λ.φ * (vᴴ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ))) :
    liftPastLegInv Y * bundlePass Y [true] = vᴴ ⊗ₖ insH (strType q [true]) g₀ := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hfree : freeR (strType q [true]) Y.Λ.bim.r * (v ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ)) =
      v ⊗ₖ insH (strType q [true]) g₀ := by
    rw [freeR, Matrix.sum_mul, Finset.sum_eq_single g₀]
    · rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      exact congrArg (· ⊗ₖ insH (strType q [true]) g₀) hr0
    · intro g _ hg
      rw [← Matrix.mul_kronecker_mul]
      rw [show Y.Λ.bim.r (bpt g) * v = 0 from hroff g hg, Matrix.zero_kronecker]
    · simp
  have hPi : legMs (q := q) bundleSort pc * insH (strType q [true]) g₀ = insH (strType q [true]) g₀ := by
    rw [hg₀]
    show adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort (bpt g₀) * insH (strType q [true]) g₀ = _
    rw [← insH_proj hM, Matrix.mul_assoc, insH_gram, if_pos rfl, Matrix.mul_one]
  have hsplit : v ⊗ₖ insH (strType q [true]) g₀ =
      (Y.Λ.bim.r pc ⊗ₖ legMs (q := q) bundleSort pc) * (v ⊗ₖ insH (strType q [true]) g₀) := by
    rw [← Matrix.mul_kronecker_mul, hrp, hPi]
  have h1 : liftPastLegInv Y * bundlePass Y [true] *
      (v ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ)) =
      (1 : Matrix Xo Xo ℂ) ⊗ₖ insH (strType q [true]) g₀ := by
    unfold liftPastLegInv
    rw [liftPastLegInv_pass_cut Y, Matrix.mul_assoc, hfree, hsplit, ← Matrix.mul_assoc (Y.Λ.φᴴ * Y.R [true]),
      Matrix.mul_assoc Y.Λ.φᴴ, hleg, ← Matrix.mul_assoc Y.Λ.φᴴ, Y.Λ.φ_source, Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, hvv, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPi]
  rw [rightJunction_cut_place Y hpc, ← hWW,
    show (v * vᴴ) ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ) =
      (v ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ)) *
        (vᴴ ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    ← Matrix.mul_assoc, h1, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **The product over `𝒪` read through the corner map at a point place is the returning projection**:
`(1 ⊗ v^*) (M ⊗ 1) B (1 ⊗ v) = l(p) r(p) ⊗ 1` on `(𝒪 ⊗ V) ⊗ X`. -/
theorem corner_balance_point (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (v : Matrix Y.Λ.L Xo ℂ)
    (g₀ : G) (hg₀ : pc = Pi.single g₀ 1) (hvl : ∀ η, vᴴ * Y.Λ.bim.l η = η g₀ • vᴴ) (hvv : vᴴ * v = 1) :
    ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ vᴴ) *
      ((legMs (q := q) bundleSort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        balanceWith bundleSort (adjRight (shoreFamily M) bundleSort (KindCharts.strCarrier (shoreKindCharts M) [true]))
          Y.Λ.bim.l *
        ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ v)) =
      returning (shoreKindCharts M) bundleSort pc [true] ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  rw [balanceWith_bundle hM, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum]
  have hterm : ∀ g : G, ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ vᴴ) *
      ((legMs (q := q) bundleSort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        (adjRight (shoreFamily M) bundleSort (KindCharts.strCarrier (shoreKindCharts M) [true]) (bpt g) ⊗ₖ
          Y.Λ.bim.l (bpt g)) * ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ v)) =
      (bpt g g₀) • ((legMs (q := q) bundleSort pc *
        adjRight (shoreFamily M) bundleSort (KindCharts.strCarrier (shoreKindCharts M) [true]) (bpt g)) ⊗ₖ
          (1 : Matrix Xo Xo ℂ)) := by
    intro g
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc, hvl, Matrix.smul_mul, hvv, Matrix.kronecker_smul]
  simp_rw [hterm]
  rw [Finset.sum_eq_single g₀ (fun g _ hg => by
      rw [show bpt g g₀ = 0 from Pi.single_eq_of_ne (Ne.symm hg) _, zero_smul]) (by simp),
    show bpt g₀ g₀ = 1 from Pi.single_eq_same _ _, one_smul]
  rw [hg₀]
  rfl

end Point

section JunctionAtPlace

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false]

include lxfer in
/-- **The lift at the junction, cut from either side, leaves the other leg alone** (Lemma 15.17(b), Step 6, (10a)),
for the lift of an object of grade zero at a place of the lists of one label of each side: summed over the lists, the
lift carried back past `Vᵛ` and then past `Vᵛ` and cut at the place is `δ(c, v) κ`, and the lift carried past `V` and
back by `φ^*` is `δ(c, w) κ`, with the one map `κ = v^*` of the corner. -/
theorem junction_cut_local_lifted (hpc : IsPlace M bundleSort pc)
    {X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))} (Y : Lifted X) :
    ∃ κ : Matrix X.Xo Y.Λ.L ℂ,
      (∀ x (c v : Fin q) m, ∑ g, (liftPastDual Y * (bundlePass Y [false])ᴴ) ((g, (c, ())), x) ((v, ()), m) =
        if c = v then κ x m else 0) ∧
      (∀ x (c w : Fin q) m, ∑ g, (liftPastLegInv Y * bundlePass Y [true]) (x, (g, (c, ()))) (m, (w, ())) =
        if c = w then κ x m else 0) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  obtain ⟨c₀, hc, hgram, hpp, -, -, -, -, -⟩ := place_data (n := 0) hpc
  have hk : ∀ T, CutKeeps d X.word X.incl (finePassOf ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T))
      (returning (shoreKindCharts M) bundleSort pc T) :=
    fun T => X.cutKeepsAt xfer conj keep ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T)
  set cp : ∀ T : List Bool, Matrix (((shoreFamily M).Tup bundleSort × strType q T) × X.Xo)
      (X.Xo × ((shoreFamily M).Tup bundleSort × strType q T)) ℂ :=
    fun T => cutComp d X.word X.incl (finePassOf ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T))
      (returning (shoreKindCharts M) bundleSort pc T) with hcp
  have hcut : ∀ T, cp T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc T) = cp T := by
    intro T
    simp only [hcp, cutComp, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      (returning_place_facts hpc T).1]
  have hU : ∀ T, (cp T)ᴴ * cp T = (1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc T ∧
      cp T * (cp T)ᴴ = returning (shoreKindCharts M) bundleSort pc T ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ) :=
    fun T => cutComp_unitary_at X.iso ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) T) (hk T)
  have hpadT : ∀ T, X.pass T = cp (padded T) := fun T => rfl
  have hJ : ∀ T T' : List Bool, cp (T ++ T') * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ junctionCut M bundleSort pc T T') =
      (junctionCut M bundleSort pc T T' ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * successiveCarrierPassage (cp T) (cp T') :=
    fun T T' => cutComp_junction hpc (Corner.bothSides_passesJunctionsAtPlace M xfer roots conj keep positive d bundleSort hpc)
      X.iso T T' (hk T)
  have hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc :=
    (Corner.bothSides_rule_L3 M lxfer xfer roots conj keep positive d hpc Y).2.2.1
  have hj : cp (padded []) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ cornerCut M bundleSort pc) =
      (cornerCut M bundleSort pc ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * successiveCarrierPassage (cp [true]) (cp [false]) :=
    hJ [true] [false]
  have hpad : X.pass [] = cp (padded []) *
      ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc (padded [])) := by
    rw [hpadT, hcut]
  have hC : (cp [true] * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true])) *
      (cp [true] * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true]))ᴴ =
      returning (shoreKindCharts M) bundleSort pc [true] ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ) := by
    rw [hcut]; exact (hU [true]).2
  have hC' : (cp [true] * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true]))ᴴ *
      (cp [true] * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true])) =
      (1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true] := by
    rw [hcut]; exact (hU [true]).1
  obtain ⟨h1, h2, -, -⟩ := placeIso_corner hpc Y cp hj hpad hC hC' c₀ hc hgram hlr
  set v := Y.Λ.bim.l pc * cornerW Y c₀ (cp [false]) with hvdef
  have hv : Y.Λ.bim.l pc * v = v := by
    rw [hvdef, ← Matrix.mul_assoc, ← (Y.Λ.bim.isLeftActionOf).mul, hpp]
  obtain ⟨g₀, hg₀⟩ := place_eq_single (M := M) hpc
  obtain ⟨hoff, hvv, hWW, hlv, hvl, hrv⟩ := place_corner_facts Y v g₀ hg₀ hv hlr h1 h2
  have hpg : pc g₀ = 1 := by rw [hg₀]; simp
  have hlp : Y.Λ.bim.l pc = Y.Λ.bim.l (Pi.single g₀ 1) := congrArg _ hg₀
  have hrp : Y.Λ.bim.r pc = Y.Λ.bim.r (Pi.single g₀ 1) := congrArg _ hg₀
  have hpg : pc g₀ = 1 := by rw [hg₀]; simp
  have hl0 : Y.Λ.bim.l (Pi.single g₀ 1) * v = v := by rw [hlv, Pi.single_eq_same, one_smul]
  have hr0 : Y.Λ.bim.r (Pi.single g₀ 1) * v = v := by rw [hrv, if_pos rfl]
  have hroff : ∀ g, g ≠ g₀ → Y.Λ.bim.r (Pi.single g 1) * v = 0 := fun g hg => by rw [hrv, if_neg hg]
  have hrp : Y.Λ.bim.r pc * v = v := by rw [← hlr, hv]
  have hvr : vᴴ * Y.Λ.bim.r pc = vᴴ := by rw [← hlr, hvl, hpg, one_smul]
  have hPη : ∀ η, adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort η * legMs (q := q) bundleSort pc =
      η g₀ • legMs (q := q) bundleSort pc := by
    intro η
    rw [← adjLeft_mul, frameProd_bundleSort hM]
    have e : (fun z => η z * pc z) = η g₀ • pc := by
      funext z
      rw [hg₀]
      by_cases hz : z = g₀
      · subst hz; simp
      · simp [hz]
    rw [e]
    ext p p'
    simp only [adjLeft, listLeft, leftMulM, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hφ := phi_cut_corner hpc Y cp hj hpad hC c₀ hc hgram
  rw [hcut] at hφ
  have hφQ : Y.Λ.φ * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true]) =
      (legMs (q := q) bundleSort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        balanceWith bundleSort (adjRight (shoreFamily M) bundleSort (KindCharts.strCarrier (shoreKindCharts M) [true]))
          Y.Λ.bim.l * ((1 : Matrix Gm Gm ℂ) ⊗ₖ v) * cp [true] := by
    rw [← hφ, Matrix.mul_assoc, (hU [true]).1]
  have hphi1 : ((1 : Matrix Gm Gm ℂ) ⊗ₖ vᴴ) *
      (Y.Λ.φ * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [true])) = cp [true] := by
    rw [hφQ, ← Matrix.mul_assoc, corner_balance_point Y v g₀ hg₀ hvl hvv]
    exact cut_out (returning_place_facts hpc [true]).1 (hU [true]).2
  have hleg := leg_pass hpc Y cp hcut (fun T => (hU T).2) hpadT hJ v g₀ hphi1 hvl hvr hPη
  have hcut1 := dualLeg_cut_one hpc Y v
    (dualLeg_pass_corner hpc Y cp hcut (fun T => (hU T).2) hpadT hJ hlr c₀ hc hgram)
  refine ⟨vᴴ, fun x c w m => ?_, fun x c w m => ?_⟩
  · rw [leftJunction_point Y hpc hlr v g₀ hg₀ hoff hl0 hWW hcut1]
    simp only [Matrix.kroneckerMap_apply]
    rw [← Finset.sum_mul, sum_framePassage_insHR]
    by_cases h : c = w
    · subst h; simp
    · simp only [h, if_false]
      simp
      intro he
      exact absurd (congrArg Prod.fst he) h
  · rw [rightJunction_point Y hpc v g₀ hg₀ hr0 hroff hrp hvv hWW hleg]
    simp only [Matrix.kroneckerMap_apply, insH, Matrix.of_apply]
    rw [Finset.sum_eq_single g₀ (fun g _ hg => by simp [hg]) (by simp)]
    by_cases h : c = w
    · subst h; simp
    · simp only [h, if_false]
      simp
      intro he
      exact absurd (congrArg Prod.fst he) h

include lxfer in
/-- **The lift at the junction, cut from either side, at the lift of a bundle** (Lemma 15.17(b), Step 6, (10a)):
`junction_cut_local_lifted` at the lift `B.base` of a bundle, for instance that of the pairs of loops. -/
theorem junction_cut_local_bundle (hpc : IsPlace M bundleSort pc)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) :
    ∃ κ : Matrix B.X.Xo B.base.Λ.L ℂ,
      (∀ x (c v : Fin q) m, ∑ g, (liftPastDual B.base * (bundlePass B.base [false])ᴴ) ((g, (c, ())), x) ((v, ()), m) =
        if c = v then κ x m else 0) ∧
      (∀ x (c w : Fin q) m, ∑ g, (liftPastLegInv B.base * bundlePass B.base [true]) (x, (g, (c, ()))) (m, (w, ())) =
        if c = w then κ x m else 0) :=
  junction_cut_local_lifted M lxfer xfer roots conj keep positive d hpc B.base

end JunctionAtPlace


end SymPlGH.Paper.Section15Steps
