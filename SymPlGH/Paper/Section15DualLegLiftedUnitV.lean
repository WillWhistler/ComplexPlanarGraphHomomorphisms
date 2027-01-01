module

public import SymPlGH.Paper.Section15SecondWireBundleW
public import SymPlGH.Paper.Section15SecondWireInstances
public import SymPlGH.Paper.Section15DualLegActFrame
public import SymPlGH.Paper.Section15BundlesLabelsActUnit
public import SymPlGH.Paper.Section15SecondWireActString

/-!
# Lemma 15.68 for `J′`: the lifted unit carried past `V`

Lemma 15.68 (the unit acts as the identity, for the action on `V Vᵛ`), Lemma 15.43, (L2), (L3); Lemma 15.17(a).

Let `u : 𝒩 → X^♮` be the lift of a vector `v` of the object (L2), and `w = placeCutV` the insertion of the object into
its lift at the place, for the map `W` of rule (L3). Cutting `u` by the place, `l(p_c) u = w (w^* u)`, and `w^* u` is
supported on the place; reading the passage of the lift through `Vᵛ` on `u` in two ways, through `ψ` (where `u` is
the lift of `v`) and through the passage `R_{X,Vᵛ}`, which the lift of `v` passes and which is the cut passage `c` of
the object on the range of `w`, gives `w^* u = v ⊗ p_cᵀ` (`placeCutV_adj_liftedVector`). Hence the lift carried past
`V` and cut at the place reads `u ⊗ 1` as `v` beside the cut `r(p_c)` of `𝒩 ⊗ V`
(`psiV_liftedVector`, `liftPastV_liftedVector`).

For a bundle with the map `W` of its rule (L3) (`bundlePlaceW`) this holds for the lift of `ι^* 𝟙`
(`bundle_liftPastV_liftedUnit`), and the action read through the lift carried past `V` sends the lifted unit to the
action of `ι^* 𝟙` (`bundle_pairActV_liftedUnit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Lift

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {M : pair.ShoreMatrices C finite S.charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "Gh" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false]
local notation "Gm" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [true]
local notation "QW" => returning (shoreKindCharts M) bundleSort pc [false]
local notation "Qh" => legHs (shoreKindCharts M) bundleSort pc

variable {Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX}
  {W : Matrix Y.Λ.L (CodeFamily.Tup (shoreFamily M) bundleSort × Xo) ℂ}
  (hpc : IsPlace M bundleSort pc)
  (hW1 : Wᴴ * W = listLeft (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix Xo Xo ℂ))
  (hW2 : W * Wᴴ = Y.Λ.bim.l pc)
  (hW3 : ∀ η, W * (listLeft (shoreFamily M) bundleSort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) = Y.Λ.bim.l η * W)

include hpc hW1 in
/-- **The insertion at the place is an isometry**: `w^* w = 1`. -/
theorem placeCutV_adj_self : (placeCutV Y W)ᴴ * placeCutV Y W = 1 := by
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  unfold placeCutV
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW1]
  ext x x'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    listLeft_bundle_apply, Matrix.one_apply, Fintype.sum_prod_type, hc₀, Pi.single_apply]
  by_cases h : x = x' <;> simp [h, Finset.sum_ite_eq', Finset.sum_ite_eq, ite_and, eq_comm]

include hpc hW1 hW2 hW3 in
/-- `w^* l(p_c) = w^*`. -/
theorem placeCutV_adj_lpc : (placeCutV Y W)ᴴ * Y.Λ.bim.l pc = (placeCutV Y W)ᴴ := by
  rw [← placeCutV_mul_adj hpc hW1 hW2 hW3, ← Matrix.mul_assoc, placeCutV_adj_self hpc hW1, Matrix.one_mul]

include hpc hW1 hW2 hW3 in
/-- **A map commuting with the left actions, cut by the place, factors through the insertion at the place**:
`l(p_c) u = w (w^* u)`, and `w^* u` is supported on the place. -/
theorem lpc_mul_eq_placeCutV {u : Matrix Y.Λ.L G ℂ}
    (hul : ∀ η, u * listLeft (shoreFamily M) bundleSort η = Y.Λ.bim.l η * u) :
    Y.Λ.bim.l pc * u = placeCutV Y W * ((placeCutV Y W)ᴴ * u) ∧
      (placeCutV Y W)ᴴ * u = (placeCutV Y W)ᴴ * u * listLeft (shoreFamily M) bundleSort pc := by
  refine ⟨by rw [← Matrix.mul_assoc, placeCutV_mul_adj hpc hW1 hW2 hW3], ?_⟩
  rw [Matrix.mul_assoc, hul, ← Matrix.mul_assoc, placeCutV_adj_lpc hpc hW1 hW2 hW3]

/-- The insertion of a vector `v` of the object beside `𝒩 ⊗ Vᵛ`. -/
abbrev vecBesideH (v : Xo → ℂ) : Matrix (Gh × Xo) Gh ℂ :=
  Matrix.of fun (p : Gh × Xo) (h : Gh) => (if p.1 = h then (1 : ℂ) else 0) * v p.2

theorem kron_one_vecBesideH (v : Xo → ℂ) (A : Matrix Gh Gh ℂ) :
    (A ⊗ₖ (1 : Matrix Xo Xo ℂ)) * vecBesideH (M := M) v = vecBesideH (M := M) v * A := by
  ext ⟨h, x⟩ h'
  rw [Matrix.mul_apply, Finset.sum_eq_single (h', x), Matrix.mul_apply, Finset.sum_eq_single h]
  · simp [Matrix.kroneckerMap_apply]
    ring
  · intro b _ hb
    simp [Ne.symm hb]
  · simp
  · rintro ⟨b₁, b₂⟩ _ hb
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases h1 : b₁ = h'
    · subst h1
      have h2 : x ≠ b₂ := fun e => hb (by rw [e])
      simp [h2]
    · simp [h1]
  · simp

/-- The selection `(g, h) ↦ h`. -/
abbrev selH : Matrix (G × Gh) Gh ℂ := Matrix.of fun (p : G × Gh) (h : Gh) => if p.2 = h then (1 : ℂ) else 0

theorem one_kron_selH (A : Matrix Gh Gh ℂ) :
    ((1 : Matrix G G ℂ) ⊗ₖ A) * selH (M := M) = selH (M := M) * A := by
  ext ⟨g, h⟩ h'
  rw [Matrix.mul_apply, Finset.sum_eq_single (g, h'), Matrix.mul_apply, Finset.sum_eq_single h]
  · simp [Matrix.kroneckerMap_apply]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp
  · rintro ⟨b₁, b₂⟩ _ hb
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases h1 : b₂ = h'
    · subst h1
      have h2 : g ≠ b₁ := fun e => hb (by rw [e])
      simp [h2]
    · simp [h1]
  · simp

include hpc in
/-- The cut of `𝒩 ⊗ Vᵛ` returning to the place commutes with the product over `𝒩` of the lists and `𝒩 ⊗ Vᵛ`. -/
theorem balance_QW_comm {L : Type} [Fintype L] [DecidableEq L] (r : (G → ℂ) → Matrix L L ℂ) :
    balanceWith bundleSort r (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) *
        ((1 : Matrix L L ℂ) ⊗ₖ QW) =
      ((1 : Matrix L L ℂ) ⊗ₖ QW) *
        balanceWith bundleSort r (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) := by
  have hQd : QW = adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * Qh := rfl
  have hll : ∀ η η', adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort η *
      adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort η' =
      adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort η' *
        adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort η := by
    intro η η'
    unfold adjLeft
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    congr 1
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [listLeft_bundle_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    by_cases h : j = i
    · subst h; simp [mul_comm]
    · simp [h]
  have hcomm : ∀ η, adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort η * QW =
      QW * adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort η := by
    intro η
    rw [hQd, ← Matrix.mul_assoc, hll, Matrix.mul_assoc, Matrix.mul_assoc,
      adjLeft_adjRight_comm (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]) η pc]
  unfold balanceWith
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, hcomm]

variable (hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc)

include hpc hW1 hW2 hW3 hlr in
/-- **`ψ` reads the insertion at the place only on the cut of `𝒩 ⊗ Vᵛ` returning to the place**:
`ψ (w ⊗ 1) = ψ (w ⊗ 1) (1 ⊗ Q)`. -/
theorem psi_placeCutV_cut :
    Y.Λ.ψ * (placeCutV Y W ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      Y.Λ.ψ * (placeCutV Y W ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  have hl : Y.Λ.bim.l pc * placeCutV Y W = placeCutV Y W := by
    rw [← placeCutV_mul_adj hpc hW1 hW2 hW3, Matrix.mul_assoc, placeCutV_adj_self hpc hW1, Matrix.mul_one]
  have hB : balanceWith bundleSort Y.Λ.bim.r (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) *
      (placeCutV Y W ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      placeCutV Y W ⊗ₖ adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc := by
    rw [balanceWith_bundle hM, Matrix.sum_mul]
    have e : ∀ g : G, (Y.Λ.bim.r (bpt g) ⊗ₖ adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort (bpt g)) *
        (placeCutV Y W ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
        if g = c₀ then placeCutV Y W ⊗ₖ adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc else 0 := by
      intro g
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      conv_lhs => rw [← hl, hlr, ← Matrix.mul_assoc]
      have k := rightAct_single_mul hM Y.Λ.bim.isRightActionOf g c₀
      have e1 : Y.Λ.bim.r pc = Y.Λ.bim.r (bpt c₀) := congrArg _ hc₀
      rw [e1, k]
      by_cases hg : g = c₀
      · subst hg
        rw [if_pos rfl, if_pos rfl, ← e1, ← hlr, hl]
        congr 1
        exact congrArg _ hc₀.symm
      · rw [if_neg hg, if_neg hg, Matrix.zero_mul, Matrix.zero_kronecker]
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  obtain ⟨-, hQi, -⟩ := isPlace_legs hpc
  have hQh := ((isPlace_facts hpc).2.1 _ ((shoreKindCharts M).strCarrier [false])).2
  have hψc := Y.Λ.psi_cut_right hQh hQi
  have hQd : QW = adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * Qh := rfl
  have hψ1 : Y.Λ.ψ * (placeCutV Y W ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      Y.Λ.ψ * (placeCutV Y W ⊗ₖ QW) := by
    conv_lhs => rw [← psi_balance hpc Y, Matrix.mul_assoc, hB, ← hψc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
    rw [hQd, ← adjLeft_adjRight_comm]
  rw [hψ1, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, (returning_place_facts hpc [false]).1]

include hpc hW1 hW2 hW3 hlr in
/-- **The lift of a vector read through `ψ`, at the insertion of the place** (Lemma 15.43, (L2), (L3)): for the lift `u`
of `v` and `ψ (w ⊗ 1)(1 ⊗ Q) = (Q ⊗ 1) c`, `(Q ⊗ 1) c (w^* u ⊗ 1) B 𝟙 = (1 ⊗ v) Q`. -/
theorem liftedVector_psi_read {v : Xo → ℂ} {u : Matrix Y.Λ.L G ℂ} (hu : IsLiftedVector Y v u)
    {cF : Matrix (Gh × Xo) (Xo × Gh) ℂ}
    (hpsi : Y.Λ.ψ * (placeCutV Y W ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW) =
      (QW ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cF) :
    (QW ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cF * (((placeCutV Y W)ᴴ * u) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        balanceWith bundleSort (listRight (shoreFamily M) bundleSort)
          (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) * selH (M := M) =
      vecBesideH (M := M) v * QW := by
  obtain ⟨hm, -, hq⟩ := hu
  obtain ⟨hLU, -⟩ := lpc_mul_eq_placeCutV hpc hW1 hW2 hW3 (fun η => (hm η).1)
  have hQd : QW = adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * Qh := rfl
  rw [← hpsi, ← psi_placeCutV_cut hpc hW1 hW2 hW3 hlr, Matrix.mul_assoc Y.Λ.ψ, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, ← hLU,
    show (Y.Λ.bim.l pc * u) ⊗ₖ (1 : Matrix Gh Gh ℂ) =
      (Y.Λ.bim.l pc ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (u ⊗ₖ (1 : Matrix Gh Gh ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    ← Matrix.mul_assoc, Y.Λ.ψ_left pc]
  simp only [Matrix.mul_assoc] at hq ⊢
  rw [hq, ← Matrix.mul_assoc, kron_one_vecBesideH, Matrix.mul_assoc, ← hQd]

/-- The selection `(h, g) ↦ h`. -/
abbrev selRH : Matrix (Gh × G) Gh ℂ := Matrix.of fun (p : Gh × G) (x : Gh) => if p.1 = x then (1 : ℂ) else 0

include hpc hW1 hW3 in
/-- **The cut of the lift at the place, read through the insertion at the place, beside `𝒩 ⊗ Vᵛ`**:
`(1 ⊗ w^*) B (1 ⊗ w) = r(p_c) ⊗ 1`. -/
theorem placeCutV_balance_read :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ (placeCutV Y W)ᴴ) *
        balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]))
          Y.Λ.bim.l * ((1 : Matrix Gh Gh ℂ) ⊗ₖ placeCutV Y W) = Qh ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  rw [balanceWith_bundle hM, Matrix.mul_sum, Matrix.sum_mul]
  have e : ∀ g : G, ((1 : Matrix Gh Gh ℂ) ⊗ₖ (placeCutV Y W)ᴴ) *
      (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]) (bpt g) ⊗ₖ
        Y.Λ.bim.l (bpt g)) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ placeCutV Y W) =
      (pc g) • (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]) (bpt g) ⊗ₖ
        (1 : Matrix Xo Xo ℂ)) := by
    intro g
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      placeCutV_adj_l hpc hW1 hW3 g, Matrix.kronecker_smul]
  simp only [e]
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  rw [Finset.sum_eq_single c₀ (fun g _ hg => by rw [hc₀, Pi.single_apply, if_neg hg, zero_smul]) (by simp),
    hc₀, Pi.single_apply, if_pos rfl, one_smul]

include hpc hW1 hW2 hW3 in
/-- **The lift of a vector read through the passage through `Vᵛ`, at the insertion of the place** (Lemma 15.43, (L2),
(L3)): the lift `u` passes `Vᵛ` (L2), and the passage of the lift, on the range of `w`, is the cut passage `c` of the
object, so `(r(p_c) ⊗ 1) c (w^* u ⊗ 1) B 𝟙 = (l(p_c) ⊗ w^* u) B 𝟙 Q`. -/
theorem liftedVector_pass_read {u : Matrix Y.Λ.L G ℂ}
    (hul : ∀ η, u * listLeft (shoreFamily M) bundleSort η = Y.Λ.bim.l η * u)
    (hur : ∀ η, u * listRight (shoreFamily M) bundleSort η = Y.Λ.bim.r η * u)
    (hpass : LiftedVectorPasses Y u [false]) {cF : Matrix (Gh × Xo) (Xo × Gh) ℂ}
    (hspec : Y.R [false] * (balanceWith bundleSort Y.Λ.bim.r
        (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) *
        (placeCutV Y W ⊗ₖ (1 : Matrix Gh Gh ℂ))) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW) =
      balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]))
          Y.Λ.bim.l * ((1 : Matrix Gh Gh ℂ) ⊗ₖ placeCutV Y W) * cF) :
    (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cF * (((placeCutV Y W)ᴴ * u) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        balanceWith bundleSort (listRight (shoreFamily M) bundleSort)
          (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) * selH (M := M) =
      (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc ⊗ₖ ((placeCutV Y W)ᴴ * u)) *
        balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]))
          (listLeft (shoreFamily M) bundleSort) * selRH (M := M) * QW := by
  have hR := Y.isPass [false]
  have hRB : Y.R [false] * balanceWith bundleSort Y.Λ.bim.r
      (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) = Y.R [false] := by
    have k := fixed_of_partialIsometry (Y.R [false]) (by
      rw [hR.1]; exact balanceWith_idem Y.Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := bundleSort)))
    rw [← hR.1, ← Matrix.mul_assoc, k]
  set Bv := balanceWith bundleSort Y.Λ.bim.r (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) with hBv
  set Bl := balanceWith bundleSort (listRight (shoreFamily M) bundleSort)
    (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) with hBl
  set pl := placeCutV Y W with hpl
  set Y' := plᴴ * u with hY'
  have hBv2 : Bv * Bv = Bv :=
    balanceWith_idem Y.Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := bundleSort))
  have hLU := (lpc_mul_eq_placeCutV hpc hW1 hW2 hW3 hul).1
  have hmap : (u ⊗ₖ (1 : Matrix Gh Gh ℂ)) * Bl = Bv * (u ⊗ₖ (1 : Matrix Gh Gh ℂ)) :=
    balanceWith_mapL_free bundleSort (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) u hur
  have hlB : (Y.Λ.bim.l pc ⊗ₖ (1 : Matrix Gh Gh ℂ)) * Bv = Bv * (Y.Λ.bim.l pc ⊗ₖ (1 : Matrix Gh Gh ℂ)) :=
    balanceWith_commute_left (fun η => Y.Λ.bim.comm pc η)
  have hRl := hR.2.2.1 pc
  have hQB := balance_QW_comm hpc (listRight (shoreFamily M) bundleSort)
  have hswap : ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW) * (Y' ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (Y' ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix G G ℂ) ⊗ₖ QW) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  have hpY : (pl ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (Y' ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (Y.Λ.bim.l pc ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (u ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hLU]
  have key : Y.R [false] * (Bv * (pl ⊗ₖ (1 : Matrix Gh Gh ℂ))) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW) *
      ((Y' ⊗ₖ (1 : Matrix Gh Gh ℂ)) * Bl * selH (M := M)) =
      (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        (((1 : Matrix Gh Gh ℂ) ⊗ₖ u) * balanceWith bundleSort
          (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false])) (listLeft (shoreFamily M) bundleSort) *
          selRH (M := M)) * QW := by
    have hp : Y.R [false] * (u ⊗ₖ (1 : Matrix Gh Gh ℂ)) * selH (M := M) =
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ u) * balanceWith bundleSort
          (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false])) (listLeft (shoreFamily M) bundleSort) *
          selRH (M := M) := hpass
    rw [← hp]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW), hswap, Matrix.mul_assoc (Y' ⊗ₖ _),
      ← Matrix.mul_assoc ((1 : Matrix G G ℂ) ⊗ₖ QW), ← hQB, Matrix.mul_assoc Bl, one_kron_selH,
      ← Matrix.mul_assoc (pl ⊗ₖ _), hpY, Matrix.mul_assoc, ← Matrix.mul_assoc Bv, ← hlB, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Y.R [false]), hRl, Matrix.mul_assoc, ← Matrix.mul_assoc (u ⊗ₖ _) Bl, hmap,
      Matrix.mul_assoc Bv, ← Matrix.mul_assoc Bv, hBv2, ← Matrix.mul_assoc (Y.R [false]), hRB]
  rw [hspec] at key
  have h2 := congrArg (fun Z => ((1 : Matrix Gh Gh ℂ) ⊗ₖ plᴴ) * Z) key
  simp only at h2
  have hB := placeCutV_balance_read hpc hW1 hW3
  rw [← hpl] at hB
  have hl : ((1 : Matrix Gh Gh ℂ) ⊗ₖ plᴴ) *
      ((adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ u)) =
      adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc ⊗ₖ Y' := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
  have hBX : ∀ {E : Type} [Fintype E] (X : Matrix (Gh × Xo) E ℂ), ((1 : Matrix Gh Gh ℂ) ⊗ₖ plᴴ) *
      (balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]))
        Y.Λ.bim.l * (((1 : Matrix Gh Gh ℂ) ⊗ₖ pl) * X)) = (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ)) * X := by
    intro E _ X
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hB]
  have hlX : ∀ {E : Type} [Fintype E] (X : Matrix (Gh × G) E ℂ), ((1 : Matrix Gh Gh ℂ) ⊗ₖ plᴴ) *
      ((adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        (((1 : Matrix Gh Gh ℂ) ⊗ₖ u) * X)) =
      (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc ⊗ₖ Y') * X := by
    intro E _ X
    rw [← hl]
    simp only [Matrix.mul_assoc]
  simp only [Matrix.mul_assoc] at h2 ⊢
  rw [hBX, hlX] at h2
  exact h2

omit [DecidableEq Xo] in
theorem mul_listLeft_bundle_apply (A : Matrix Xo G ℂ) (η : G → ℂ) (x : Xo) (g : G) :
    (A * listLeft (shoreFamily M) bundleSort η) x g = A x g * η g := by
  rw [Matrix.mul_apply]
  simp only [listLeft_bundle_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

omit [DecidableEq Xo] in
theorem vecBesideH_mul_apply (v : Xo → ℂ) (A : Matrix Gh Gh ℂ) (h : Gh) (x : Xo) (h' : Gh) :
    (vecBesideH (M := M) v * A) (h, x) h' = v x * A h h' := by
  rw [Matrix.mul_apply, Finset.sum_eq_single h]
  · simp
  · intro b _ hb
    simp only [Matrix.of_apply, if_neg (Ne.symm hb), zero_mul]
  · simp

theorem kron_selR_apply (A : Matrix Gh Gh ℂ) (Z : Matrix Xo G ℂ) (h : Gh) (x : Xo) (h₁ : Gh) :
    ((A ⊗ₖ Z) * selRH (M := M)) (h, x) h₁ = A h h₁ * ∑ g, Z x g := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single h₁]
  · simp [Finset.mul_sum]
  · intro b _ hb
    simp only [Matrix.of_apply, if_neg hb, mul_zero, Finset.sum_const_zero]
  · simp

include hpc hW1 hW2 hW3 hlr in
/-- **The lift of a vector, read at the insertion of the place, is the vector at the place** (Lemma 15.43, (L2),
(L3)): for the lift `u` of `v`, passing `Vᵛ`, and the cut passage `c` of the object through `Vᵛ` given by `ψ` and by the
passage of the lift on the range of `w`, `w^* u = v ⊗ p_cᵀ`. -/
theorem placeCutV_adj_liftedVector (hQ : QW ≠ 0) {v : Xo → ℂ} {u : Matrix Y.Λ.L G ℂ}
    (hu : IsLiftedVector Y v u) (hpass : LiftedVectorPasses Y u [false]) {cF : Matrix (Gh × Xo) (Xo × Gh) ℂ}
    (hpsi : Y.Λ.ψ * (placeCutV Y W ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW) =
      (QW ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cF)
    (hspec : Y.R [false] * (balanceWith bundleSort Y.Λ.bim.r
        (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) *
        (placeCutV Y W ⊗ₖ (1 : Matrix Gh Gh ℂ))) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW) =
      balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]))
          Y.Λ.bim.l * ((1 : Matrix Gh Gh ℂ) ⊗ₖ placeCutV Y W) * cF) :
    (placeCutV Y W)ᴴ * u = Matrix.of fun (x : Xo) (g : G) => v x * pc g := by
  have hM := shoreFamily_mixedLiteral (M := M)
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  have hD := liftedVector_psi_read hpc hW1 hW2 hW3 hlr hu hpsi
  have hE := liftedVector_pass_read hpc hW1 hW2 hW3 (fun η => (hu.1 η).1) (fun η => (hu.1 η).2) hpass hspec
  have hY := (lpc_mul_eq_placeCutV hpc hW1 hW2 hW3 (fun η => (hu.1 η).1)).2
  set Y' := (placeCutV Y W)ᴴ * u with hY'
  have hQd : QW = adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * Qh := rfl
  have hidem : adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc *
      adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc =
      adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc :=
    ((isPlace_facts hpc).1 (strType q [false])).1
  have hYe : ∀ x g, Y' x g = if g = c₀ then Y' x c₀ else 0 := by
    intro x g
    have k := congrFun (congrFun hY x) g
    rw [mul_listLeft_bundle_apply, hc₀, Pi.single_apply] at k
    by_cases hg : g = c₀
    · subst hg; rw [if_pos rfl]
    · rw [if_neg hg, k, if_neg hg, mul_zero]
  have hterm : (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc ⊗ₖ Y') *
      balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]))
        (listLeft (shoreFamily M) bundleSort) = QW ⊗ₖ Y' := by
    rw [balanceWith_bundle hM, Matrix.mul_sum]
    have e : ∀ g : G, (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc ⊗ₖ Y') *
        (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]) (bpt g) ⊗ₖ
          listLeft (shoreFamily M) bundleSort (bpt g)) = if g = c₀ then QW ⊗ₖ Y' else 0 := by
      intro g
      rw [← Matrix.mul_kronecker_mul]
      have hYg : Y' * listLeft (shoreFamily M) bundleSort (bpt g) = if g = c₀ then Y' else 0 := by
        ext x g'
        rw [mul_listLeft_bundle_apply]
        simp only [bpt, Pi.single_apply]
        by_cases hg : g = c₀
        · subst hg
          rw [if_pos rfl]
          by_cases hg' : g' = g
          · rw [if_pos hg', mul_one]
          · rw [if_neg hg', mul_zero, hYe x g', if_neg hg']
        · rw [if_neg hg, Matrix.zero_apply]
          by_cases hg' : g' = g
          · rw [if_pos hg', mul_one, hYe x g', if_neg (fun h => hg (hg'.symm.trans h))]
          · rw [if_neg hg', mul_zero]
      rw [hYg]
      by_cases hg : g = c₀
      · subst hg
        rw [if_pos rfl, if_pos rfl, hQd]
        congr 2
        exact congrArg _ hc₀.symm
      · rw [if_neg hg, if_neg hg, Matrix.kronecker_zero]
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hEq : vecBesideH (M := M) v * QW = (QW ⊗ₖ Y') * selRH (M := M) * QW := by
    rw [← hD, ← hterm, hQd]
    have k := congrArg (fun Z => (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc ⊗ₖ
      (1 : Matrix Xo Xo ℂ)) * Z) hE
    simp only at k
    simp only [Matrix.mul_assoc] at k ⊢
    rw [← Matrix.mul_assoc _ (Qh ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc _ (_ ⊗ₖ Y'),
      ← Matrix.mul_kronecker_mul, hidem, Matrix.one_mul] at k
    exact k
  have hQQ : QW * QW = QW := (returning_place_facts hpc [false]).1
  have hent : ∀ x h h', v x * QW h h' = (∑ g, Y' x g) * QW h h' := by
    intro x h h'
    have k := congrFun (congrFun hEq (h, x)) h'
    rw [vecBesideH_mul_apply, Matrix.mul_apply] at k
    simp only [kron_selR_apply] at k
    rw [k]
    conv_rhs => rw [← hQQ, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨h, h', hhh⟩ : ∃ h h', QW h h' ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hQ (Matrix.ext hcon)
  have hv : ∀ x, v x = Y' x c₀ := by
    intro x
    have k := mul_right_cancel₀ hhh (hent x h h')
    rw [k, Finset.sum_eq_single c₀ (fun g _ hg => by rw [hYe x g, if_neg hg]) (by simp)]
  ext x g
  rw [Matrix.of_apply, hYe x g, hc₀, Pi.single_apply, hv x]
  by_cases hg : g = c₀ <;> simp [hg]

omit [DecidableEq Xo] in
theorem vecBesideM_mul_apply (v : Xo → ℂ) (A : Matrix Gm Gm ℂ) (m : Gm) (x : Xo) (m' : Gm) :
    ((Matrix.of fun (p : Gm × Xo) (h : Gm) => (if p.1 = h then (1 : ℂ) else 0) * v p.2) * A) (m, x) m' =
      v x * A m m' := by
  rw [Matrix.mul_apply, Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    simp only [Matrix.of_apply, if_neg (Ne.symm hb), zero_mul]
  · simp

theorem kron_selRM_apply (A : Matrix Gm Gm ℂ) (Z : Matrix Xo G ℂ) (m : Gm) (x : Xo) (m₁ : Gm) :
    ((A ⊗ₖ Z) * Matrix.of fun (p : Gm × G) (y : Gm) => if p.1 = y then (1 : ℂ) else 0) (m, x) m₁ =
      A m m₁ * ∑ g, Z x g := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single m₁]
  · simp [Finset.mul_sum]
  · intro b _ hb
    simp only [Matrix.of_apply, if_neg hb, mul_zero, Finset.sum_const_zero]
  · simp

include hpc hW1 hW2 hW3 hlr in
/-- **The lift carried past `V` and cut at the place, at a lifted vector** (Lemma 15.68 for `J′`; Lemma 15.43, (L2),
(L3)): for the lift `u` of `v`, passing `V` and `Vᵛ`, `ψ′ (u ⊗ 𝟙) = (1 ⊗ v) r(p_c)`, `r(p_c)` the cut of `𝒩 ⊗ V`. -/
theorem psiV_liftedVector (hQ : QW ≠ 0) {v : Xo → ℂ} {u : Matrix Y.Λ.L G ℂ}
    (hu : IsLiftedVector Y v u) (hpassT : LiftedVectorPasses Y u [true]) (hpass : LiftedVectorPasses Y u [false])
    {cF : Matrix (Gh × Xo) (Xo × Gh) ℂ}
    (hpsi : Y.Λ.ψ * (placeCutV Y W ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW) =
      (QW ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cF)
    (hspec : Y.R [false] * (balanceWith bundleSort Y.Λ.bim.r
        (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) *
        (placeCutV Y W ⊗ₖ (1 : Matrix Gh Gh ℂ))) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW) =
      balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]))
          Y.Λ.bim.l * ((1 : Matrix Gh Gh ℂ) ⊗ₖ placeCutV Y W) * cF) :
    psiV Y W * (u ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true])) =
      (Matrix.of fun (p : Gm × Xo) (m : Gm) => (if p.1 = m then (1 : ℂ) else 0) * v p.2) *
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc := by
  have hM := shoreFamily_mixedLiteral (M := M)
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  have hY := placeCutV_adj_liftedVector hpc hW1 hW2 hW3 hlr hQ hu hpass hpsi hspec
  have hR := Y.isPass [true]
  have hRB : Y.R [true] * balanceWith bundleSort Y.Λ.bim.r
      (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort) = Y.R [true] := by
    have k := fixed_of_partialIsometry (Y.R [true]) (by
      rw [hR.1]; exact balanceWith_idem Y.Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := bundleSort)))
    rw [← hR.1, ← Matrix.mul_assoc, k]
  have hmap : (u ⊗ₖ (1 : Matrix Gm Gm ℂ)) * balanceWith bundleSort (listRight (shoreFamily M) bundleSort)
      (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort) =
      balanceWith bundleSort Y.Λ.bim.r (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort) *
        (u ⊗ₖ (1 : Matrix Gm Gm ℂ)) :=
    balanceWith_mapL_free bundleSort (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort) u
      (fun η => (hu.1 η).2)
  have hU := balance_unitIns_eq hM (Y := strType q [true])
  have hsplit : u ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true]) =
      (u ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((1 : Matrix G G ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true])) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  set Bv := balanceWith bundleSort Y.Λ.bim.r (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort) with hBv
  set Bl := balanceWith bundleSort (listRight (shoreFamily M) bundleSort)
    (adjLeft (Y := strType q [true]) (shoreFamily M) bundleSort) with hBl
  set sel := Matrix.of (fun (p : G × Gm) (x : Gm) => if p.2 = x then (1 : ℂ) else 0) with hsel
  set uI := (1 : Matrix G G ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true]) with huI
  have hRu : Y.R [true] * (u ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true])) =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ u) * balanceWith bundleSort
        (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true])) (listLeft (shoreFamily M) bundleSort) *
        (Matrix.of fun (p : Gm × G) (y : Gm) => if p.1 = y then (1 : ℂ) else 0) := by
    rw [← hpassT, hsplit]
    calc Y.R [true] * ((u ⊗ₖ (1 : Matrix Gm Gm ℂ)) * uI)
        = Y.R [true] * Bv * ((u ⊗ₖ (1 : Matrix Gm Gm ℂ)) * uI) := by rw [hRB]
      _ = Y.R [true] * ((u ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (Bl * uI)) := by
          rw [← Matrix.mul_assoc (u ⊗ₖ _) Bl, hmap]; simp only [Matrix.mul_assoc]
      _ = Y.R [true] * ((u ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (Bl * sel)) := by rw [hU]
      _ = Y.R [true] * Bv * ((u ⊗ₖ (1 : Matrix Gm Gm ℂ)) * sel) := by
          rw [← Matrix.mul_assoc (u ⊗ₖ _) Bl, hmap]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hRB, Matrix.mul_assoc]
  rw [psiV, Matrix.mul_assoc, hRu]
  have hl : ((1 : Matrix Gm Gm ℂ) ⊗ₖ (placeCutV Y W)ᴴ) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ u) =
      (1 : Matrix Gm Gm ℂ) ⊗ₖ Matrix.of fun (x : Xo) (g : G) => v x * pc g := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hY]
  have hterm : ((1 : Matrix Gm Gm ℂ) ⊗ₖ Matrix.of fun (x : Xo) (g : G) => v x * pc g) *
      balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]))
        (listLeft (shoreFamily M) bundleSort) =
      adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
        Matrix.of fun (x : Xo) (g : G) => v x * pc g := by
    rw [balanceWith_bundle hM, Matrix.mul_sum]
    have e : ∀ g : G, ((1 : Matrix Gm Gm ℂ) ⊗ₖ Matrix.of fun (x : Xo) (g : G) => v x * pc g) *
        (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) (bpt g) ⊗ₖ
          listLeft (shoreFamily M) bundleSort (bpt g)) =
        if g = c₀ then adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc ⊗ₖ
          Matrix.of (fun (x : Xo) (g : G) => v x * pc g) else 0 := by
      intro g
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      have hYg : (Matrix.of fun (x : Xo) (g : G) => v x * pc g) * listLeft (shoreFamily M) bundleSort (bpt g) =
          if g = c₀ then Matrix.of (fun (x : Xo) (g : G) => v x * pc g) else 0 := by
        ext x g'
        rw [mul_listLeft_bundle_apply]
        simp only [Matrix.of_apply, bpt, hc₀, Pi.single_apply]
        by_cases hg : g = c₀ <;> by_cases hg' : g' = g <;> by_cases h3 : g' = c₀ <;> simp [hg, hg', h3] <;>
          simp_all
      rw [hYg]
      by_cases hg : g = c₀
      · subst hg
        rw [if_pos rfl, if_pos rfl]
        congr 2
        simpa [bpt] using hc₀.symm
      · rw [if_neg hg, if_neg hg, Matrix.kronecker_zero]
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, hterm]
  ext ⟨m, x⟩ m'
  rw [kron_selRM_apply, vecBesideM_mul_apply,
    Finset.sum_eq_single c₀ (fun g _ hg => by rw [Matrix.of_apply, hc₀, Pi.single_apply, if_neg hg, mul_zero])
      (by simp), Matrix.of_apply, hc₀, Pi.single_apply, if_pos rfl, mul_one, mul_comm]

include hpc hW1 hW2 hW3 hlr in
/-- **The lift carried past `V` on the free module, at a lifted vector**: `ψ̃′ (u ⊗ 1) = (1 ⊗ v) r(p_c)`. -/
theorem liftPastV_liftedVector (hQ : QW ≠ 0) {v : Xo → ℂ} {u : Matrix Y.Λ.L G ℂ}
    (hu : IsLiftedVector Y v u) (hpassT : LiftedVectorPasses Y u [true]) (hpass : LiftedVectorPasses Y u [false])
    {cF : Matrix (Gh × Xo) (Xo × Gh) ℂ}
    (hpsi : Y.Λ.ψ * (placeCutV Y W ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW) =
      (QW ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cF)
    (hspec : Y.R [false] * (balanceWith bundleSort Y.Λ.bim.r
        (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) *
        (placeCutV Y W ⊗ₖ (1 : Matrix Gh Gh ℂ))) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW) =
      balanceWith bundleSort (adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [false]))
          Y.Λ.bim.l * ((1 : Matrix Gh Gh ℂ) ⊗ₖ placeCutV Y W) * cF) :
    liftPastV Y W * (u ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ)) =
      (Matrix.of fun (p : Gm × Xo) (m : Gm) => (if p.1 = m then (1 : ℂ) else 0) * v p.2) *
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have h1 : ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true])) *
      (u ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ)) =
      u ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true]) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [liftPastV_eq, freeR_eq_freeRA hM, freeRA, ← Matrix.mul_assoc, psiV_balance_of, Matrix.mul_assoc, h1,
    psiV_liftedVector hpc hW1 hW2 hW3 hlr hQ hu hpassT hpass hpsi hspec]

end Lift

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
  (B₀ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [true]

include lxfer in
/-- **The lift of a bundle carried past `V` and cut at the place, at the lifted unit** (Lemma 15.68 for `J′`;
Lemma 15.43, (L2), (L3)): for the lift `u` of `ι^* 𝟙` and the map `W` of rule (L3), `ψ̃′ (u ⊗ 1) = (1 ⊗ ι^* 𝟙) r(p_c)`. -/
theorem bundle_liftPastV_liftedUnit (u : Matrix B₀.base.Λ.L G ℂ)
    (hu : IsLiftedVector B₀.base (B₀.X.inclᴴ *ᵥ fun _ => (1 : ℂ)) u) :
    liftPastV B₀.base (bundlePlaceW M xfer roots conj keep positive d hpc B₀) *
        (u ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ)) =
      (Matrix.of fun (p : Gm × B₀.X.Xo) (m : Gm) =>
        (if p.1 = m then (1 : ℂ) else 0) * (B₀.X.inclᴴ *ᵥ fun _ => (1 : ℂ)) p.2) *
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc := by
  have hR := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place M xfer roots conj keep positive
  have h39 := Corner.finePasses39_bothSides M xfer roots conj keep positive d hR hC bundleSort hpc
  have hpT : LiftedVectorPasses B₀.base u [true] := liftedVectorPasses_gradeZero xfer conj keep hpc h39 B₀.base [true] u hu
  have hpF : LiftedVectorPasses B₀.base u [false] := liftedVectorPasses_gradeZero xfer conj keep hpc h39 B₀.base [false] u hu
  obtain ⟨hW1, hW2, hW3, hW4⟩ := bundlePlaceW_spec M xfer roots conj keep positive d lxfer hpc B₀
  exact liftPastV_liftedVector hpc hW1 hW2 hW3 (bundle_place_lr M xfer roots conj keep positive d hpc lxfer B₀)
    (returning_false_ne_zero M xfer roots conj keep positive hpc) hu hpT hpF
    (bundlePlaceW_psi M xfer roots conj keep positive d hpc B₀) (hW4 [false])

include lxfer in
/-- **The lifted unit acts through the object** (Lemma 15.68 for `J′`, the unit clause): for the lift `u` of `ι^* 𝟙`,
the action read through the lift of the bundle carried past `V` satisfies `Σ_l (u 𝟙)_l υ′_l = Σ_x (ι^* 𝟙)_x a(x)`. -/
theorem bundle_pairActV_liftedUnit (u : Matrix B₀.base.Λ.L G ℂ)
    (hu : IsLiftedVector B₀.base (B₀.X.inclᴴ *ᵥ fun _ => (1 : ℂ)) u)
    (a : B₀.X.Xo → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    ∑ l, (u *ᵥ fun _ => (1 : ℂ)) l •
        placeSlice (liftPairActV B₀.base (bundlePlaceW M xfer roots conj keep positive d hpc B₀) a) l =
      ∑ x, (B₀.X.inclᴴ *ᵥ fun _ => (1 : ℂ)) x • a x :=
  pairActOf_liftedVector letterVEquiv _ (fun c h => sum_adjRight_place_coords hpc true c h)
    (bundle_liftPastV_liftedUnit M xfer roots conj keep positive d lxfer hpc B₀ u hu) a

end Bundle

end SymPlGH.Paper.Section15Steps
