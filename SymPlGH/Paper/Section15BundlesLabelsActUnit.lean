module

public import SymPlGH.Paper.Section15BundlesLabelsActDef
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPassMovesColumns
public import SymPlGH.Problem.Masked.MaskedFineHostAlgebra

/-!
# Lemma 15.68: the lift carried past `Vᵛ` at a lifted vector

Lemma 15.68 ((5d), the unit acts as the identity), (L2), Lemma 15.43(iv).

For the lift `u : 𝒪 → X^♮` of a vector `v` of the object, the lift carried past `Vᵛ` and cut at the place
(`liftPastDual`) reads `u ⊗ 1` as `v` beside the leg `H` cut at the place:
`ψ̃ (u ⊗ 1) = (1_H ⊗ v) Q_H` (`liftPastDual_liftedVector`).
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
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Hat

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- The matrices of the fine classes of one side add up to the identity. -/
theorem sum_fineCornerOf (b : Bool) : ∑ a, fineCornerOf d b a = 1 := by
  have had : Hc.IsHadamard := X.core ▸ X.hadamard
  cases b
  · exact sum_fineRowCorner CR
  · exact sum_fineColumnCorner CL had

/-- The matrices of the coordinates of the doubled wire add up to the identity: `Σ_w ŵ = 1`. -/
theorem sum_loopHat (b : Bool) : ∑ w, loopHat d b w = 1 := by
  have e : ∀ u v, loopHat d b ((loopPair d b).symm (u, v)) = fineCornerOf d b u * fineCornerOf d (!b) v :=
    fun u v => rfl
  have h : ∑ u, ∑ v, loopHat d b ((loopPair d b).symm (u, v)) = 1 := by
    simp only [e, ← Finset.mul_sum, ← Finset.sum_mul, sum_fineCornerOf, Matrix.one_mul]
  rw [← h]
  ext r c
  simp only [Matrix.sum_apply]
  exact loopWire_sum d b (fun w => loopHat d b w r c)

/-- **The unit of the pairs acts as the identity** (Lemma 15.68): for an isometry `ι` onto a range containing `𝟙`,
the vector `ι^* 𝟙` acts on the doubled wire by `1`. -/
theorem pairHatAct_unit (b : Bool) {Xo : Type} [Fintype Xo] (ι : Matrix (stringWire d (pairWord b)) Xo ℂ)
    (hfix : (ι * ιᴴ) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) :
    ∑ x, (ιᴴ * pairOnes d b) x () • pairHatAct d b ι x = 1 := by
  have h1 : ∀ z, ∑ x, (ιᴴ * pairOnes d b) x () * ι z x = 1 := fun z => by
    have k := congrFun hfix z
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_one, Finset.mul_sum] at k
    rw [← k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.mul_apply, pairOnes, Matrix.of_apply, mul_one, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z' _ => by rw [Matrix.conjTranspose_apply, mul_comm]
  ext o i
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pairHatAct, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e2 : ∀ z, ∑ x, (ιᴴ * pairOnes d b) x () * (ι z x * loopHat d b (pairSplit d b z).1 i.1 o.1 *
      loopHat d b (pairSplit d b z).2 o.2 i.2) =
      loopHat d b (pairSplit d b z).1 i.1 o.1 * loopHat d b (pairSplit d b z).2 o.2 i.2 := fun z => by
    calc _ = (∑ x, (ιᴴ * pairOnes d b) x () * ι z x) *
          (loopHat d b (pairSplit d b z).1 i.1 o.1 * loopHat d b (pairSplit d b z).2 o.2 i.2) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ => by ring
      _ = _ := by rw [h1 z, one_mul]
  simp only [e2]
  rw [pairWord_sum d b]
  simp only [Equiv.apply_symm_apply, ← Finset.sum_mul, ← Finset.mul_sum]
  have hs : ∀ (r c : Fin q), ∑ w, loopHat d b w r c = if r = c then 1 else 0 := fun r c => by
    rw [← Matrix.sum_apply, sum_loopHat, Matrix.one_apply]
  simp only [hs]
  obtain ⟨o₁, o₂⟩ := o
  obtain ⟨i₁, i₂⟩ := i
  by_cases h₁ : i₁ = o₁
  · subst h₁
    by_cases h₂ : o₂ = i₂
    · subst h₂; simp
    · simp [h₂, Matrix.one_apply, Ne.symm h₂]
  · simp [h₁, Matrix.one_apply, Ne.symm h₁]

end Hat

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
local notation "Qh" => legHs (shoreKindCharts M) bundleSort pc

/-- The balance of the lift with `𝒪 ⊗ Vᵛ` commutes with the cut of the leg at the place. -/
theorem balance_legHs_comm {L : Type} [Fintype L] [DecidableEq L] (r : (G → ℂ) → Matrix L L ℂ) :
    balanceWith bundleSort r (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) *
        ((1 : Matrix L L ℂ) ⊗ₖ Qh) =
      ((1 : Matrix L L ℂ) ⊗ₖ Qh) *
        balanceWith bundleSort r (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) := by
  simp only [balanceWith, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [legHs, ← adjLeft_adjRight_comm]

/-- **`ψ` reads its input on the product over `𝒪`**: `ψ B = ψ`, `B` the balance of `X^♮` with `𝒪 ⊗ Vᵛ`. -/
theorem psi_balance (hpc : IsPlace M bundleSort pc) (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) :
    Y.Λ.ψ * balanceWith bundleSort Y.Λ.bim.r (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) =
      Y.Λ.ψ := by
  have hQ : Qh * Qh = Qh := (isPlace_legs hpc).2.1
  set B := balanceWith bundleSort Y.Λ.bim.r (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) with hB
  have hBB : B * B = B := balanceWith_idem Y.Λ.bim.isRightActionOf isLeftActionOf_adjLeft
  have hc := balance_legHs_comm (M := M) (pc := pc) Y.Λ.bim.r
  have hsrc : Y.Λ.ψᴴ * Y.Λ.ψ = B * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) := Y.Λ.ψ_source
  have hI : (Y.Λ.ψᴴ * Y.Λ.ψ) * (Y.Λ.ψᴴ * Y.Λ.ψ) = Y.Λ.ψᴴ * Y.Λ.ψ := by
    rw [hsrc, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh), ← hc, Matrix.mul_assoc B,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hQ, ← Matrix.mul_assoc, hBB]
  have h1 := mul_gram_of_idem Y.Λ.ψ hI
  calc Y.Λ.ψ * B = Y.Λ.ψ * (Y.Λ.ψᴴ * Y.Λ.ψ) * B := by rw [h1]
    _ = Y.Λ.ψ * (Y.Λ.ψᴴ * Y.Λ.ψ) := by
      rw [hsrc, Matrix.mul_assoc, Matrix.mul_assoc B, ← hc, ← Matrix.mul_assoc B, hBB]
    _ = Y.Λ.ψ := h1

/-- **The lift carried past `Vᵛ` at a lifted vector** (Lemma 15.68, (L2)): for the lift `u` of a vector `v` of the
object, `ψ̃ (u ⊗ 1) = (1_H ⊗ v) Q_H`, `Q_H` the cut of the leg `H` at the place. -/
theorem liftPastDual_liftedVector (hpc : IsPlace M bundleSort pc)
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) {v : Xo → ℂ} {u : Matrix Y.Λ.L G ℂ}
    (hu : IsLiftedVector Y v u) :
    liftPastDual Y * (u ⊗ₖ (1 : Matrix (strType q [false]) (strType q [false]) ℂ)) =
      (Matrix.of fun (p : Gh × Xo) (h : Gh) => (if p.1 = h then (1 : ℂ) else 0) * v p.2) * Qh := by
  have hM := shoreFamily_mixedLiteral (M := M)
  obtain ⟨hm, -, hq⟩ := hu
  have hur : ∀ η, u * listRight (shoreFamily M) bundleSort η = Y.Λ.bim.r η * u := fun η => (hm η).2
  have hmap := balanceWith_mapL_free bundleSort (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) u hur
  have hψB := psi_balance hpc Y
  have h1 : ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [false])) *
      (u ⊗ₖ (1 : Matrix (strType q [false]) (strType q [false]) ℂ)) =
      (u ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix G G ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [false])) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have hψu : Y.Λ.ψ * (u ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
      balanceWith bundleSort (listRight (shoreFamily M) bundleSort)
        (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) = Y.Λ.ψ * (u ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
    rw [Matrix.mul_assoc, hmap, ← Matrix.mul_assoc, hψB]
  unfold liftPastDual
  rw [freeR_eq_freeRA hM, freeRA, Matrix.mul_assoc, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hψB, ← hψu, Matrix.mul_assoc _ (balanceWith _ _ _), balance_unitIns_eq hM]
  simp only [Matrix.mul_assoc] at hq ⊢
  exact hq

/-- **A place has total weight one** over the lists of one label of each side. -/
theorem sum_place_bundle (hpc : IsPlace M bundleSort pc) : ∑ z, pc z = 1 := by
  obtain ⟨lnum, rnum, hl, hr, a, b, -, -, rfl⟩ := hpc
  have hl0 : lnum = 0 := by
    fin_cases lnum
    · rfl
    · exact absurd hl (by decide)
  have hr1 : rnum = 1 := by
    fin_cases rnum
    · exact absurd hr (by decide)
    · rfl
  subst hl0 hr1
  have hlt : (0 : Fin 2) < 1 := by decide
  let z₀ : G := fun i => Fin.cases (motive := fun i => (shoreFamily M).X (bundleSort i)) a
    (fun j => Fin.cases (motive := fun j => (shoreFamily M).X (bundleSort j.succ)) b (fun k => k.elim0) j) i
  rw [Finset.sum_congr rfl fun z _ => place_apply (F := shoreFamily M) (sort := bundleSort) hlt a b z, Finset.sum_eq_single z₀]
  · have h0 : z₀ 0 = a := rfl
    have h1 : z₀ 1 = b := rfl
    simp [h0, h1]
  · intro z _ hz
    by_cases h0 : z 0 = a
    · by_cases h1 : z 1 = b
      · exact absurd (bundleTup_ext z z₀ h0 h1) hz
      · simp [h1]
    · simp [h0]
  · simp

/-- **Cutting the junction by the place and reading the lists by `𝟙^*` is the identity of `Vᵛ`** (Lemma 15.68): the
entries of the cut `Q_H` of the leg at the place add up, over the lists on both sides, to the identity, the passage
of the lists through `Vᵛ` being magic. -/
theorem sum_legHs (hpc : IsPlace M bundleSort pc) (c h : strType q [false]) :
    ∑ g : G, ∑ g₀ : G, Qh (g, c) (g₀, h) = if h = c then 1 else 0 := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have e : ∀ g g₀ : G, Qh (g, c) (g₀, h) = if g₀ = g then ∑ z, star ((shoreFamily M).framePassage
      ((shoreKindCharts M).strCarrier [false]) bundleSort (h, z) (g, c)) * pc z else 0 := fun g g₀ =>
    adjRight_bundle_apply hM _ pc g c g₀ h
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  have hrow : ∀ z, ∑ g : G, star ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier [false]) bundleSort
      (h, z) (g, c)) = if h = c then 1 else 0 := fun z => by
    rw [← star_sum, SymPlGH.Evaluation.Odd.Record.framePassage_rowSum]
    split_ifs <;> simp
  simp only [← Finset.sum_mul, hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    sum_place_bundle hpc]

/-- **The lifted unit acts through the object** (Lemma 15.68, the unit acts as the identity): for the lift `u` of a
vector `v` of the object, `Σ_l (u 𝟙)_l υ_l = Σ_x v_x a(x)`. -/
theorem liftPairAct_liftedVector (hpc : IsPlace M bundleSort pc)
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) {v : Xo → ℂ} {u : Matrix Y.Λ.L G ℂ}
    (hu : IsLiftedVector Y v u) (a : Xo → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    ∑ l, (u *ᵥ fun _ => (1 : ℂ)) l • placeSlice (liftPairAct Y a) l = ∑ x, v x • a x := by
  have hL := liftPastDual_liftedVector hpc Y hu
  ext o i
  have e1 : ∀ (g : G) (c : Fin q) (x : Xo), ∑ l, (u *ᵥ fun _ => (1 : ℂ)) l *
      liftPastDual Y ((g, (c, ())), x) (l, (i.1, ())) = ∑ g₀ : G, v x * Qh (g, (c, ())) (g₀, (i.1, ())) := by
    intro g c x
    have k : ∀ g₀ : G, ∑ l, liftPastDual Y ((g, (c, ())), x) (l, (i.1, ())) * u l g₀ =
        v x * Qh (g, (c, ())) (g₀, (i.1, ())) := fun g₀ => by
      have k1 := congrFun (congrFun hL ((g, (c, ())), x)) (g₀, (i.1, ()))
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type] at k1
      simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at k1
      rw [← k1]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [← k, Matrix.mulVec, dotProduct, mul_one, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g₀ _ => Finset.sum_congr rfl fun l _ => by ring
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, placeSlice, Matrix.submatrix_apply, id,
    liftPairAct, Matrix.of_apply, Finset.mul_sum]
  calc ∑ l, ∑ g, ∑ c, ∑ x, (u *ᵥ fun _ => (1 : ℂ)) l * (liftPastDual Y ((g, (c, ())), x) (l, (i.1, ())) *
        a x o (c, i.2))
      = ∑ g, ∑ c, ∑ x, (∑ l, (u *ᵥ fun _ => (1 : ℂ)) l * liftPastDual Y ((g, (c, ())), x) (l, (i.1, ()))) *
          a x o (c, i.2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ c : Fin q, ∑ g : G, ∑ x, ∑ g₀ : G, v x * Qh (g, (c, ())) (g₀, (i.1, ())) * a x o (c, i.2) := by
        rw [Finset.sum_comm]
        simp only [e1, Finset.sum_mul]
    _ = ∑ c : Fin q, (∑ g : G, ∑ g₀ : G, Qh (g, (c, ())) (g₀, (i.1, ()))) * ∑ x, v x * a x o (c, i.2) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_mul, Finset.sum_comm]
        refine Finset.sum_congr rfl fun g₀ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ x, v x * a x o i := by
        simp only [sum_legHs hpc]
        rw [Finset.sum_eq_single i.1]
        · simp
        · intro c _ hc
          rw [if_neg (fun h => hc (congrArg Prod.fst h).symm), zero_mul]
        · simp

end Lift

section Bundles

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- The slices of a multiple of an action are the multiples of its slices. -/
theorem placeSlice_smul {H Y : Type} [Fintype H] [Fintype Y] (c : ℂ) (ρ : Matrix Y (H × Y) ℂ) (h : H) :
    placeSlice (c • ρ) h = c • placeSlice ρ h := rfl

/-- **The unit of the bundle of `J` or `J′` acts on the doubled wire as the identity** (Lemma 15.68): on
`H ⊗_𝒪 M` the unit `u_J` acts by `û ⊗ û = 1`, the factor `c^{1/2}` of the unit cancelling that of the action, and
cutting the junction by the place and reading the lists by `𝟙^*` is the identity of `Vᵛ V`. -/
theorem bundlePairAct_unit (hpc : IsPlace M bundleSort pc) (b : Bool) :
    ∑ h, (pairLoopsWithProduct M xfer roots conj keep positive d hpc b).code.η h () •
      placeSlice (bundlePairAct M xfer roots conj keep positive d hpc b) h = 1 := by
  set B := pairLoopsBundle M xfer roots conj keep positive d hpc b with hB
  set W := pairLoopsWithProduct M xfer roots conj keep positive d hpc b with hW
  set s : ℂ := (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc b) : ℝ) : ℂ)) with hs
  have hs0 : s ≠ 0 := pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc b
  have hU0 := (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec
  have hv := liftedVector_of_lift W.hfl hU0
  have key := liftPairAct_liftedVector hpc B.base hv (pairHatAct d b B.X.incl)
  have hvx : ∀ x, (W.u *ᵥ ((unitBundle M xfer roots conj keep positive d hpc).X.inclᴴ *ᵥ fun _ => (1 : ℂ))) x =
      s * pairsUnit₀ d b B.X.incl x () := fun x => by
    show ((s • pairsUnit₀ d b B.X.incl) *ᵥ ((1 : Matrix (stringWire d []) (stringWire d []) ℂ)ᴴ *ᵥ
      fun _ => (1 : ℂ))) x = _
    have h1 : (1 : Matrix (stringWire d []) (stringWire d []) ℂ) default PUnit.unit = 1 := Matrix.one_apply_eq _
    simp [Matrix.mulVec, dotProduct, pairsUnit₀, h1]
  have hfix : (B.X.incl * B.X.inclᴴ) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
    rw [pairLoopsRange_range xfer conj keep b]
    exact (pairLoopsProj_spec d b).2.2.2.2
  have hunit := pairHatAct_unit d b B.X.incl hfix
  have e1 : ∑ h, W.code.η h () • placeSlice (bundlePairAct M xfer roots conj keep positive d hpc b) h =
      s⁻¹ • ∑ l, ((W.fl * (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose) *ᵥ
          fun _ => (1 : ℂ)) l •
        placeSlice (liftPairAct B.base (pairHatAct d b B.X.incl)) l := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [bundlePairAct, placeSlice_smul, smul_comm]
    rfl
  rw [e1]
  refine Eq.trans (congrArg (fun Z => s⁻¹ • Z) key) ?_
  simp only [hvx, ← smul_smul]
  rw [← Finset.smul_sum]
  unfold pairsUnit₀
  rw [hunit, smul_smul, inv_mul_cancel₀ hs0, one_smul]

end Bundles

end SymPlGH.Paper.Section15Steps
