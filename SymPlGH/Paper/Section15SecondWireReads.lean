module

public import SymPlGH.Paper.Section15SecondWireProduct

/-!
# Lemma 15.68 for `J′`: the cut of `M′` and the reads of the lift past `V`

The lift carried past the leg `V` and cut at the place, `ψ′ = (1 ⊗ w^*) R_{X,V}`, lives on the cut
`M′ = r(p_c)(𝒩 ⊗ V)`; its blocks at the lists are orthogonal projections with the sum `1`. Hence reading `V` by `𝟙^*`
and inserting the lists again does not change `ψ′` (`psiV_apply_split`), and two reads multiply through the cut leg
(`psiV_liftPastV_read`).

Paper: Lemma 15.68; Lemma 15.43(iv), (L3).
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Cut

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {M : pair.ShoreMatrices C finite S.charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "V1" => strType q [true]
local notation "Gm" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [true]
set_option quotPrecheck false in
local notation "Qm" => adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc

/-- The block of the cut of `M′ = r(p_c)(𝒩 ⊗ V)` at a list `g` of `𝒪`. -/
def legBlockV (p : G → ℂ) (g : G) : Matrix V1 V1 ℂ :=
  Matrix.of fun c c' => adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) p (g, c) (g, c')

theorem adjRightV_offdiag (p : G → ℂ) {g g' : G} (h : g ≠ g') (c c' : V1) :
    adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) p (g, c) (g', c') = 0 := by
  have e := adjRight_bundle_apply (shoreFamily_mixedLiteral (M := M)) ((shoreKindCharts M).strCarrier [true]) p
    g c g' c'
  simpa [Ne.symm h] using e

theorem legBlockV_idem (hpc : IsPlace M bundleSort pc) (g : G) :
    legBlockV pc g * legBlockV pc g = legBlockV pc g := by
  have hQ := ((isPlace_facts hpc).2.1 V1 ((shoreKindCharts M).strCarrier [true])).1
  ext c c'
  have k := congrFun (congrFun hQ (g, c)) (g, c')
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single g] at k
  · simpa [legBlockV, Matrix.mul_apply] using k
  · intro g'' _ hg
    exact Finset.sum_eq_zero fun e _ => by rw [adjRightV_offdiag pc (Ne.symm hg), zero_mul]
  · simp

theorem legBlockV_herm (hpc : IsPlace M bundleSort pc) (g : G) : (legBlockV pc g)ᴴ = legBlockV pc g := by
  have hH := ((isPlace_facts hpc).2.1 V1 ((shoreKindCharts M).strCarrier [true])).2
  ext c c'
  have k := congrFun (congrFun hH (g, c)) (g, c')
  simpa [legBlockV, Matrix.conjTranspose_apply] using k

theorem legBlockV_sum (hpc : IsPlace M bundleSort pc) : ∑ g, legBlockV pc g = 1 := by
  ext c c'
  have k := sum_adjRight_place hpc true c c'
  rw [Finset.sum_congr rfl fun g _ => Finset.sum_eq_single g (fun g₀ _ hg => adjRightV_offdiag pc (Ne.symm hg) _ _)
    (by simp)] at k
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [legBlockV, Matrix.of_apply]
  rw [k]
  by_cases h : c = c' <;> simp [h, eq_comm]

theorem legBlockV_orth (hpc : IsPlace M bundleSort pc) {g g' : G} (h : g ≠ g') :
    legBlockV pc g * legBlockV pc g' = 0 :=
  herm_idem_sum_orth (legBlockV pc) (legBlockV_herm hpc) (legBlockV_idem hpc) (legBlockV_sum hpc) h

/-- **The cut of `M′` at a list, read by `𝟙^*` and cut again, is the cut at the list.** -/
theorem adjRightV_insH_unitIns (hpc : IsPlace M bundleSort pc) (g : G) :
    Qm * insH V1 g * (unitIns (F := shoreFamily M) bundleSort V1)ᴴ * Qm = Qm * (insH V1 g * (insH V1 g)ᴴ) := by
  have hI := legBlockV_idem hpc
  have hL : ∀ (k : Gm) (e : V1), (Qm * insH V1 g) k e = Qm k (g, e) := by
    intro k e
    rw [Matrix.mul_apply, Finset.sum_eq_single (g, e)]
    · simp [insH]
    · rintro ⟨g', e'⟩ _ hne
      have : ¬ (g' = g ∧ e' = e) := fun h => hne (Prod.ext h.1 h.2)
      simp [insH, this]
    · simp
  have hU : ∀ (e : V1) (k : Gm), ((unitIns (F := shoreFamily M) bundleSort V1)ᴴ * Qm) e k = Qm (k.1, e) k := by
    rintro e ⟨g₂, c'⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single g₂]
    · rw [Finset.sum_eq_single e]
      · simp [unitIns]
      · intro e' _ he; simp [unitIns, he]
      · simp
    · intro g'' _ hg
      exact Finset.sum_eq_zero fun e' _ => by rw [adjRightV_offdiag pc hg, mul_zero]
    · simp
  have hR : ∀ (k k' : Gm), (insH V1 g * (insH V1 g)ᴴ) k k' = if k = (g, k'.2) ∧ k'.1 = g then 1 else 0 := by
    rintro ⟨g₁, c⟩ ⟨g₂, c'⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single c']
    · simp only [insH, Matrix.conjTranspose_apply, Matrix.of_apply, Prod.mk.injEq]
      by_cases h1 : g₁ = g <;> by_cases h2 : c = c' <;> by_cases h3 : g₂ = g <;> simp [h1, h2, h3]
    · intro e _ he
      simp [insH, Ne.symm he]
    · simp
  ext ⟨g₁, c⟩ ⟨g₂, c'⟩
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [hL, hU]
  rw [Matrix.mul_apply]
  simp only [hR]
  rw [Fintype.sum_prod_type]
  by_cases h2 : g₂ = g
  · subst h2
    rw [Finset.sum_eq_single g₂]
    · have k := congrFun (congrFun (hI g₂) c) c'
      simp only [legBlockV, Matrix.mul_apply, Matrix.of_apply] at k
      by_cases h1 : g₁ = g₂
      · subst h1
        simp [k]
      · simp [adjRightV_offdiag pc h1]
    · intro g'' _ hg
      exact Finset.sum_eq_zero fun e _ => by simp [hg]
    · simp
  · have k := congrFun (congrFun (legBlockV_orth hpc (Ne.symm h2)) c) c'
    simp only [legBlockV, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply] at k
    have rhs : ∀ (x : G) (e : V1), Qm (g₁, c) (x, e) * (if (x, e) = (g, c') ∧ g₂ = g then (1 : ℂ) else 0) = 0 :=
      fun x e => by simp [h2]
    simp only [rhs, Finset.sum_const_zero]
    by_cases h1 : g₁ = g
    · subst h1; exact k
    · exact Finset.sum_eq_zero fun e _ => by rw [adjRightV_offdiag pc h1, zero_mul]

theorem balance_adjRightV_comm {L : Type} [Fintype L] [DecidableEq L] (r : (G → ℂ) → Matrix L L ℂ) :
    balanceWith bundleSort r (adjLeft (Y := V1) (shoreFamily M) bundleSort) * ((1 : Matrix L L ℂ) ⊗ₖ Qm) =
      ((1 : Matrix L L ℂ) ⊗ₖ Qm) * balanceWith bundleSort r (adjLeft (Y := V1) (shoreFamily M) bundleSort) := by
  simp only [balanceWith, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← adjLeft_adjRight_comm]

variable {Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX}
  {W : Matrix Y.Λ.L (CodeFamily.Tup (shoreFamily M) bundleSort × Xo) ℂ}

/-- **`ψ′` lives on the cut `M′`**: `ψ′ (1 ⊗ r(p_c)) = ψ′`. -/
theorem psiV_Q (hpc : IsPlace M bundleSort pc)
    (hW1 : Wᴴ * W = listLeft (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hW3 : ∀ η, W * (listLeft (shoreFamily M) bundleSort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) = Y.Λ.bim.l η * W)
    (hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc) :
    psiV Y W * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qm) = psiV Y W := by
  have hR := (Y.isPass [true]).2.2.2.1 pc
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  have hPc : (listLeft (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      (Matrix.of fun (p : G × Xo) (x : Xo) => pc p.1 * if p.2 = x then (1 : ℂ) else 0) =
      Matrix.of fun (p : G × Xo) (x : Xo) => pc p.1 * if p.2 = x then (1 : ℂ) else 0 := by
    ext ⟨g, y⟩ x
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, listLeft_bundle_apply, Matrix.one_apply,
      Matrix.of_apply, Fintype.sum_prod_type, hc₀, Pi.single_apply]
    by_cases hg : g = c₀ <;> by_cases hy : y = x <;> simp [hg, hy]
  have hr : Y.Λ.bim.r pc * placeCutV Y W = placeCutV Y W := by
    rw [← hlr]
    unfold placeCutV
    rw [← Matrix.mul_assoc, ← hW3, Matrix.mul_assoc, hPc]
  have hherm : (leftMulM ((shoreFamily M).frameMul bundleSort) pc)ᴴ =
      leftMulM ((shoreFamily M).frameMul bundleSort) pc := by
    rw [leftMulM_bundleSort (shoreFamily_mixedLiteral (M := M))]
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, hc₀, Pi.single_apply]
    by_cases hij : i = j <;> by_cases hi : i = c₀ <;> simp [hij, hi, eq_comm]
  have hrh : (Y.Λ.bim.r pc)ᴴ = Y.Λ.bim.r pc := Y.Λ.bim.r_adj pc pc hherm
  have hwr : (placeCutV Y W)ᴴ * Y.Λ.bim.r pc = (placeCutV Y W)ᴴ := by
    conv_lhs => rw [← hrh]
    rw [← Matrix.conjTranspose_mul, hr]
  rw [psiV, Matrix.mul_assoc, hR, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hwr]


/-- **`ψ′` reads its input on the product over `𝒩`**. -/
theorem psiV_balance :
    psiV Y W * balanceWith bundleSort Y.Λ.bim.r (adjLeft (Y := V1) (shoreFamily M) bundleSort) = psiV Y W := by
  have hR := Y.isPass [true]
  have k := fixed_of_partialIsometry (Y.R [true]) (by
    rw [hR.1]; exact balanceWith_idem Y.Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := bundleSort)))
  have hRB : Y.R [true] * balanceWith bundleSort Y.Λ.bim.r (adjLeft (Y := V1) (shoreFamily M) bundleSort) =
      Y.R [true] := by
    rw [← hR.1, ← Matrix.mul_assoc, k]
  rw [psiV, Matrix.mul_assoc, hRB]

/-- **Reading `V` by `𝟙^*` and inserting the lists again does not change `ψ′`.** -/
theorem psiV_freeR_unitIns (hpc : IsPlace M bundleSort pc)
    (hW1 : Wᴴ * W = listLeft (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hW3 : ∀ η, W * (listLeft (shoreFamily M) bundleSort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) = Y.Λ.bim.l η * W)
    (hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc) :
    psiV Y W * freeR (F := shoreFamily M) V1 Y.Λ.bim.r *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ((unitIns (F := shoreFamily M) bundleSort V1)ᴴ * Qm)) = psiV Y W := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hQ := psiV_Q hpc hW1 hW3 hlr
  have hterm : ∀ g : G, psiV Y W * (Y.Λ.bim.r (bpt g) ⊗ₖ insH V1 g *
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ((unitIns (F := shoreFamily M) bundleSort V1)ᴴ * Qm))) =
      psiV Y W * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qm) *
        (Y.Λ.bim.r (bpt g) ⊗ₖ adjLeft (Y := V1) (shoreFamily M) bundleSort (bpt g)) := by
    intro g
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      ← insH_proj hM g, ← adjRightV_insH_unitIns hpc g]
    conv_lhs => rw [← hQ]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  rw [freeR, Matrix.mul_assoc, Matrix.sum_mul, Matrix.mul_sum]
  simp only [hterm]
  rw [← Matrix.mul_sum, ← balanceWith_bundle hM, Matrix.mul_assoc, ← balance_adjRightV_comm, ← Matrix.mul_assoc,
    psiV_balance, hQ]

/-- **`ψ′` split by `𝟙^*` on `V`**, entrywise: `ψ′(a; l, k) = Σ_e ψ̃′(a; l, e) Σ_g Q((g, e), k)`. -/
theorem psiV_apply_split (hpc : IsPlace M bundleSort pc)
    (hW1 : Wᴴ * W = listLeft (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hW3 : ∀ η, W * (listLeft (shoreFamily M) bundleSort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) = Y.Λ.bim.l η * W)
    (hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc) (a : Gm × Xo) (l : Y.Λ.L) (k : Gm) :
    psiV Y W a (l, k) = ∑ e : V1, liftPastV Y W a (l, e) * ∑ g : G, Qm (g, e) k := by
  have h := congrFun (congrFun (psiV_freeR_unitIns hpc hW1 hW3 hlr) a) (l, k)
  rw [← h, liftPastV_eq, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single l]
  · refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
      unitIns, Matrix.of_apply, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ he; simp [he]
    · simp
  · intro l' _ hl
    exact Finset.sum_eq_zero fun e _ => by simp [Matrix.one_apply, hl]
  · simp

/-- The lift carried past `V` lands on the cut leg: `(Q ⊗ 1) ψ̃′ = ψ̃′`, entrywise. -/
theorem adjRightV_liftPastV_apply (hpc : IsPlace M bundleSort pc)
    (hW1 : Wᴴ * W = listLeft (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hW2 : W * Wᴴ = Y.Λ.bim.l pc)
    (hW3 : ∀ η, W * (listLeft (shoreFamily M) bundleSort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) = Y.Λ.bim.l η * W)
    (k₀ : Gm) (x : Xo) (z : Y.Λ.L × V1) :
    ∑ k : Gm, Qm k₀ k * liftPastV Y W (k, x) z = liftPastV Y W (k₀, x) z := by
  have hpp := psiV_mul_adj hpc hW1 hW2 hW3
  have hI : (psiV Y W)ᴴᴴ * (psiV Y W)ᴴ * ((psiV Y W)ᴴᴴ * (psiV Y W)ᴴ) = (psiV Y W)ᴴᴴ * (psiV Y W)ᴴ := by
    rw [Matrix.conjTranspose_conjTranspose, hpp, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      ((isPlace_facts hpc).2.1 V1 ((shoreKindCharts M).strCarrier [true])).1]
  have hg := congrArg Matrix.conjTranspose (mul_gram_of_idem (psiV Y W)ᴴ hI)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hg
  have h : (Qm ⊗ₖ (1 : Matrix Xo Xo ℂ)) * liftPastV Y W = liftPastV Y W := by
    rw [liftPastV_eq, ← Matrix.mul_assoc, ← hpp]
    conv_rhs => rw [← hg]
  have e := congrFun (congrFun h (k₀, x)) z
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  rw [Fintype.sum_prod_type]
  exact e

/-- **The product of two reads through the cut leg**:
`Σ_g Σ_k ψ′((g, c), x₁; h, k) ψ̃′(k, x₂; h', p) = (T′_{h, x₁} T′_{h', x₂})(c, p)`. -/
theorem psiV_liftPastV_read (hpc : IsPlace M bundleSort pc)
    (hW1 : Wᴴ * W = listLeft (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hW2 : W * Wᴴ = Y.Λ.bim.l pc)
    (hW3 : ∀ η, W * (listLeft (shoreFamily M) bundleSort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) = Y.Λ.bim.l η * W)
    (hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc) (h h' : Y.Λ.L) (x₁ x₂ : Xo) (c p : Fin q) :
    ∑ g : G, ∑ k : Gm, psiV Y W ((g, (c, ())), x₁) (h, k) * liftPastV Y W (k, x₂) (h', (p, ())) =
      (liftReadV Y W h x₁ * liftReadV Y W h' x₂) c p := by
  simp only [psiV_apply_split hpc hW1 hW3 hlr, Finset.sum_mul]
  have e : ∀ g : G, ∑ k : Gm, ∑ e : V1, liftPastV Y W ((g, (c, ())), x₁) (h, e) * (∑ g'' : G, Qm (g'', e) k) *
      liftPastV Y W (k, x₂) (h', (p, ())) =
      ∑ e : V1, liftPastV Y W ((g, (c, ())), x₁) (h, e) *
        ∑ g'' : G, liftPastV Y W ((g'', e), x₂) (h', (p, ())) := by
    intro g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g'' _ => ?_
    rw [← adjRightV_liftPastV_apply hpc hW1 hW2 hW3 (g'', e) x₂ (h', (p, ())), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e]
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.prodPUnit (Fin q)) _ _ fun e => ?_
  · simp only [liftReadV, junctionBlockOf, letterVEquiv, Matrix.of_apply, Finset.sum_mul]
    rfl

end Cut

end SymPlGH.Paper.Section15Steps
