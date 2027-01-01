module

public import SymPlGH.Paper.Section15BundlesLabelsActUnit
public import SymPlGH.Paper.Section15PairsOfLoopsProductRange
public import SymPlGH.Paper.Section15BundlesLabelsActHatMul
public import SymPlGH.Paper.Section15StepsLiftsPsiLoopHatFalse
public import SymPlGH.Paper.Section15StepsLiftsLoopHatComm
public import SymPlGH.Paper.Section15BundlesLabelsActPairMul
public import SymPlGH.Paper.Section15StepsBundlesLongerListsLemma

/-!
# Lemma 15.68: the action of the bundles of `J` and `J′` on the doubled wire is multiplicative

Lemma 15.68 ((5d), the action is multiplicative for `m̲_J`), Lemma 15.61, Lemma 15.65.

The action `υ_l = c^{-1/2} Σ_x â(x) (T_{l, x} ⊗ 1)` of the bundle is read through the reads `T_{l, x}` of the lift
(`liftDualRead`, `placeSlice_liftPairAct`).

* `liftDualRead_product`: the bundled product through the reads, `Σ_g m̲(g; h, h') T_{g, x} =
  Σ m(x; x₁, x₂) T_{h, x₁} T_{h', x₂}`, by the lift of `J ⊗ J` and the orthogonality of the cuts of `𝒪 ⊗ Vᵛ` at two
  different lists (`legBlock_orth`, `psi_freeR_unitIns`);
* `liftDualRead_loopHat`, `liftDualRead_pairHatAct`: the loops pass the reads, through the passage of the object
  through the doubled wire;
* `act_mul_of_reads`: the algebra of the product clause;
* `bundlePairAct_mul`: **the action of the bundle of `J` or `J′` on the doubled wire is multiplicative**.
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
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid


section Orth

open scoped ComplexOrder

/-- **Orthogonal projections with the sum `1` are mutually orthogonal.** -/
theorem herm_idem_sum_orth {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (P : ι → Matrix n n ℂ) (hh : ∀ i, (P i)ᴴ = P i) (hi : ∀ i, P i * P i = P i) (hs : ∑ i, P i = 1)
    {i j : ι} (hij : i ≠ j) : P i * P j = 0 := by
  have key : ∀ k, (P k * P j)ᴴ * (P k * P j) = P j * P k * P j := by
    intro k
    rw [Matrix.conjTranspose_mul, hh, hh, Matrix.mul_assoc, ← Matrix.mul_assoc (P k) (P k), hi, Matrix.mul_assoc]
  have hsum : ∑ k, P j * P k * P j = P j := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hs, Matrix.mul_one, hi]
  have htr := congrArg Matrix.trace hsum
  rw [Matrix.trace_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hi, hi, add_eq_left] at htr
  have hz : ∀ k ∈ Finset.univ.erase j, ((P k * P j)ᴴ * (P k * P j)).trace = 0 := by
    have hnn : ∀ k ∈ Finset.univ.erase j, 0 ≤ ((P k * P j)ᴴ * (P k * P j)).trace := fun k _ =>
      (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
    simp only [← key] at htr
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 htr
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 (hz i (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩))

end Orth

section Vdual

variable {q : ℕ} {F : CodeFamily Bool}

/-- The right action of a matrix on the letter `Vᵛ` passes the insertion of the lists:
`ρ(A) ι_g = ι_g Aᵀ`, `Aᵀ` read on `Vᵛ`. -/
theorem vdualAct_insH (A : Matrix (Fin q) (Fin q) ℂ) (g : F.Tup bundleSort) :
    (vdualAct A : Matrix (F.Tup bundleSort × strType q [false]) (F.Tup bundleSort × strType q [false]) ℂ) *
        insH (strType q [false]) g =
      insH (strType q [false]) g * Matrix.of fun (e p : strType q [false]) => A p.1 e.1 := by
  ext ⟨g', j⟩ e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, vdualAct, insH, Matrix.of_apply, ite_and, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

end Vdual

section Reads

variable {q : ℕ} {Xo L Wt Zt : Type} [Fintype Xo] [Fintype L] [Fintype Wt] [Fintype Zt]

/-- **Multiplicativity of an action through its reads**, the algebra of Lemma 15.68: if the reads `T` of the lift
carry the bundled product to the product `m` (`hA`), pass the action of a pair by the coefficients `coef`
(`hP`), and the action carries `m` to the product of pairs read by the same coefficients (`hF`), then
`υ_h υ_{h'} = Σ_g m̲(g; h, h') υ_g` for `υ_l = s⁻¹ Σ_x a(x) (T_{l, x} ⊗ 1)`. -/
theorem act_mul_of_reads (a : Xo → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (T : L → Xo → Matrix (Fin q) (Fin q) ℂ)
    (mb : Matrix L (L × L) ℂ) (m₀ : Matrix Xo (Xo × Xo) ℂ) (s : ℂ) (h h' : L)
    (coef : Xo → Xo → Xo → Zt → Wt → ℂ) (Wm : Zt → Wt → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)
    (hA : ∀ x, ∑ g, mb g (h, h') • T g x = ∑ x₁, ∑ x₂, (s⁻¹ • m₀) x (x₁, x₂) • (T h x₁ * T h' x₂))
    (hP : ∀ x x', (T h x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * a x' =
      ∑ k, ∑ z, ∑ w', coef x k x' z w' • (Wm z w' * (T h k ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))))
    (hF : ∀ k x', ∑ x, m₀ x (k, x') • a x = ∑ x, ∑ z, ∑ w', coef x k x' z w' • (a x * Wm z w')) :
    (s⁻¹ • ∑ x, a x * (T h x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) *
        (s⁻¹ • ∑ x, a x * (T h' x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) =
      ∑ g, mb g (h, h') • (s⁻¹ • ∑ x, a x * (T g x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) := by
  set E : Xo → Xo → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
    fun k x' => (T h k * T h' x') ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ) with hE
  have hL : (∑ x, a x * (T h x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) *
      (∑ x', a x' * (T h' x' ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) =
      ∑ k, ∑ x', (∑ x, m₀ x (k, x') • a x) * E k x' := by
    simp only [hF, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, hE]
    have e : ∀ x x', a x * (T h x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * (a x' * (T h' x' ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) =
        ∑ k, ∑ z, ∑ w', coef x k x' z w' • (a x * Wm z w' * ((T h k * T h' x') ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) := by
      intro x x'
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (T h x ⊗ₖ _), hP]
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    simp only [e]
    refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans ?_
    rfl
  have hR : ∑ g, mb g (h, h') • (∑ x, a x * (T g x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) =
      s⁻¹ • ∑ k, ∑ x', (∑ x, m₀ x (k, x') • a x) * E k x' := by
    have e : ∀ x, ∑ g, mb g (h, h') • (a x * (T g x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) =
        s⁻¹ • ∑ k, ∑ x', m₀ x (k, x') • (a x * E k x') := by
      intro x
      calc ∑ g, mb g (h, h') • (a x * (T g x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)))
          = a x * ((∑ g, mb g (h, h') • T g x) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) := by
            rw [← sum_kron_const, Matrix.mul_sum]
            exact Finset.sum_congr rfl fun g _ => by rw [Matrix.smul_kronecker, Matrix.mul_smul]
        _ = a x * ((∑ x₁, ∑ x₂, (s⁻¹ • m₀) x (x₁, x₂) • (T h x₁ * T h' x₂)) ⊗ₖ
              (1 : Matrix (Fin q) (Fin q) ℂ)) := by rw [hA]
        _ = s⁻¹ • ∑ k, ∑ x', m₀ x (k, x') • (a x * E k x') := by
            rw [← sum_kron_const, Matrix.mul_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← sum_kron_const, Matrix.mul_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun x' _ => ?_
            rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← smul_smul]
    calc ∑ g, mb g (h, h') • (∑ x, a x * (T g x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)))
        = ∑ x, ∑ g, mb g (h, h') • (a x * (T g x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) := by
          simp only [Finset.smul_sum]
          exact Finset.sum_comm
      _ = s⁻¹ • ∑ x, ∑ k, ∑ x', m₀ x (k, x') • (a x * E k x') := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun x _ => e x
      _ = s⁻¹ • ∑ k, ∑ x', (∑ x, m₀ x (k, x') • a x) * E k x' := by
          congr 1
          refine Finset.sum_comm.trans ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_comm.trans ?_
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Matrix.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by rw [Matrix.smul_mul]
  have hS : ∑ g, mb g (h, h') • (s⁻¹ • ∑ x, a x * (T g x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) =
      s⁻¹ • ∑ g, mb g (h, h') • (∑ x, a x * (T g x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun g _ => smul_comm _ _ _
  rw [smul_mul_smul_comm, hL, hS, hR, smul_smul]

end Reads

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
local notation "Vd" => strType q [false]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false]
local notation "Qh" => legHs (shoreKindCharts M) bundleSort pc

omit [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- The cut of the leg `H` at a place is self-adjoint. -/
theorem legHs_herm_bundle (hpc : IsPlace M bundleSort pc) : (Qh)ᴴ = Qh := by
  obtain ⟨lnum, rnum, hl, hr, a, b, ha, hb, rfl⟩ := hpc
  exact adjRight_place_herm bundleSort _ (shore_flipsL M hl ha) (shore_flipsR M hr hb)

/-- The block of the cut of the leg `H` at a list `g` of `𝒪`. -/
def legBlock (p : G → ℂ) (g : G) : Matrix Vd Vd ℂ :=
  Matrix.of fun c c' => legHs (shoreKindCharts M) bundleSort p (g, c) (g, c')

theorem legHs_offdiag (p : G → ℂ) {g g' : G} (h : g ≠ g') (c c' : Vd) : legHs (shoreKindCharts M) bundleSort p (g, c) (g', c') = 0 := by
  have e := adjRight_bundle_apply (shoreFamily_mixedLiteral (M := M)) ((shoreKindCharts M).strCarrier [false]) p
    g c g' c'
  simpa [Ne.symm h] using e

theorem legBlock_idem (hpc : IsPlace M bundleSort pc) (g : G) : legBlock pc g * legBlock pc g = legBlock pc g := by
  have hQ := (isPlace_legs hpc).2.1
  ext c c'
  have k := congrFun (congrFun hQ (g, c)) (g, c')
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single g] at k
  · simpa [legBlock, Matrix.mul_apply] using k
  · intro g'' _ hg
    exact Finset.sum_eq_zero fun e _ => by rw [legHs_offdiag pc (Ne.symm hg), zero_mul]
  · simp

theorem legBlock_herm (hpc : IsPlace M bundleSort pc) (g : G) : (legBlock pc g)ᴴ = legBlock pc g := by
  have hH := legHs_herm_bundle hpc
  ext c c'
  have k := congrFun (congrFun hH (g, c)) (g, c')
  simpa [legBlock, Matrix.conjTranspose_apply] using k

theorem legBlock_sum (hpc : IsPlace M bundleSort pc) : ∑ g, legBlock pc g = 1 := by
  ext c c'
  have k := sum_legHs hpc c c'
  rw [Finset.sum_congr rfl fun g _ => Finset.sum_eq_single g (fun g₀ _ hg => legHs_offdiag pc (Ne.symm hg) _ _)
    (by simp)] at k
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [legBlock, Matrix.of_apply]
  rw [k]
  by_cases h : c = c' <;> simp [h, eq_comm]

theorem legBlock_orth (hpc : IsPlace M bundleSort pc) {g g' : G} (h : g ≠ g') :
    legBlock pc g * legBlock pc g' = 0 :=
  herm_idem_sum_orth (legBlock pc) (legBlock_herm hpc) (legBlock_idem hpc) (legBlock_sum hpc) h

/-- **The cut of `H` at a list, read by `𝟙^*` and cut again, is the cut at the list** (the cuts of `𝒪 ⊗ Vᵛ` by
the place at two different lists are orthogonal): `Q ι_g 𝟙^* Q = Q ι_g ι_g^*`. -/
theorem legHs_insH_unitIns (hpc : IsPlace M bundleSort pc) (g : G) :
    Qh * insH Vd g * (unitIns (F := shoreFamily M) bundleSort Vd)ᴴ * Qh = Qh * (insH Vd g * (insH Vd g)ᴴ) := by
  have hI := legBlock_idem hpc
  have hL : ∀ (k : Gh) (e : Vd), (Qh * insH Vd g) k e = Qh k (g, e) := by
    intro k e
    rw [Matrix.mul_apply, Finset.sum_eq_single (g, e)]
    · simp [insH]
    · rintro ⟨g', e'⟩ _ hne
      have : ¬ (g' = g ∧ e' = e) := fun h => hne (Prod.ext h.1 h.2)
      simp [insH, this]
    · simp
  have hU : ∀ (e : Vd) (k : Gh), ((unitIns (F := shoreFamily M) bundleSort Vd)ᴴ * Qh) e k = Qh (k.1, e) k := by
    rintro e ⟨g₂, c'⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single g₂]
    · rw [Finset.sum_eq_single e]
      · simp [unitIns]
      · intro e' _ he; simp [unitIns, he]
      · simp
    · intro g'' _ hg
      exact Finset.sum_eq_zero fun e' _ => by rw [legHs_offdiag pc hg, mul_zero]
    · simp
  have hR : ∀ (k k' : Gh), (insH Vd g * (insH Vd g)ᴴ) k k' = if k = (g, k'.2) ∧ k'.1 = g then 1 else 0 := by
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
      simp only [legBlock, Matrix.mul_apply, Matrix.of_apply] at k
      by_cases h1 : g₁ = g₂
      · subst h1
        simp [k]
      · simp [legHs_offdiag pc h1]
    · intro g'' _ hg
      exact Finset.sum_eq_zero fun e _ => by simp [hg]
    · simp
  · have k := congrFun (congrFun (legBlock_orth hpc (Ne.symm h2)) c) c'
    simp only [legBlock, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply] at k
    have rhs : ∀ (x : G) (e : Vd), Qh (g₁, c) (x, e) * (if (x, e) = (g, c') ∧ g₂ = g then (1 : ℂ) else 0) = 0 :=
      fun x e => by simp [h2]
    simp only [rhs, Finset.sum_const_zero]
    by_cases h1 : g₁ = g
    · subst h1; exact k
    · exact Finset.sum_eq_zero fun e _ => by rw [legHs_offdiag pc h1, zero_mul]

/-- **Reading `Vᵛ` by `𝟙^*` and inserting the lists again does not change `ψ`** on the cut leg (Lemma 15.68: a lift
keeps its labels when it passes the letter, and the cuts with two different labels are orthogonal):
`ψ ψ̃free (1 ⊗ 𝟙^* Q) = ψ`, `ψ̃free` the identification of `X̲ ⊗ Vᵛ` with `X^♮ ⊗_𝒪 (𝒪 ⊗ Vᵛ)`. -/
theorem psi_freeR_unitIns (hpc : IsPlace M bundleSort pc)
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) :
    Y.Λ.ψ * freeR (F := shoreFamily M) Vd Y.Λ.bim.r *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ((unitIns (F := shoreFamily M) bundleSort Vd)ᴴ * Qh)) = Y.Λ.ψ := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hQ : Y.Λ.ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) = Y.Λ.ψ := lift_psi_Q hpc Y
  have hterm : ∀ g : G, Y.Λ.ψ * (Y.Λ.bim.r (bpt g) ⊗ₖ insH Vd g *
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ((unitIns (F := shoreFamily M) bundleSort Vd)ᴴ * Qh))) =
      Y.Λ.ψ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) *
        (Y.Λ.bim.r (bpt g) ⊗ₖ adjLeft (Y := Vd) (shoreFamily M) bundleSort (bpt g)) := by
    intro g
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      ← insH_proj hM g, ← legHs_insH_unitIns hpc g]
    conv_lhs => rw [← hQ]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  rw [freeR, Matrix.mul_assoc, Matrix.sum_mul, Matrix.mul_sum]
  simp only [hterm]
  rw [← Matrix.mul_sum, ← balanceWith_bundle hM, Matrix.mul_assoc, ← balance_legHs_comm, ← Matrix.mul_assoc,
    psi_balance hpc Y, hQ]

/-- **`ψ` split by `𝟙^*` on `Vᵛ`**, entrywise: `ψ(a; l, k) = Σ_e ψ̃(a; l, e) Σ_g Q((g, e), k)`. -/
theorem psi_apply_split (hpc : IsPlace M bundleSort pc)
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (a : Gh × Xo) (l : Y.Λ.L) (k : Gh) :
    Y.Λ.ψ a (l, k) = ∑ e : Vd, liftPastDual Y a (l, e) * ∑ g : G, Qh (g, e) k := by
  have h := congrFun (congrFun (psi_freeR_unitIns hpc Y) a) (l, k)
  rw [← h, liftPastDual, Matrix.mul_apply, Fintype.sum_prod_type]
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

/-- The lift carried past `Vᵛ` lands on the cut leg: `(Q ⊗ 1) ψ̃ = ψ̃`, entrywise. -/
theorem legHs_liftPastDual_apply (hpc : IsPlace M bundleSort pc)
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (k₀ : Gh) (x : Xo) (z : Y.Λ.L × Vd) :
    ∑ k : Gh, Qh k₀ k * liftPastDual Y (k, x) z = liftPastDual Y (k₀, x) z := by
  have h : (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ)) * liftPastDual Y = liftPastDual Y := by
    rw [liftPastDual, ← Matrix.mul_assoc, lift_Q_psi hpc Y]
  have e := congrFun (congrFun h (k₀, x)) z
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  rw [Fintype.sum_prod_type]
  exact e

/-- **The read of the lift**: `T_{l, x}(c, p) = Σ_g ψ̃((g, c), x; l, p)`, the lift `l` carried past `Vᵛ`, cut at the
place, the lists read by `𝟙^*`, at the letter `x` of the object. -/
def liftDualRead (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (l : Y.Λ.L) (x : Xo) :
    Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun c p => ∑ g : G, liftPastDual Y ((g, (c, ())), x) (l, (p, ()))

/-- **The action of the lift through its reads**: `υ_l = Σ_x a(x) (T_{l, x} ⊗ 1)`. -/
theorem placeSlice_liftPairAct (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)
    (a : Xo → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (l : Y.Λ.L) :
    placeSlice (liftPairAct Y a) l = ∑ x, a x * (liftDualRead Y l x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) := by
  ext o p
  simp only [placeSlice, Matrix.submatrix_apply, id, liftPairAct, Matrix.of_apply, Matrix.sum_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, liftDualRead, Finset.sum_mul, Finset.mul_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (β := ℂ)]
  refine (Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun g _ => by ring

/-- **The product of two lifted reads through the cut leg** (Lemma 15.68: the cuts with two different labels are
orthogonal): `Σ_g Σ_k ψ((g, c), x₁; h, k) ψ̃(k, x₂; h', p) = (T_{h, x₁} T_{h', x₂})(c, p)`. -/
theorem psi_liftPastDual_read (hpc : IsPlace M bundleSort pc)
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (h h' : Y.Λ.L) (x₁ x₂ : Xo) (c p : Fin q) :
    ∑ g : G, ∑ k : Gh, Y.Λ.ψ ((g, (c, ())), x₁) (h, k) * liftPastDual Y (k, x₂) (h', (p, ())) =
      (liftDualRead Y h x₁ * liftDualRead Y h' x₂) c p := by
  simp only [psi_apply_split hpc Y, Finset.sum_mul]
  have e : ∀ g : G, ∑ k : Gh, ∑ e : Vd, liftPastDual Y ((g, (c, ())), x₁) (h, e) * (∑ g'' : G, Qh (g'', e) k) *
      liftPastDual Y (k, x₂) (h', (p, ())) =
      ∑ e : Vd, liftPastDual Y ((g, (c, ())), x₁) (h, e) * ∑ g'' : G, liftPastDual Y ((g'', e), x₂) (h', (p, ())) := by
    intro g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g'' _ => ?_
    rw [← legHs_liftPastDual_apply hpc Y (g'', e) x₂ (h', (p, ())), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e]
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.prodPUnit (Fin q)) _ _ fun e => ?_
  · simp only [liftDualRead, Matrix.of_apply, Finset.sum_mul]
    rfl

/-- **The product of two lifts reads its input on the product over `𝒪`**: `ψ_Π (bal ⊗ 1) = ψ_Π`, the left action
on the second lift being carried to `H` by `ψ` and absorbed by the balance of the first. -/
theorem prodPsi_balance (hpc : IsPlace M bundleSort pc)
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) :
    prodPsi Y Y * (balanceWith bundleSort Y.Λ.bim.r Y.Λ.bim.l ⊗ₖ (1 : Matrix Gh Gh ℂ)) = prodPsi Y Y := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hB := psi_balance hpc Y
  refine psiBlk_ext fun ⟨x, x'⟩ ⟨h, h'⟩ => ?_
  rw [psiBlk_mapL, psiBlk_prodPsi, Fintype.sum_prod_type]
  simp only [balanceWith_bundle hM, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_smul, psiBlk_prodPsi]
  -- the left action on the second lift, carried to `H`
  have hl : ∀ (g : G) (k : Y.Λ.L), ∑ k' : Y.Λ.L, (Y.Λ.bim.r (bpt g) k h * Y.Λ.bim.l (bpt g) k' h') •
      (psiBlk Y.Λ.ψ x k * psiBlk Y.Λ.ψ x' k') =
      (Y.Λ.bim.r (bpt g) k h • psiBlk Y.Λ.ψ x k) * adjLeft (Y := Vd) (shoreFamily M) bundleSort (bpt g) *
        psiBlk Y.Λ.ψ x' h' := by
    intro g k
    rw [Matrix.mul_assoc, lift_psiBlk_left Y, Matrix.mul_sum]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    exact Finset.sum_congr rfl fun k' _ => by rw [mul_comm]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul] at hl ⊢
  have e2 : ∀ g : G, ∑ k : Y.Λ.L, ∑ k' : Y.Λ.L, (Y.Λ.bim.r (bpt g) k h * Y.Λ.bim.l (bpt g) k' h') •
      (psiBlk Y.Λ.ψ x k * psiBlk Y.Λ.ψ x' k') =
      psiBlk (Y.Λ.ψ * (Y.Λ.bim.r (bpt g) ⊗ₖ adjLeft (Y := Vd) (shoreFamily M) bundleSort (bpt g))) x h *
        psiBlk Y.Λ.ψ x' h' := by
    intro g
    simp only [hl]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 1
    rw [show Y.Λ.bim.r (bpt g) ⊗ₖ adjLeft (Y := Vd) (shoreFamily M) bundleSort (bpt g) =
        (Y.Λ.bim.r (bpt g) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
          ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ adjLeft (Y := Vd) (shoreFamily M) bundleSort (bpt g)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
      ← Matrix.mul_assoc, psiBlk_kronR, psiBlk_mapL, Finset.sum_mul]
  have hsum : ∀ (A : G → Matrix (Y.Λ.L × Gh) (Y.Λ.L × Gh) ℂ),
      psiBlk (Y.Λ.ψ * ∑ g, A g) x h = ∑ g, psiBlk (Y.Λ.ψ * A g) x h := by
    intro A; ext a b
    simp only [psiBlk, Matrix.of_apply, Matrix.mul_sum, Matrix.sum_apply]
  simp only [Finset.sum_smul]
  calc _ = ∑ g : G, ∑ k : Y.Λ.L, ∑ k' : Y.Λ.L, (Y.Λ.bim.r (bpt g) k h * Y.Λ.bim.l (bpt g) k' h') •
        (psiBlk Y.Λ.ψ x k * psiBlk Y.Λ.ψ x' k') := by
        refine Finset.sum_comm.trans ?_
        refine (Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans ?_
        exact Finset.sum_comm
    _ = ∑ g : G, psiBlk (Y.Λ.ψ * (Y.Λ.bim.r (bpt g) ⊗ₖ adjLeft (Y := Vd) (shoreFamily M) bundleSort (bpt g))) x h *
        psiBlk Y.Λ.ψ x' h' := Finset.sum_congr rfl fun g _ => e2 g
    _ = psiBlk Y.Λ.ψ x h * psiBlk Y.Λ.ψ x' h' := by
        rw [← Finset.sum_mul, ← hsum, ← balanceWith_bundle hM, hB]

/-- The product of two lifts, the second carried past `Vᵛ` on the free module: `ψ_Π ψ̃free₂`, entrywise
`Σ_k ψ(a, x₁; h, k) ψ̃(k, x₂; h', p)`. -/
theorem prodPsi_freeR_apply (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (a : Gh) (x₁ x₂ : Xo)
    (h h' : Y.Λ.L) (p : Vd) :
    (prodPsi Y Y * freeR (F := shoreFamily M) Vd (fun η => (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y.Λ.bim.r η))
        (a, (x₁, x₂)) ((h, h'), p) =
      ∑ k : Gh, Y.Λ.ψ (a, x₁) (h, k) * liftPastDual Y (k, x₂) (h', p) := by
  have hF : ∀ (m : (Y.Λ.L × Y.Λ.L) × Gh),
      freeR (F := shoreFamily M) Vd (fun η => (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y.Λ.bim.r η) m ((h, h'), p) =
        if m.1.1 = h then freeR (F := shoreFamily M) Vd Y.Λ.bim.r (m.1.2, m.2) (h', p) else 0 := by
    rintro ⟨⟨l₁, l₂⟩, k₀⟩
    simp only [freeR, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [Matrix.mul_apply]
  simp only [hF, mul_ite, mul_zero]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_ite_eq' Finset.univ h]
  simp only [Finset.mem_univ, ite_true, liftPastDual, Matrix.mul_apply, prodPsi, Matrix.of_apply, Finset.sum_mul,
    Finset.mul_sum]
  simp only [Fintype.sum_prod_type (f := fun i : Y.Λ.L × Gh => _ * (Y.Λ.ψ _ i * _))]
  refine (Finset.sum_congr rfl fun l₂ _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l₂ _ => Finset.sum_congr rfl fun k₀ _ => by ring

/-- **The bundled product through the reads of the lift** (Lemma 15.68, the action is multiplicative, the left-hand
side): with `U` the identification of rule (L2) for `X ⊗ X` and `m^♮` the lift of `m`,
`Σ_g m̲(g; h, h') T_{g, x} = Σ_{x₁, x₂} m(x; x₁, x₂) T_{h, x₁} T_{h', x₂}`, `m̲ = m^♮ U^*`: the product over `𝒪` of the
two lifts is the lift of `X ⊗ X`, carried past `Vᵛ` one lift after the other. -/
theorem liftDualRead_product (hpc : IsPlace M bundleSort pc)
    {Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX}
    {cX₂ : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × (Xo × Xo)) ((Xo × Xo) × (G × strType q (padded T))) ℂ}
    {Y₂ : PlaceLift (M := M) (sort := bundleSort) (pc := pc) (Xo × Xo) cX₂} {U : Matrix (Y.Λ.L × Y.Λ.L) Y₂.Λ.L ℂ}
    (hU : IsProductLift Y Y Y₂ (1 : Matrix (Xo × Xo) (Xo × Xo) ℂ) U)
    {m : Matrix Xo (Xo × Xo) ℂ} {ml : Matrix Y.Λ.L Y₂.Λ.L ℂ} (hml : IsLiftOf Y₂ Y m ml) (h h' : Y.Λ.L) (x : Xo) :
    ∑ g, (ml * Uᴴ) g (h, h') • liftDualRead Y g x =
      ∑ x₁, ∑ x₂, m x (x₁, x₂) • (liftDualRead Y h x₁ * liftDualRead Y h' x₂) := by
  have hmat : liftPastDual Y * ((ml * Uᴴ) ⊗ₖ (1 : Matrix Vd Vd ℂ)) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ m) *
        (prodPsi Y Y * freeR (F := shoreFamily M) Vd (fun η => (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y.Λ.bim.r η)) := by
    rw [liftPastDual, Matrix.mul_assoc, freeR_natural _ (liftedProduct_right hU hml), ← Matrix.mul_assoc,
      liftedProduct_psi hU hml, Matrix.mul_assoc ((1 : Matrix Gh Gh ℂ) ⊗ₖ m), prodPsi_balance hpc Y,
      Matrix.mul_assoc]
  ext c p
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, liftDualRead, Matrix.of_apply, Finset.mul_sum]
  have e : ∀ g₀ : G, ∑ g, (ml * Uᴴ) g (h, h') * liftPastDual Y ((g₀, (c, ())), x) (g, (p, ())) =
      ∑ x₁, ∑ x₂, m x (x₁, x₂) * ∑ k : Gh, Y.Λ.ψ ((g₀, (c, ())), x₁) (h, k) *
        liftPastDual Y (k, x₂) (h', (p, ())) := by
    intro g₀
    have k := congrFun (congrFun hmat ((g₀, (c, ())), x)) ((h, h'), (p, ()))
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at k
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at k
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at k
    rw [Fintype.sum_prod_type (f := fun x₂ : Xo × Xo => m x x₂ * _)] at k
    simp only [prodPsi_freeR_apply] at k
    rw [← k]
    exact Finset.sum_congr rfl fun g _ => mul_comm _ _
  rw [Finset.sum_comm (β := ℂ)]
  simp only [e]
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact psi_liftPastDual_read hpc Y h h' x₁ x₂ c p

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

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "Vd" => strType q [false]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false]
local notation "Qh" => legHs (shoreKindCharts M) bundleSort pc

include xfer roots conj keep positive in
/-- **The loops act on `H` through `ψ`, uncut** (Lemma 15.68), for both orders of the doubled wire:
`ψ_a (1 ⊗ ρ(ŵ)) = Σ_{k, w'} c_{X,𝖢}((w', a), (k, w)) ρ(ŵ') ψ_k`, the cuts by the place being absorbed by `ψ`, which
lives on the cut leg, and commuting with the right action of `ŵ`. -/
theorem psi_loopHat_forward_uncut_all (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
    (hpc : IsPlace M bundleSort pc)
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)))
    (Y : Lifted X) {c : ℝ} (H : HostHyps pc c (X.pass [])) (b : Bool) (w : stringWire d (loopWord b)) (a : X.Xo) :
    psiRow Y a * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ loopHatH d b w) =
      ∑ k, ∑ w', passageBlock (X.loopCross b) a k w' w • (loopHatH d b w' * psiRow Y k) := by
  have hc := loopHatH_comm_legHs (M := M) (d := d) hpc b
  have hQQ := (isPlace_legs hpc).2.1
  have e1 : ∀ w, Qh * loopHatH d b w * Qh = loopHatH d b w * Qh := fun w => by
    rw [hc, Matrix.mul_assoc, hQQ]
  calc psiRow Y a * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ loopHatH d b w)
      = psiRow Y a * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ loopHatH d b w) := by
        rw [psiRow_mul_legHs hpc Y a]
    _ = psiRow Y a * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (Qh * loopHatH d b w * Qh)) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, e1, hc]
    _ = ∑ k, ∑ w', passageBlock (X.loopCross b) a k w' w • (Qh * loopHatH d b w' * Qh * psiRow Y k) :=
        psi_loopHat_forward_all M xfer roots conj keep positive d lxfer hpc X Y H b w a
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w' _ => ?_
        rw [e1, Matrix.mul_assoc, legHs_mul_psiRow hpc Y k]

omit [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem vdualAct_freeR {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (A : Matrix (Fin q) (Fin q) ℂ) :
    ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ vdualAct A) * freeR (F := shoreFamily M) Vd Y.Λ.bim.r =
      freeR (F := shoreFamily M) Vd Y.Λ.bim.r *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Matrix.of fun (e p : Vd) => A p.1 e.1) := by
  rw [freeR, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, vdualAct_insH]

omit [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem psiRow_freeR_apply {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (a : Xo) (k₀ : Gh) (z : Y.Λ.L × Vd) :
    (psiRow Y a * freeR (F := shoreFamily M) Vd Y.Λ.bim.r) k₀ z = liftPastDual Y (k₀, a) z := by
  simp only [psiRow, psiRowOf, liftPastDual, Matrix.mul_apply, Matrix.of_apply]

include xfer roots conj keep positive in
/-- **The loops pass the reads of the lift** (Lemma 15.68): the right action of `ŵ` on `Vᵛ` after the read
`T_{h, x}` is the read after letting the loop pass the object, `T_{h, x} ŵᵀ = Σ_{k, w'} c_{X,𝖢}((w', x), (k, w))
ŵ'ᵀ T_{h, k}`. -/
theorem liftDualRead_loopHat (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
    (hpc : IsPlace M bundleSort pc)
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)))
    (Y : Lifted X) {c : ℝ} (H : HostHyps pc c (X.pass [])) (b : Bool) (w : stringWire d (loopWord b))
    (h : Y.Λ.L) (x : X.Xo) :
    liftDualRead Y h x * (loopHat d b w)ᵀ =
      ∑ k, ∑ w', passageBlock (X.loopCross b) x k w' w • ((loopHat d b w')ᵀ * liftDualRead Y h k) := by
  have key := congrArg (· * freeR (F := shoreFamily M) Vd Y.Λ.bim.r)
    (psi_loopHat_forward_uncut_all M xfer roots conj keep positive d lxfer hpc X Y H b w x)
  simp only [Matrix.sum_mul, Matrix.smul_mul] at key
  rw [Matrix.mul_assoc, vdualAct_freeR, ← Matrix.mul_assoc] at key
  simp only [Matrix.mul_assoc (loopHatH d b _)] at key
  ext c p
  have kE := fun g : G => congrFun (congrFun key (g, (c, ()))) (h, (p, ()))
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at kE
  have sVd : ∀ f : Vd → ℂ, ∑ e, f e = ∑ e : Fin q, f (e, ()) := fun f =>
    Fintype.sum_equiv (Equiv.prodPUnit (Fin q)) _ _ fun _ => rfl
  have E1 : ∀ (N : Matrix Gh (Y.Λ.L × Vd) ℂ) (k₀ : Gh),
      (N * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Matrix.of fun (e p : Vd) => loopHat d b w p.1 e.1)) k₀ (h, (p, ())) =
        ∑ e : Fin q, N k₀ (h, (e, ())) * loopHat d b w p e := by
    intro N k₀
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single h]
    · rw [sVd]; simp
    · intro l _ hl; exact Finset.sum_eq_zero fun e _ => by simp [Matrix.one_apply, hl]
    · simp
  have E2 : ∀ (w' : stringWire d (loopWord b)) (N : Matrix Gh (Y.Λ.L × Vd) ℂ) (g : G),
      ((loopHatH d b w' : Matrix Gh Gh ℂ) * N) (g, (c, ())) (h, (p, ())) = ∑ i : Fin q, loopHat d b w' i c * N (g, (i, ())) (h, (p, ())) := by
    intro w' N g
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single g]
    · rw [sVd]; simp [vdualAct]
    · intro g' _ hg; exact Finset.sum_eq_zero fun e _ => by simp [vdualAct, Ne.symm hg]
    · simp
  simp only [E1, E2] at kE
  have hP : ∀ (a : X.Xo) (k₀ : Gh) (z : Y.Λ.L × Vd),
      (psiRow Y a * freeR (F := shoreFamily M) Vd Y.Λ.bim.r) k₀ z = liftPastDual Y (k₀, a) z :=
    fun a k₀ z => psiRow_freeR_apply M Y a k₀ z
  simp only [hP] at kE
  calc (liftDualRead Y h x * (loopHat d b w)ᵀ) c p
      = ∑ g : G, ∑ e : Fin q, liftPastDual Y ((g, (c, ())), x) (h, (e, ())) * loopHat d b w p e := by
        simp only [Matrix.mul_apply, liftDualRead, Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul]
        exact Finset.sum_comm
    _ = ∑ g : G, ∑ k, ∑ w', passageBlock (X.loopCross b) x k w' w *
          ∑ i : Fin q, loopHat d b w' i c * liftPastDual Y ((g, (i, ())), k) (h, (p, ())) :=
        Finset.sum_congr rfl fun g _ => kE g
    _ = _ := by
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
          liftDualRead, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun w' _ => ?_
        refine Finset.sum_comm.trans ?_
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => by ring

include xfer roots conj keep positive in
/-- **The reads of the lift pass the action of a pair** (Lemma 15.68): `(T_{h, x} ⊗ 1) â(x') =
Σ_{k, z, w'} ι(z, x') c_{X,𝖢}((w', x), (k, z₁)) (ŵ'ᵀ ⊗ ŵ(z₂)) (T_{h, k} ⊗ 1)`, the first letter of the pair being
carried in front of the object by the passage. -/
theorem liftDualRead_pairHatAct (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
    (hpc : IsPlace M bundleSort pc)
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)))
    (Y : Lifted X) {c : ℝ} (H : HostHyps pc c (X.pass [])) (b : Bool) (ι : Matrix (stringWire d (pairWord b)) X.Xo ℂ)
    (h : Y.Λ.L) (x x' : X.Xo) :
    (liftDualRead Y h x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * pairHatAct d b ι x' =
      ∑ k, ∑ z, ∑ w', (ι z x' * passageBlock (X.loopCross b) x k w' (pairSplit d b z).1) •
        (((loopHat d b w')ᵀ ⊗ₖ loopHat d b (pairSplit d b z).2) *
          (liftDualRead Y h k ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) := by
  rw [pairHatAct_eq_coord_sum, Matrix.mul_sum]
  simp only [Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    liftDualRead_loopHat M xfer roots conj keep positive d lxfer hpc X Y H b _ h x, ← sum_kron_const,
    Matrix.smul_kronecker, Matrix.mul_one, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

include xfer roots conj keep positive in
/-- **The action `υ_J` of the bundle of `J` (`b = true`) or `J′` (`b = false`) on the doubled wire is multiplicative**
(Lemma 15.68): `υ_h υ_{h'} = Σ_g m̲_J(g; h, h') υ_g`, the product clause of an action of the code of the bundle. On
the left the second pair acts first and the lift of the first pair is then carried past a dual leg on which the first
letter of the second pair has acted, which is letting that letter pass the object; on the right the product of the
two lifts over the lists is the lift of `J ⊗ J`, carried past the letter one lift after the other and cut at the
place, where it acts by `m_J`; the two agree by the product of pairs (`pairHatAct_pairsMul₀`), and the factor
`c^{-1/2}` occurs twice on either side. -/
theorem bundlePairAct_mul (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
    (hpc : IsPlace M bundleSort pc) (b : Bool) :
    ∀ h h', placeSlice (bundlePairAct M xfer roots conj keep positive d hpc b) h *
        placeSlice (bundlePairAct M xfer roots conj keep positive d hpc b) h' =
      ∑ g, (pairLoopsWithProduct M xfer roots conj keep positive d hpc b).code.m g (h, h') •
        placeSlice (bundlePairAct M xfer roots conj keep positive d hpc b) g := by
  intro h h'
  have hι : (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.inclᴴ *
      (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.incl = 1 :=
    (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.iso
  have hp := pairLoopsRange_range (M := M) (d := d) (sort := bundleSort) (pc := pc)
    (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)) xfer conj keep b
  have H := longerHostHyps M xfer roots conj keep positive d bundleSort hpc
    (pairLoopsBundle M xfer roots conj keep positive d hpc b).X
  have hυ : ∀ l, placeSlice (bundlePairAct M xfer roots conj keep positive d hpc b) l =
      (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc b) : ℝ) : ℂ))⁻¹ •
        ∑ x, pairHatAct d b (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.incl x *
          (liftDualRead (pairLoopsBundle M xfer roots conj keep positive d hpc b).base l x ⊗ₖ
            (1 : Matrix (Fin q) (Fin q) ℂ)) := fun l => by
    rw [bundlePairAct, placeSlice_smul, placeSlice_liftPairAct]
  rw [hυ, hυ]
  simp only [hυ]
  refine act_mul_of_reads _ _ _ (pairsMul₀ d b (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.incl) _ h h'
    (fun x k x' z w' => (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.incl z x' *
      passageBlock ((pairLoopsBundle M xfer roots conj keep positive d hpc b).X.loopCross b) x k w' (pairSplit d b z).1)
    (fun z w' => (loopHat d b w')ᵀ ⊗ₖ loopHat d b (pairSplit d b z).2) ?_ ?_ ?_
  · intro x
    exact liftDualRead_product hpc (pairLoopsWithProduct M xfer roots conj keep positive d hpc b).hU
      (pairLoopsWithProduct M xfer roots conj keep positive d hpc b).hml h h' x
  · intro x x'
    exact liftDualRead_pairHatAct M xfer roots conj keep positive d lxfer hpc
      (pairLoopsBundle M xfer roots conj keep positive d hpc b).X (pairLoopsBundle M xfer roots conj keep positive d hpc b).base
      H b _ h x x'
  · intro k x'
    exact pairHatAct_pairsMul₀ d S.charts.rightForm S.charts.leftForm b hι hp k x'

end Bundles

end SymPlGH.Paper.Section15Steps
