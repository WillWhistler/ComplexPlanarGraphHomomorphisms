module

public import SymPlGH.Paper.Section14MonoFrameSwap

/-!
# Frames whose fused crossing is monomial: the basis of the regular range

For a code family with `FusedMono` and a slot resolution `Rs` of the frame on `sort`, the images `basisVec τ` of the
regular tuples are an orthonormal basis of the regular range (2a); the product is pointwise in it (2b); the slot
action moves it (2c); the unit is its sum (2d); the idempotents are the sums over sets of regular tuples (2e); and a
carrier passes it by the cabled passage blocks (2g).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.MonoFrame

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Opened Equiv
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {N : ℕ} (sort : Fin N → σ)

open Classical in
theorem regularProjectionOn_mulVec (h : FusedMono F) (w : F.Tup sort → ℂ) :
    F.regularProjectionOn sort *ᵥ w = fun x => if IsRegularTup F sort x then w x else 0 := by
  funext x
  simp only [mulVec, dotProduct, monoRegular F h N sort x]
  by_cases hr : IsRegularTup F sort x
  · simp [hr]
  · simp [hr]

/-- A vector supported on the regular tuples is fixed by the regular projection. -/
theorem regularProjectionOn_mulVec_of_support (h : FusedMono F) (w : F.Tup sort → ℂ)
    (hw : ∀ x, ¬ IsRegularTup F sort x → w x = 0) : F.regularProjectionOn sort *ᵥ w = w := by
  classical
  rw [regularProjectionOn_mulVec F sort h]
  funext x
  by_cases hr : IsRegularTup F sort x
  · simp [hr]
  · simp [hr, hw x hr]

/-- The images of two vectors under a Kronecker product of two matrices. -/
theorem kronecker_mulVec_tensor {V W A B : Type} [Fintype A] [Fintype B] (M : Matrix V A ℂ) (M' : Matrix W B ℂ)
    (u : A → ℂ) (v : B → ℂ) :
    (M ⊗ₖ M') *ᵥ (fun p => u p.1 * v p.2) = fun p => (M *ᵥ u) p.1 * (M' *ᵥ v) p.2 := by
  funext p
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- **The frame product is pointwise on vectors.** -/
theorem frameMul_mulVec_tensor (h : FusedMono F) (f g : F.Tup sort → ℂ) :
    F.frameMul sort *ᵥ (fun xy => f xy.1 * g xy.2) = fun z => f z * g z := by
  funext z
  simp only [mulVec, dotProduct, monoFrameMul F h N sort z, Fintype.sum_prod_type, ite_and, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single z]
  · rw [Finset.sum_eq_single z]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · intro b _ hb
    simp only [hb, ↓reduceIte, Finset.sum_const_zero]
  · simp

theorem compMul_mulVec_tensor (h : FusedMono F) {k : ℕ} (ι : Matrix (F.Tup sort) (Fin k) ℂ) (e e' : Fin k → ℂ) :
    F.compMul sort ι *ᵥ (fun ab => e ab.1 * e' ab.2) = ιᴴ *ᵥ fun z => (ι *ᵥ e) z * (ι *ᵥ e') z := by
  rw [compMul, ← mulVec_mulVec, ← mulVec_mulVec, kronecker_mulVec_tensor, frameMul_mulVec_tensor F sort h]

section Resolution

variable {k : ℕ} (Rs : F.SlotResolution sort k)

open Classical in
theorem iota_mulVec_basisVec (h : FusedMono F) (τ : F.Tup sort) :
    Rs.ι *ᵥ basisVec F sort Rs τ = fun x => if x = τ ∧ IsRegularTup F sort τ then 1 else 0 := by
  classical
  rw [basisVec, mulVec_mulVec, Rs.range, regularProjectionOn_mulVec F sort h]
  funext x
  by_cases hx : x = τ
  · subst hx; by_cases hr : IsRegularTup F sort x <;> simp [hr]
  · simp [hx]

theorem iota_basisVec (h : FusedMono F) (τ : F.Tup sort) (hr : IsRegularTup F sort τ) :
    Rs.ι *ᵥ basisVec F sort Rs τ = Pi.single τ 1 := by
  rw [iota_mulVec_basisVec F sort Rs h]
  funext x
  by_cases hx : x = τ
  · subst hx; simp [hr]
  · simp [hx]

theorem basisVec_eq_zero (h : FusedMono F) (τ : F.Tup sort) (hr : ¬ IsRegularTup F sort τ) :
    basisVec F sort Rs τ = 0 := by
  have h0 : Rs.ι *ᵥ basisVec F sort Rs τ = 0 := by
    rw [iota_mulVec_basisVec F sort Rs h]
    funext x
    simp [hr]
  have : basisVec F sort Rs τ = Rs.ιᴴ *ᵥ (Rs.ι *ᵥ basisVec F sort Rs τ) := by
    rw [mulVec_mulVec, Rs.iso, one_mulVec]
  rw [this, h0, mulVec_zero]

/-- (2a) -/
theorem monoBasis : MonoBasis F sort Rs := fun h τ =>
  ⟨iota_basisVec F sort Rs h τ, basisVec_eq_zero F sort Rs h τ⟩

/-- (2b) -/
theorem monoCompMul : MonoCompMul F sort Rs := by
  intro h x y hx hy
  rw [compMul_mulVec_tensor F sort h, iota_basisVec F sort Rs h x hx, iota_basisVec F sort Rs h y hy]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, basisVec]
    congr 1
    funext z
    by_cases hz : z = x <;> simp [hz]
  · rw [ite_eq_right hxy]
    have : (fun z => (Pi.single x 1 : F.Tup sort → ℂ) z * (Pi.single y 1 : F.Tup sort → ℂ) z) = 0 := by
      funext z
      by_cases hz : z = x
      · subst hz; simp [hxy]
      · simp [Pi.single_apply, hz]
    rw [this, mulVec_zero]

theorem isRegularTup_moveTup (g : SlotPerm (F.slotCount sort)) (τ : F.Tup sort) (hr : IsRegularTup F sort τ) :
    IsRegularTup F sort (moveTup F sort g τ) := by
  change Function.Injective (F.sectorEmb sort (moveTup F sort g τ))
  rw [sectorEmb_moveTup]
  exact hr.comp (slotPerm sort g).symm.injective

/-- (2c) -/
theorem monoAlpha : MonoAlpha F sort Rs := by
  intro h g τ hr
  refine ⟨isRegularTup_moveTup F sort g τ hr, 1, by simp, ?_⟩
  rw [one_smul, Rs.α_def, ← mulVec_mulVec, ← mulVec_mulVec, iota_basisVec F sort Rs h τ hr,
    slotExchange_mulVec_single F h, basisVec]

theorem frameUnit_eq_sum : F.frameUnit sort = ∑ τ : F.Tup sort, Pi.single τ 1 := by
  funext x
  simp [frameUnit, Finset.sum_apply, Pi.single_apply]

/-- (2d) -/
theorem monoCompUnit : MonoCompUnit F sort Rs := by
  intro h
  classical
  rw [compUnit, frameUnit_eq_sum, Matrix.mulVec_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hr : IsRegularTup F sort τ
  · rw [ite_eq_left hr]; rfl
  · rw [ite_eq_right hr, ← basisVec_eq_zero F sort Rs h τ hr]; rfl

/-- (2e) -/
theorem monoIdempotents : MonoIdempotents F sort Rs := by
  intro h e
  classical
  set v := Rs.ι *ᵥ e with hvdef
  have he : e = Rs.ιᴴ *ᵥ v := by rw [hvdef, mulVec_mulVec, Rs.iso, one_mulVec]
  have hv : ∀ z, ¬ IsRegularTup F sort z → v z = 0 := by
    intro z hz
    have : v = F.regularProjectionOn sort *ᵥ v := by
      rw [← Rs.range, ← mulVec_mulVec, ← he]
    rw [this, regularProjectionOn_mulVec F sort h]
    simp [hz]
  rw [compMul_mulVec_tensor F sort h, ← hvdef]
  constructor
  · intro H
    have hsq : (fun z => v z * v z) = v := by
      have h1 : Rs.ι *ᵥ (Rs.ιᴴ *ᵥ fun z => v z * v z) = fun z => v z * v z := by
        rw [mulVec_mulVec, Rs.range]
        apply regularProjectionOn_mulVec_of_support F sort h
        intro z hz
        simp [hv z hz]
      rw [← h1, H]
    have h01 : ∀ z, v z = 0 ∨ v z = 1 := by
      intro z
      have hz := congrFun hsq z
      have : v z * (v z - 1) = 0 := by rw [mul_sub, hz, mul_one, sub_self]
      rcases mul_eq_zero.mp this with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    refine ⟨Finset.univ.filter fun z => v z = 1, ?_, ?_⟩
    · intro τ hτ
      by_contra hr
      have h1 := (Finset.mem_filter.mp hτ).2
      rw [hv τ hr] at h1
      exact zero_ne_one h1
    · have hvs : v = ∑ τ ∈ Finset.univ.filter (fun z => v z = 1), (Pi.single τ 1 : F.Tup sort → ℂ) := by
        funext z
        rw [Finset.sum_apply]
        simp only [Pi.single_apply, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases h01 z with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [he]
      conv_lhs => rw [hvs]
      rw [Matrix.mulVec_sum]
      rfl
  · rintro ⟨S, hS, rfl⟩
    have hvS : v = ∑ τ ∈ S, (Pi.single τ 1 : F.Tup sort → ℂ) := by
      rw [hvdef, Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun τ hτ => iota_basisVec F sort Rs h τ (hS τ hτ)
    have hsq : (fun z => v z * v z) = v := by
      rw [hvS]
      funext z
      rw [Finset.sum_apply]
      simp only [Pi.single_apply, Finset.sum_ite_eq]
      split_ifs <;> simp
    rw [hsq, hvdef, mulVec_mulVec, Rs.iso, one_mulVec]

/-- The cabled passage of the codes of the slots is the cabled fused passage on the sector. -/
theorem cableBlocks_sectorEmb {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (τ' τ : F.Tup sort) :
    cableBlocks (fun i => P.pass (sort i)) τ' τ =
      cableBlocks (fun _ : Fin N => F.fusedPass P) (F.sectorEmb sort τ') (F.sectorEmb sort τ) := by
  unfold cableBlocks
  congr 2
  funext i
  exact (F.carrierBlock_mk P (sort i) (τ' i) (τ i)).symm

/-- (2g) -/
theorem monoCompPass : MonoCompPass F sort Rs := by
  intro h Y _ _ P τ hr z
  have hin : (Rs.ι ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ
      (fun rz => basisVec F sort Rs τ rz.1 * (if rz.2 = z then 1 else 0)) = Pi.single (τ, z) 1 := by
    have e : (fun rz : Fin k × Y => basisVec F sort Rs τ rz.1 * (if rz.2 = z then 1 else 0)) =
        fun rz => basisVec F sort Rs τ rz.1 * (Pi.single z 1 : Y → ℂ) rz.2 := by
      funext rz; simp [Pi.single_apply]
    rw [e, kronecker_mulVec_tensor, iota_basisVec F sort Rs h τ hr, one_mulVec]
    funext p
    simp only [Pi.single_apply, Prod.ext_iff]
    split_ifs <;> simp_all
  rw [compPass, ← mulVec_mulVec, ← mulVec_mulVec, hin, mulVec_single_one]
  funext yr
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single yr.1 (fun b _ hb => Finset.sum_eq_zero fun _ _ => ite_eq_right (Ne.symm hb)) (by simp)]
  simp only [↓reduceIte]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  rw [framePassage, cablePass, cableBlocks_sectorEmb F sort P τ' τ, basisVec, mulVec_single_one]

end Resolution

end SymPlGH.Paper.MonoFrame
