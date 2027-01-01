module

public import SymPlGH.Evaluation.Odd.Fine.FrameBaseChange
public import SymPlGH.Evaluation.Frames.FrameRestrictCount
public import SymPlGH.Evaluation.Frames.FrameCableCopy
public import SymPlGH.Evaluation.Frames.SlotPointed

/-!
# The exchange of two slots on the sector, and the exchange of the first two slots (Lemma 13.27)

Lemma 13.27, Lemma 15.16 (two slots of one
sort: the slot of the second shore is brought next to the cell by exchanges of slots before it, and the exchange fixes
the equality test of its two slots, the code diagonal identity `RΔ = Δ`).

For slots of sorts `w`, `J` the inclusion of the sector of `w` in the fused frame and `ρ` the coherent exchange
representation of the fused code, the exchange of two slots `i`, `j` on the sector is
`swapExchange w i j = Jᴴ ρ(i j) J`.

* `slotExchange_slotTransposition`: the exchange of the transposition of two slots of one sort is the exchange of their
  positions.
* `swapExchange_succ`: an exchange of two slots after the first is the identity on the first slot tensored with the
  exchange on the other slots (the coherent exchange is local, `physicalExchangeRepresentation_viaEmbedding`).
* `frontSwap w` and `frontSwapMat w = J'ᴴ ρ(0 1) J`: the sorts with the first two slots exchanged, and the unitary
  between the two sectors (`frontSwapMat_iso`, `frontSwapMat_coiso`). It carries the regular projection of `w` to that
  of `frontSwap w` (`frontSwapMat_regular`: the regular projection commutes with every exchange) and the exchange of the
  slots `0`, `a` to the exchange of the slots `1`, `a` (`frontSwapMat_exchange`); its entries are those of the two-port
  exchange on the first two slots and the identity on the others (`frontSwapMat_cons`).
* `PairOpened.frontSwap`: hence a matrix opened by the slots before the last two, conjugated by `frontSwapMat`, is
  opened by the same slots, with the same matrix of the last two (`firstOpened_two_intertwine`).
* On three slots, the last two of different sorts and the first of the sort of slot `a`: the regular projection is
  `1 − e` with `e` the pair test of slots `0` and `a` (`regularProjectionOn_three`), and the exchange of these slots
  fixes `e` on both sides (`swapExchange_mul_headTest`, `headTest_mul_swapExchange`, from `fρ_swap_mul_fTest`: the code
  diagonal identity `RΔ = Δ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition Equiv Finset
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- **The sorts with the first two slots exchanged.** -/
def frontSwap {m : ℕ} (w : Fin (m + 2) → σ) : Fin (m + 2) → σ :=
  Fin.cons (w 1) (Fin.cons (w 0) (fun i : Fin m => w i.succ.succ) : Fin (m + 1) → σ)

/-- The word permuted by the swap `(0 1)` is the front swap. -/
theorem frontSwap_eq {m : ℕ} (w : Fin (m + 2) → σ) :
    (fun i => w ((swap (0 : Fin (m + 2)) 1)⁻¹ i)) = frontSwap w := by
  funext i
  rw [swap_inv]
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · rw [swap_apply_left]
    rfl
  · rw [Fin.succ_zero_eq_one, swap_apply_right]
    rfl
  · have h0 : (k.succ.succ : Fin (m + 2)) ≠ 0 := Fin.succ_ne_zero _
    have h1 : (k.succ.succ : Fin (m + 2)) ≠ 1 := fun h =>
      Fin.succ_ne_zero k (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))
    rw [swap_apply_of_ne_of_ne h0 h1]
    rfl

namespace CodeFamily

variable (F : CodeFamily σ)

/-- **The coherent exchange of two slots** `i`, `j` on the frame on `w`: the fused exchange of the transposition read
on the sector. -/
def swapExchange {m : ℕ} (w : Fin (m + 2) → σ) (i j : Fin (m + 2)) : Matrix (F.Tup w) (F.Tup w) ℂ :=
  (F.sectorMat w)ᴴ * F.fρ m (swap i j) * F.sectorMat w

/-- The swap exchange of two slots is symmetric in them. -/
theorem swapExchange_comm {m : ℕ} (w : Fin (m + 2) → σ) (i j : Fin (m + 2)) :
    F.swapExchange w i j = F.swapExchange w j i := by
  rw [swapExchange, swapExchange, Equiv.swap_comm]

/-- The slot permutation exchanging two slots of one sort exchanges their positions. -/
theorem slotPerm_slotTransposition {n : ℕ} (sort : Fin (n + 2) → σ) (s₀ : σ)
    (i₀ i₁ : Fin (F.slotCount sort s₀)) :
    slotPerm sort (Function.update 1 s₀ (swap i₀ i₁)) = swap (F.slotAt sort s₀ i₀) (F.slotAt sort s₀ i₁) := by
  apply Equiv.ext
  intro p
  obtain ⟨⟨s, k⟩, rfl⟩ : ∃ q, (slotSigma sort).symm q = p := ⟨slotSigma sort p, (slotSigma sort).symm_apply_apply p⟩
  rw [slotPerm_symm_mk]
  by_cases hs : s = s₀
  · subst hs
    rw [Function.update_self]
    have hinj : Function.Injective (F.slotAt sort s) := F.slotAt_injective s
    exact (hinj.swap_apply i₀ i₁ k).symm
  · rw [Function.update_of_ne hs, Pi.one_apply, Perm.one_apply]
    have hne : ∀ j : Fin (F.slotCount sort s₀), (slotSigma sort).symm ⟨s, k⟩ ≠ F.slotAt sort s₀ j := by
      intro j e
      apply hs
      have := congrArg sort e
      rw [slotSigma_symm_sort sort ⟨s, k⟩, F.sort_slotAt (sort := sort) s₀ j] at this
      exact this
    exact (swap_apply_of_ne_of_ne (hne i₀) (hne i₁)).symm

/-- **The exchange of the transposition of two slots of one sort** is the exchange of their positions. -/
theorem slotExchange_slotTransposition {n : ℕ} (sort : Fin (n + 2) → σ) (s₀ : σ)
    (i₀ i₁ : Fin (F.slotCount sort s₀)) :
    F.slotExchange sort (Function.update 1 s₀ (swap i₀ i₁)) =
      F.swapExchange sort (F.slotAt sort s₀ i₀) (F.slotAt sort s₀ i₁) := by
  unfold slotExchange swapExchange
  rw [F.slotPerm_slotTransposition sort s₀ i₀ i₁]
  rfl

/-- The adjoint of a coherent exchange is the inverse exchange. -/
theorem fρ_conjTranspose (m : ℕ) (π : Perm (Fin (m + 2))) : (F.fρ m π)ᴴ = F.fρ m π⁻¹ :=
  physicalExchangeRepresentation_conjTranspose F.fR F.fR_square F.fR_braid F.fR_adjoint π

/-- The slot permutation matrix is an isometry. -/
theorem fρ_conjTranspose_mul (m : ℕ) (π : Perm (Fin (m + 2))) : (F.fρ m π)ᴴ * F.fρ m π = 1 := by
  rw [F.fρ_conjTranspose, ← map_mul, inv_mul_cancel, map_one]

/-- The slot permutation matrix is a coisometry. -/
theorem fρ_mul_conjTranspose (m : ℕ) (π : Perm (Fin (m + 2))) : F.fρ m π * (F.fρ m π)ᴴ = 1 := by
  rw [F.fρ_conjTranspose, ← map_mul, mul_inv_cancel, map_one]

/-- **The exchange of two ports after the first** is the identity on the first port tensored with their exchange. -/
theorem fρ_swap_succ {n : ℕ} (i j : Fin (n + 2)) :
    F.fρ (n + 1) (swap i.succ j.succ) = localizeMatrix (Fin.succEmb (n + 2)) (F.fρ n (swap i j)) := by
  have h := physicalExchangeRepresentation_viaEmbedding F.fR F.fR_square F.fR_braid (Fin.succEmb (n + 2))
    (succEmb_consecutive (n + 1)) (swap i j)
  rw [viaEmbeddingHom_swap] at h
  exact h

/-- **An exchange of two slots after the first** is the identity on the first slot tensored with the exchange of the
two slots among the others. -/
theorem swapExchange_succ {n : ℕ} (w : Fin ((n + 1) + 2) → σ) (i j : Fin (n + 2)) :
    F.swapExchange w i.succ j.succ = F.headKron w (F.swapExchange (tailSort w) i j) := by
  unfold swapExchange
  rw [F.fρ_swap_succ i j]
  exact F.sectorMat_localize_succ w _

/-- The head Kronecker product of the identity is the identity. -/
theorem headKron_one {n : ℕ} (w : Fin ((n + 1) + 2) → σ) : F.headKron w 1 = 1 := by
  ext x y
  simp only [headKron, of_apply, Matrix.one_apply, F.tup_eq_iff w x y]
  by_cases h0 : x 0 = y 0 <;> simp [h0]

/-! ### Three slots: the regular projection and the pair test -/

/-- A pair test between slots of different sorts vanishes on the sector. -/
theorem headTest_eq_zero {n : ℕ} (w : Fin ((n + 1) + 2) → σ) (j : Fin (n + 2)) (h : w 0 ≠ w j.succ) :
    F.headTest w j = 0 := by
  have hΛJ : F.sortProjection w * F.sectorMat w = F.sectorMat w := by
    rw [← F.sectorMat_range w, Matrix.mul_assoc, F.sectorMat_iso w, Matrix.mul_one]
  have key : F.fTest (n + 1) 0 j.succ * F.sectorMat w = 0 := by
    rw [← hΛJ, ← Matrix.mul_assoc, F.fTest_sortProjection_eq_zero (n + 1) w h, Matrix.zero_mul]
  change (F.sectorMat w)ᴴ * F.fTest (n + 1) 0 j.succ * F.sectorMat w = 0
  rw [Matrix.mul_assoc, key, Matrix.mul_zero]

/-- The head tests are self-adjoint. -/
theorem headTest_conjTranspose {n : ℕ} (w : Fin ((n + 1) + 2) → σ) (j : Fin (n + 2)) :
    (F.headTest w j)ᴴ = F.headTest w j := by
  change ((F.sectorMat w)ᴴ * F.fTest (n + 1) 0 j.succ * F.sectorMat w)ᴴ =
    (F.sectorMat w)ᴴ * F.fTest (n + 1) 0 j.succ * F.sectorMat w
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    physicalCopyPairTest_adjoint F.fR F.fR_square F.fR_braid F.fR_adjoint, Matrix.mul_assoc]

/-- **The exchange of two ports fixes their pair test** (the code diagonal identity `RΔ = Δ`). -/
theorem fρ_swap_mul_fTest (m : ℕ) {i j : Fin (m + 2)} (h : i ≠ j) :
    F.fρ m (swap i j) * F.fTest m i j = F.fTest m i j := by
  obtain ⟨τ, h0, h1⟩ := exists_perm_zero_one h
  have cov := physicalCopyPairTest_covariant F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix τ 0 1
  rw [h0, h1] at cov
  have e01 : F.fTest m 0 1 = coordinateEqualityProjection (C := F.Pt) (K := ℂ) (0 : Fin (m + 2)) 1 :=
    physicalCopyPairTest_consecutive F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural (by simp)
  have hs : F.fρ m (swap 0 1) * coordinateEqualityProjection (C := F.Pt) (K := ℂ) (0 : Fin (m + 2)) 1 =
      coordinateEqualityProjection (C := F.Pt) (K := ℂ) (0 : Fin (m + 2)) 1 := by
    have hadj : swap (0 : Fin (m + 2)) 1 = adjacentSwap (0 : Fin (m + 1)) := by
      rw [adjacentSwap, Fin.castSucc_zero, Fin.succ_zero_eq_one]
    have hloc : coordinateEqualityProjection (C := F.Pt) (K := ℂ) (0 : Fin (m + 2)) 1 =
        localizeMatrix (adjacentWirePorts (0 : Fin (m + 1)))
          (coordinateEqualityProjection (C := F.Pt) (K := ℂ) (0 : Fin 2) 1) := by
      rw [localizeMatrix_coordinateEqualityProjection, adjacentWirePorts_zero_zero, adjacentWirePorts_zero_one]
    rw [hadj, physicalExchangeRepresentation_swap, placedExchange, hloc, ← map_mul,
      exchange_mul_coordinateEqualityProjection F.fR F.fR_fix]
  have hswap : swap i j = τ * swap 0 1 * τ⁻¹ := by rw [← h0, ← h1, swap_apply_apply]
  have cov' : F.fTest m i j = F.fρ m τ * F.fTest m 0 1 * F.fρ m τ⁻¹ := cov.symm
  rw [cov', hswap, map_mul, map_mul, e01]
  calc _ = F.fρ m τ * (F.fρ m (swap 0 1) * ((F.fρ m τ⁻¹ * F.fρ m τ) *
          coordinateEqualityProjection (C := F.Pt) (K := ℂ) (0 : Fin (m + 2)) 1)) * F.fρ m τ⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = F.fρ m τ * coordinateEqualityProjection (C := F.Pt) (K := ℂ) (0 : Fin (m + 2)) 1 * F.fρ m τ⁻¹ := by
        rw [← map_mul, inv_mul_cancel, map_one, Matrix.one_mul, hs]

/-- The swap test for slots `i` and `j` is invariant under the slot transposition of `i` and `j`. -/
theorem fTest_mul_fρ_swap (m : ℕ) {i j : Fin (m + 2)} (h : i ≠ j) :
    F.fTest m i j * F.fρ m (swap i j) = F.fTest m i j := by
  have e := congrArg conjTranspose (F.fρ_swap_mul_fTest m h)
  rwa [conjTranspose_mul, physicalCopyPairTest_adjoint F.fR F.fR_square F.fR_braid F.fR_adjoint,
    F.fρ_conjTranspose, swap_inv] at e

/-- **The exchange of the first slot with slot `a` fixes their pair test on the sector** (left). -/
theorem swapExchange_mul_headTest {n : ℕ} (w : Fin ((n + 1) + 2) → σ) (a : Fin (n + 2)) :
    F.swapExchange w 0 a.succ * F.headTest w a = F.headTest w a := by
  have hJJ := F.sectorMat_range w
  have hΛJ : F.sortProjection w * F.sectorMat w = F.sectorMat w := by
    rw [← hJJ, Matrix.mul_assoc, F.sectorMat_iso w, Matrix.mul_one]
  have hT := F.fTest_sortProjection (n + 1) 0 a.succ w
  have hρT := F.fρ_swap_mul_fTest (n + 1) (Fin.succ_ne_zero a).symm
  unfold swapExchange
  change (F.sectorMat w)ᴴ * F.fρ (n + 1) (swap 0 a.succ) * F.sectorMat w *
      ((F.sectorMat w)ᴴ * F.fTest (n + 1) 0 a.succ * F.sectorMat w) =
    (F.sectorMat w)ᴴ * F.fTest (n + 1) 0 a.succ * F.sectorMat w
  calc (F.sectorMat w)ᴴ * F.fρ (n + 1) (swap 0 a.succ) * F.sectorMat w *
        ((F.sectorMat w)ᴴ * F.fTest (n + 1) 0 a.succ * F.sectorMat w)
      = (F.sectorMat w)ᴴ * (F.fρ (n + 1) (swap 0 a.succ) * ((F.sectorMat w * (F.sectorMat w)ᴴ) *
          F.fTest (n + 1) 0 a.succ) * F.sectorMat w) := by simp only [Matrix.mul_assoc]
    _ = (F.sectorMat w)ᴴ * ((F.fρ (n + 1) (swap 0 a.succ) * F.fTest (n + 1) 0 a.succ) *
          (F.sortProjection w * F.sectorMat w)) := by
        rw [hJJ, ← hT]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hρT, hΛJ, Matrix.mul_assoc]

/-- **The exchange of the first slot with slot `a` fixes their pair test on the sector** (right). -/
theorem headTest_mul_swapExchange {n : ℕ} (w : Fin ((n + 1) + 2) → σ) (a : Fin (n + 2)) :
    F.headTest w a * F.swapExchange w 0 a.succ = F.headTest w a := by
  have hJJ := F.sectorMat_range w
  have hJΛ : (F.sectorMat w)ᴴ * F.sortProjection w = (F.sectorMat w)ᴴ := F.regularProjectionOn_sortProjection w
  have hT := F.fTest_sortProjection (n + 1) 0 a.succ w
  have hTρ := F.fTest_mul_fρ_swap (n + 1) (Fin.succ_ne_zero a).symm
  unfold swapExchange
  change (F.sectorMat w)ᴴ * F.fTest (n + 1) 0 a.succ * F.sectorMat w *
      ((F.sectorMat w)ᴴ * F.fρ (n + 1) (swap 0 a.succ) * F.sectorMat w) =
    (F.sectorMat w)ᴴ * F.fTest (n + 1) 0 a.succ * F.sectorMat w
  calc (F.sectorMat w)ᴴ * F.fTest (n + 1) 0 a.succ * F.sectorMat w *
        ((F.sectorMat w)ᴴ * F.fρ (n + 1) (swap 0 a.succ) * F.sectorMat w)
      = (F.sectorMat w)ᴴ * (F.fTest (n + 1) 0 a.succ * (F.sectorMat w * (F.sectorMat w)ᴴ)) *
          F.fρ (n + 1) (swap 0 a.succ) * F.sectorMat w := by simp only [Matrix.mul_assoc]
    _ = ((F.sectorMat w)ᴴ * F.sortProjection w) * (F.fTest (n + 1) 0 a.succ *
          F.fρ (n + 1) (swap 0 a.succ)) * F.sectorMat w := by
        rw [hJJ, hT]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hTρ, hJΛ]

/-- **On three slots, the last two of different sorts and the first of the sort of slot `a + 1`, the regular projection
is `1 − e`** with `e` the pair test of slot `0` and slot `a + 1`. -/
theorem regularProjectionOn_three (w : Fin ((0 + 1) + 2) → σ) (a : Fin (0 + 2)) (ha : w a.succ = w 0)
    (hC : w 1 ≠ w 2) : F.regularProjectionOn w = 1 - F.headTest w a := by
  have h2 : F.regularProjectionOn (tailSort w) = 1 :=
    Odd.Fine.regularProjectionOn_two (F := F) (tailSort w) hC
  rw [F.regularProjectionOn_succ w, h2, F.headKron_one w, Matrix.one_mul, Fin.sum_univ_two]
  congr 1
  fin_cases a
  · have h1 : F.headTest w 1 = 0 := F.headTest_eq_zero w 1 (fun e => hC (ha.trans e))
    rw [h1, add_zero (F.headTest w 0)]
    rfl
  · have h0 : F.headTest w 0 = 0 := F.headTest_eq_zero w 0 (fun e => hC (e.symm.trans ha.symm))
    rw [h0, zero_add (F.headTest w 1)]
    rfl

/-! ### The exchange of the first two slots -/

/-- The front swap intertwines the sort projections. -/
theorem fρ_swap_sortProjection {m : ℕ} (w : Fin (m + 2) → σ) :
    F.fρ m (swap 0 1) * F.sortProjection w = F.sortProjection (frontSwap w) * F.fρ m (swap 0 1) := by
  rw [F.fusedExchange_sortProjection m (swap 0 1) w, frontSwap_eq]

/-- **The exchange of the first two slots** between the frame on `w` and the frame on `frontSwap w`: the fused exchange
of the first two ports read between the two sectors. -/
def frontSwapMat {m : ℕ} (w : Fin (m + 2) → σ) : Matrix (F.Tup (frontSwap w)) (F.Tup w) ℂ :=
  (F.sectorMat (frontSwap w))ᴴ * F.fρ m (swap 0 1) * F.sectorMat w

/-- The front swap matrix is an isometry. -/
theorem frontSwapMat_iso {m : ℕ} (w : Fin (m + 2) → σ) : (F.frontSwapMat w)ᴴ * F.frontSwapMat w = 1 := by
  have hJJ' := F.sectorMat_range (frontSwap w)
  have hc := F.fρ_swap_sortProjection w
  have hΛJ : F.sortProjection w * F.sectorMat w = F.sectorMat w := by
    rw [← F.sectorMat_range w, Matrix.mul_assoc, F.sectorMat_iso w, Matrix.mul_one]
  unfold frontSwapMat
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc _ = (F.sectorMat w)ᴴ * ((F.fρ m (swap 0 1))ᴴ * ((F.sectorMat (frontSwap w) *
          (F.sectorMat (frontSwap w))ᴴ) * F.fρ m (swap 0 1)) * F.sectorMat w) := by
        simp only [Matrix.mul_assoc]
    _ = (F.sectorMat w)ᴴ * (((F.fρ m (swap 0 1))ᴴ * F.fρ m (swap 0 1)) * (F.sortProjection w * F.sectorMat w)) := by
        rw [hJJ', ← hc]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [F.fρ_conjTranspose_mul, hΛJ, Matrix.one_mul, F.sectorMat_iso]

/-- The front swap matrix is a coisometry. -/
theorem frontSwapMat_coiso {m : ℕ} (w : Fin (m + 2) → σ) : F.frontSwapMat w * (F.frontSwapMat w)ᴴ = 1 := by
  have hJJ := F.sectorMat_range w
  have hc := F.fρ_swap_sortProjection w
  have hJΛ' : (F.sectorMat (frontSwap w))ᴴ * F.sortProjection (frontSwap w) = (F.sectorMat (frontSwap w))ᴴ :=
    F.regularProjectionOn_sortProjection (frontSwap w)
  unfold frontSwapMat
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc _ = (F.sectorMat (frontSwap w))ᴴ * (F.fρ m (swap 0 1) * (F.sectorMat w * (F.sectorMat w)ᴴ)) *
          (F.fρ m (swap 0 1))ᴴ * F.sectorMat (frontSwap w) := by simp only [Matrix.mul_assoc]
    _ = ((F.sectorMat (frontSwap w))ᴴ * F.sortProjection (frontSwap w)) *
          (F.fρ m (swap 0 1) * (F.fρ m (swap 0 1))ᴴ) * F.sectorMat (frontSwap w) := by
        rw [hJJ, hc]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hJΛ', F.fρ_mul_conjTranspose, Matrix.mul_one, F.sectorMat_iso]

/-- **The exchange of the first two slots carries the regular projection** (the regular projection commutes with every
coherent exchange). -/
theorem frontSwapMat_regular {m : ℕ} (w : Fin (m + 2) → σ) :
    F.frontSwapMat w * F.regularProjectionOn w = F.regularProjectionOn (frontSwap w) * F.frontSwapMat w := by
  have hcomm : F.fρ m (swap 0 1) * F.fQ m = F.fQ m * F.fρ m (swap 0 1) :=
    physicalDistinctTupleProjection_commute F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural _
  have hQΛ := F.fusedRegular_sortProjection m w
  have hQΛ' := F.fusedRegular_sortProjection m (frontSwap w)
  have hJJ := F.sectorMat_range w
  have hJJ' := F.sectorMat_range (frontSwap w)
  have hΛJ : F.sortProjection w * F.sectorMat w = F.sectorMat w := by
    rw [← hJJ, Matrix.mul_assoc, F.sectorMat_iso w, Matrix.mul_one]
  have hJΛ' : (F.sectorMat (frontSwap w))ᴴ * F.sortProjection (frontSwap w) = (F.sectorMat (frontSwap w))ᴴ :=
    F.regularProjectionOn_sortProjection (frontSwap w)
  unfold frontSwapMat
  change (F.sectorMat (frontSwap w))ᴴ * F.fρ m (swap 0 1) * F.sectorMat w *
      ((F.sectorMat w)ᴴ * F.fQ m * F.sectorMat w) =
    (F.sectorMat (frontSwap w))ᴴ * F.fQ m * F.sectorMat (frontSwap w) *
      ((F.sectorMat (frontSwap w))ᴴ * F.fρ m (swap 0 1) * F.sectorMat w)
  calc (F.sectorMat (frontSwap w))ᴴ * F.fρ m (swap 0 1) * F.sectorMat w *
        ((F.sectorMat w)ᴴ * F.fQ m * F.sectorMat w)
      = (F.sectorMat (frontSwap w))ᴴ * (F.fρ m (swap 0 1) * ((F.sectorMat w * (F.sectorMat w)ᴴ) * F.fQ m) *
          F.sectorMat w) := by simp only [Matrix.mul_assoc]
    _ = (F.sectorMat (frontSwap w))ᴴ * ((F.fρ m (swap 0 1) * F.fQ m) * (F.sortProjection w * F.sectorMat w)) := by
        rw [hJJ, ← hQΛ]; simp only [Matrix.mul_assoc]
    _ = ((F.sectorMat (frontSwap w))ᴴ * F.sortProjection (frontSwap w)) * F.fQ m * F.fρ m (swap 0 1) *
          F.sectorMat w := by
        rw [hΛJ, hcomm, hJΛ']; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [Matrix.mul_assoc _ (F.sortProjection (frontSwap w)), ← hQΛ', ← hJJ']; simp only [Matrix.mul_assoc]

/-- **The exchange of the first two slots carries the exchange of slots `0`, `a` to that of slots `1`, `a`.** -/
theorem frontSwapMat_exchange {m : ℕ} (w : Fin (m + 2) → σ) {a : Fin (m + 2)} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    F.frontSwapMat w * F.swapExchange w 0 a * (F.frontSwapMat w)ᴴ = F.swapExchange (frontSwap w) 1 a := by
  have hc := F.fρ_swap_sortProjection w
  have hc' : F.sortProjection w * (F.fρ m (swap 0 1))ᴴ =
      (F.fρ m (swap 0 1))ᴴ * F.sortProjection (frontSwap w) := by
    have e := congrArg conjTranspose hc
    rwa [conjTranspose_mul, conjTranspose_mul, F.sortProjection_adjoint, F.sortProjection_adjoint] at e
  have hconj : F.fρ m (swap 0 1) * F.fρ m (swap 0 a) * (F.fρ m (swap 0 1))ᴴ = F.fρ m (swap 1 a) := by
    rw [F.fρ_conjTranspose, ← map_mul, ← map_mul, ← swap_apply_apply, swap_apply_left,
      swap_apply_of_ne_of_ne ha0 ha1]
  have hJJ := F.sectorMat_range w
  have hΛJ' : F.sortProjection (frontSwap w) * F.sectorMat (frontSwap w) = F.sectorMat (frontSwap w) := by
    rw [← F.sectorMat_range (frontSwap w), Matrix.mul_assoc, F.sectorMat_iso, Matrix.mul_one]
  have hJΛ' : (F.sectorMat (frontSwap w))ᴴ * F.sortProjection (frontSwap w) = (F.sectorMat (frontSwap w))ᴴ :=
    F.regularProjectionOn_sortProjection (frontSwap w)
  unfold frontSwapMat swapExchange
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc _ = (F.sectorMat (frontSwap w))ᴴ * (F.fρ m (swap 0 1) * (F.sectorMat w * (F.sectorMat w)ᴴ)) *
          F.fρ m (swap 0 a) * ((F.sectorMat w * (F.sectorMat w)ᴴ) * (F.fρ m (swap 0 1))ᴴ) *
          F.sectorMat (frontSwap w) := by simp only [Matrix.mul_assoc]
    _ = ((F.sectorMat (frontSwap w))ᴴ * F.sortProjection (frontSwap w)) *
          (F.fρ m (swap 0 1) * F.fρ m (swap 0 a) * (F.fρ m (swap 0 1))ᴴ) *
          (F.sortProjection (frontSwap w) * F.sectorMat (frontSwap w)) := by
        rw [hJJ, hc, hc']; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hJΛ', hΛJ', hconj]

/-- **The entries of the exchange of the first two slots**: the two-port exchange on the first two slots, the identity
on the others. -/
theorem frontSwapMat_cons {m : ℕ} (w : Fin (m + 2) → σ) (x₁ : F.X (w 1)) (x₀ : F.X (w 0))
    (ρ' : F.Tup (fun i : Fin m => w i.succ.succ)) (z₀ : F.X (w 0)) (z₁ : F.X (w 1))
    (ρ : F.Tup (fun i : Fin m => w i.succ.succ)) :
    F.frontSwapMat w (Fin.cons x₁ (Fin.cons x₀ ρ')) (Fin.cons z₀ (Fin.cons z₁ ρ)) =
      if ρ' = ρ then F.fR ![⟨w 1, x₁⟩, ⟨w 0, x₀⟩] ![⟨w 0, z₀⟩, ⟨w 1, z₁⟩] else 0 := by
  have hadj : swap (0 : Fin (m + 2)) 1 = adjacentSwap (0 : Fin (m + 1)) := by
    rw [adjacentSwap, Fin.castSucc_zero, Fin.succ_zero_eq_one]
  unfold frontSwapMat
  simp only [Matrix.mul_apply, conjTranspose_apply, sectorMat, of_apply, apply_ite star, star_one, star_zero,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [hadj, physicalExchangeRepresentation_swap, placedExchange, localizeMatrix_apply,
    equalOffPorts_adjacentWirePorts_zero]
  have hoff : ((fun j : Fin m => F.sectorEmb (frontSwap w) (Fin.cons x₁ (Fin.cons x₀ ρ')) j.succ.succ) =
      fun j => F.sectorEmb w (Fin.cons z₀ (Fin.cons z₁ ρ)) j.succ.succ) ↔ ρ' = ρ := by
    constructor
    · intro h
      funext j
      have e : (⟨w j.succ.succ, ρ' j⟩ : F.Pt) = ⟨w j.succ.succ, ρ j⟩ := congrFun h j
      exact eq_of_heq (Sigma.mk.inj e).2
    · rintro rfl
      rfl
  have hl : F.sectorEmb (frontSwap w) (Fin.cons x₁ (Fin.cons x₀ ρ')) ∘ adjacentWirePorts (0 : Fin (m + 1)) =
      ![⟨w 1, x₁⟩, ⟨w 0, x₀⟩] := by
    funext p
    fin_cases p <;> rfl
  have hr : F.sectorEmb w (Fin.cons z₀ (Fin.cons z₁ ρ)) ∘ adjacentWirePorts (0 : Fin (m + 1)) =
      ![⟨w 0, z₀⟩, ⟨w 1, z₁⟩] := by
    funext p
    fin_cases p <;> rfl
  simp only [hoff, hl, hr]

/-- A sum over the tuples split at the first two slots. -/
theorem sum_tup_two {m : ℕ} (w : Fin (m + 2) → σ) {A : Type} [AddCommMonoid A] (f : F.Tup w → A) :
    ∑ c, f c = ∑ c₀ : F.X (w 0), ∑ c₁ : F.X (w 1), ∑ c' : F.Tup (fun i : Fin m => w i.succ.succ),
      f (Fin.cons c₀ (Fin.cons c₁ c')) := by
  rw [F.sum_tup_succ w]
  refine Finset.sum_congr rfl fun c₀ _ => ?_
  rw [F.sum_tup_succ (fun i : Fin (m + 1) => w i.succ)]
  rfl

/-- A sum over the tuples with the first two slots exchanged, split at the first two slots. -/
theorem sum_tup_frontSwap {m : ℕ} (w : Fin (m + 2) → σ) {A : Type} [AddCommMonoid A]
    (f : F.Tup (frontSwap w) → A) :
    ∑ c, f c = ∑ c₁ : F.X (w 1), ∑ c₀ : F.X (w 0), ∑ c' : F.Tup (fun i : Fin m => w i.succ.succ),
      f (Fin.cons c₁ (Fin.cons c₀ c')) := by
  rw [F.sum_tup_succ (frontSwap w)]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [F.sum_tup_succ (fun i : Fin (m + 1) => frontSwap w i.succ)]
  rfl

end CodeFamily

end SymPlGH.Evaluation.Frames

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]

/-- **The opening by the first slot** of a matrix of the other slots: diagonal in the point of the first slot, with the
given matrix at every point. -/
def openHead {n : ℕ} (sort : Fin (n + 1) → σ)
    (f : Matrix (F.Tup (slotTail sort) × Yb) (F.Tup (slotTail sort) × Ya) ℂ) :
    Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ :=
  Matrix.of fun p q => if p.1 0 = q.1 0 then f (Fin.tail p.1, p.2) (Fin.tail q.1, q.2) else 0

/-- Opening the head of `f` gives a matrix first-opened from `f`. -/
theorem firstOpened_openHead {n : ℕ} (sort : Fin (n + 1) → σ)
    (f : Matrix (F.Tup (slotTail sort) × Yb) (F.Tup (slotTail sort) × Ya) ℂ) :
    FirstOpened sort (openHead sort f) f := by
  intro x ρ y x' ρ' y'
  simp only [openHead, of_apply, Fin.cons_zero, Fin.tail_cons]

/-- `1 ⊗ A` on the slots after the first, tensored with the identity of the letters, is opened by the first slot. -/
theorem firstOpened_headKron {n : ℕ} {w : Fin ((n + 1) + 2) → σ} {Y : Type} [Fintype Y] [DecidableEq Y]
    (A : Matrix (F.Tup (CodeFamily.tailSort w)) (F.Tup (CodeFamily.tailSort w)) ℂ) :
    FirstOpened w (F.headKron w A ⊗ₖ (1 : Matrix Y Y ℂ)) (A ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  intro x ρ y x' ρ' y'
  simp only [kroneckerMap_apply, CodeFamily.headKron, of_apply, Fin.cons_zero, Fin.tail_cons]
  split_ifs <;> simp

/-- **A matrix acting on the first two slots intertwines a matrix opened by those slots with the opening of the same
matrix of the others on the exchanged sorts**: `M Uᴴ = Uᴴ N`, for `U` the identity on the other slots times a matrix
`u` of the first two. -/
theorem firstOpened_two_intertwine {m : ℕ} {w : Fin (m + 2) → σ} {U : Matrix (F.Tup (frontSwap w)) (F.Tup w) ℂ}
    (u : F.X (w 1) → F.X (w 0) → F.X (w 0) → F.X (w 1) → ℂ)
    (hU : ∀ (x₁ : F.X (w 1)) (x₀ : F.X (w 0)) (ρ' : F.Tup (fun i : Fin m => w i.succ.succ)) (z₀ : F.X (w 0))
      (z₁ : F.X (w 1)) (ρ : F.Tup (fun i : Fin m => w i.succ.succ)),
      U (Fin.cons x₁ (Fin.cons x₀ ρ')) (Fin.cons z₀ (Fin.cons z₁ ρ)) = if ρ' = ρ then u x₁ x₀ z₀ z₁ else 0)
    {M : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ}
    {g : Matrix (F.Tup (slotTail w) × Yb) (F.Tup (slotTail w) × Ya) ℂ}
    {h : Matrix (F.Tup (slotTail (slotTail w)) × Yb) (F.Tup (slotTail (slotTail w)) × Ya) ℂ}
    (hM : FirstOpened w M g) (hg : FirstOpened (slotTail w) g h)
    {N : Matrix (F.Tup (frontSwap w) × Yb) (F.Tup (frontSwap w) × Ya) ℂ}
    {g' : Matrix (F.Tup (slotTail (frontSwap w)) × Yb) (F.Tup (slotTail (frontSwap w)) × Ya) ℂ}
    (hN : FirstOpened (frontSwap w) N g') (hg' : FirstOpened (slotTail (frontSwap w)) g' h) :
    M * (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)) = (Uᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)) * N := by
  have hM₁ : ∀ (x : F.X (w 0)) (ρ₁ : F.Tup (slotTail w)) (y : Yb) (x' : F.X (w 0)) (ρ₁' : F.Tup (slotTail w))
      (y' : Ya), M ((Fin.cons x ρ₁ : F.Tup w), y) ((Fin.cons x' ρ₁' : F.Tup w), y') =
        if x = x' then g (ρ₁, y) (ρ₁', y') else 0 := hM
  have hg₁ : ∀ (x : F.X (w 1)) (ρ₂ : F.Tup (fun i : Fin m => w i.succ.succ)) (y : Yb) (x' : F.X (w 1))
      (ρ₂' : F.Tup (fun i : Fin m => w i.succ.succ)) (y' : Ya),
      g ((Fin.cons x ρ₂ : F.Tup (slotTail w)), y) ((Fin.cons x' ρ₂' : F.Tup (slotTail w)), y') =
        if x = x' then h (ρ₂, y) (ρ₂', y') else 0 := hg
  have hN₁ : ∀ (x : F.X (w 1)) (ρ₁ : F.Tup (slotTail (frontSwap w))) (y : Yb) (x' : F.X (w 1))
      (ρ₁' : F.Tup (slotTail (frontSwap w))) (y' : Ya),
      N ((Fin.cons x ρ₁ : F.Tup (frontSwap w)), y) ((Fin.cons x' ρ₁' : F.Tup (frontSwap w)), y') =
        if x = x' then g' (ρ₁, y) (ρ₁', y') else 0 := hN
  have hg₁' : ∀ (x : F.X (w 0)) (ρ₂ : F.Tup (fun i : Fin m => w i.succ.succ)) (y : Yb) (x' : F.X (w 0))
      (ρ₂' : F.Tup (fun i : Fin m => w i.succ.succ)) (y' : Ya),
      g' ((Fin.cons x ρ₂ : F.Tup (slotTail (frontSwap w))), y)
        ((Fin.cons x' ρ₂' : F.Tup (slotTail (frontSwap w))), y') = if x = x' then h (ρ₂, y) (ρ₂', y') else 0 := hg'
  ext ⟨q, y⟩ ⟨p, y'⟩
  obtain ⟨z₀, z₁, ρ, rfl⟩ : ∃ (z₀ : F.X (w 0)) (z₁ : F.X (w 1)) (ρ : F.Tup (fun i : Fin m => w i.succ.succ)),
      q = Fin.cons z₀ (Fin.cons z₁ ρ) :=
    ⟨q 0, q 1, fun i => q i.succ.succ, funext fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i⟩
  obtain ⟨x₁, x₀, ρ', rfl⟩ : ∃ (x₁ : F.X (w 1)) (x₀ : F.X (w 0)) (ρ' : F.Tup (fun i : Fin m => w i.succ.succ)),
      p = (Fin.cons x₁ (Fin.cons x₀ ρ') : F.Tup (frontSwap w)) :=
    ⟨p 0, p 1, fun i => p i.succ.succ, funext fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [F.sum_tup_two w, F.sum_tup_frontSwap w]
  simp only [hM₁, hg₁, hN₁, hg₁', hU, apply_ite star, star_zero, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact mul_comm _ _

/-- **A matrix opened by the slots before the last two, conjugated by the exchange of the first two slots, is opened by
the same slots**, with the same matrix of the last two. -/
theorem PairOpened.frontSwap {m : ℕ} {w : Fin ((m + 2) + 2) → σ} {M : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ}
    {f : Matrix (F.Tup (lastTwo w) × Yb) (F.Tup (lastTwo w) × Ya) ℂ} (hM : PairOpened w M f) :
    PairOpened (Frames.frontSwap w) ((F.frontSwapMat w ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M *
      ((F.frontSwapMat w)ᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))) f := by
  obtain ⟨g, hg, h, hh, hf⟩ := hM
  have key := firstOpened_two_intertwine (U := F.frontSwapMat w) _ (F.frontSwapMat_cons w) hg hh
    (firstOpened_openHead _ _) (firstOpened_openHead (slotTail (Frames.frontSwap w)) h)
  have e : (F.frontSwapMat w ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M * ((F.frontSwapMat w)ᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)) =
      openHead (Frames.frontSwap w) (openHead (slotTail (Frames.frontSwap w)) h) := by
    rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, ← mul_kronecker_mul, F.frontSwapMat_coiso, Matrix.one_mul,
      one_kronecker_one, Matrix.one_mul]
  rw [e]
  exact ⟨_, firstOpened_openHead _ _, h, firstOpened_openHead _ _, hf⟩

end SymPlGH.Evaluation.Odd.Fine
