module

public import SymPlGH.Evaluation.Odd.Fine.SlotSwapSector

/-!
# The coherent exchange between two orders of the slots of a frame

Lemma 15.16 for two lifts at slots of one sort (a unitary
between two orders of the sort list): a permutation `π` of the slots carries the frame on a sort list `w` to the frame
on the permuted list `w'`, `w' i = w (π⁻¹ i)`, by the coherent exchange of the fused code read between the two sectors
(`CodeFamily.orderMat`). It is unitary (`orderMat_iso`, `orderMat_coiso`), carries the regular projection
(`orderMat_regular`) and the exchange of two slots to the exchange of their images (`orderMat_exchange`), and is
multiplicative (`orderMat_mul`).

The exchange of the second and the third slot (`CodeFamily.secondSwap`, `CodeFamily.secondSwapMat`) is the identity on
the first slot beside the exchange of the first two slots of the others (`secondSwapMat_cons`). A matrix opened by its
first slot, conjugated by such a matrix, is opened by its first slot (`FirstOpened.conj_headLift`); hence a matrix
opened by the slots before the last two stays opened by them after the exchange of the second and the third slot,
when these lie before the last two (`PairOpened.secondSwap`). With the exchange of the first two slots
(`PairOpened.frontSwap`) this moves any slot of the prefix by one place.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition Equiv Finset
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace CodeFamily

variable (F : CodeFamily σ)

/-- **The coherent exchange of a permutation of the slots between the frames on two orders** of the sort list: the
fused exchange of `π` read from the sector of `w` to the sector of `w'`. -/
def orderMat {m : ℕ} (w w' : Fin (m + 2) → σ) (π : Perm (Fin (m + 2))) : Matrix (F.Tup w') (F.Tup w) ℂ :=
  (F.sectorMat w')ᴴ * F.fρ m π * F.sectorMat w

variable {m : ℕ} {w w' w'' : Fin (m + 2) → σ} {π π' : Perm (Fin (m + 2))}

/-- The slot permutation intertwines the sort projections of a word and its permuted word. -/
theorem fρ_sortProjection_order (hw : ∀ i, w' i = w (π⁻¹ i)) :
    F.fρ m π * F.sortProjection w = F.sortProjection w' * F.fρ m π := by
  rw [F.fusedExchange_sortProjection m π w]
  congr 2
  funext i
  exact (hw i).symm

/-- When `w'` is `w` permuted by `π`, the adjoint slot permutation intertwines the two sort
    projections. -/
theorem sortProjection_fρ_adjoint_order (hw : ∀ i, w' i = w (π⁻¹ i)) :
    F.sortProjection w * (F.fρ m π)ᴴ = (F.fρ m π)ᴴ * F.sortProjection w' := by
  have e := congrArg conjTranspose (F.fρ_sortProjection_order hw)
  rwa [conjTranspose_mul, conjTranspose_mul, F.sortProjection_adjoint, F.sortProjection_adjoint] at e

/-- The sort projection fixes the sector matrix. -/
theorem sortProjection_sectorMat (w : Fin (m + 2) → σ) :
    F.sortProjection w * F.sectorMat w = F.sectorMat w := by
  rw [← F.sectorMat_range w, Matrix.mul_assoc, F.sectorMat_iso w, Matrix.mul_one]

/-- The order matrix between two orders of the slots is an isometry. -/
theorem orderMat_iso (hw : ∀ i, w' i = w (π⁻¹ i)) : (F.orderMat w w' π)ᴴ * F.orderMat w w' π = 1 := by
  unfold orderMat
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc _ = (F.sectorMat w)ᴴ * ((F.fρ m π)ᴴ * ((F.sectorMat w' * (F.sectorMat w')ᴴ) * F.fρ m π) *
          F.sectorMat w) := by simp only [Matrix.mul_assoc]
    _ = (F.sectorMat w)ᴴ * (((F.fρ m π)ᴴ * F.fρ m π) * (F.sortProjection w * F.sectorMat w)) := by
        rw [F.sectorMat_range w', ← F.fρ_sortProjection_order hw]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [F.fρ_conjTranspose_mul, F.sortProjection_sectorMat, Matrix.one_mul, F.sectorMat_iso]

/-- When `w'` is `w` permuted by `π`, the order matrix is a coisometry. -/
theorem orderMat_coiso (hw : ∀ i, w' i = w (π⁻¹ i)) : F.orderMat w w' π * (F.orderMat w w' π)ᴴ = 1 := by
  unfold orderMat
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc _ = (F.sectorMat w')ᴴ * (F.fρ m π * (F.sectorMat w * (F.sectorMat w)ᴴ)) * (F.fρ m π)ᴴ *
          F.sectorMat w' := by simp only [Matrix.mul_assoc]
    _ = ((F.sectorMat w')ᴴ * F.sortProjection w') * (F.fρ m π * (F.fρ m π)ᴴ) * F.sectorMat w' := by
        rw [F.sectorMat_range w, F.fρ_sortProjection_order hw]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [F.regularProjectionOn_sortProjection w', F.fρ_mul_conjTranspose, Matrix.mul_one, F.sectorMat_iso]

/-- **The exchange between two orders carries the regular projection.** -/
theorem orderMat_regular :
    F.orderMat w w' π * F.regularProjectionOn w = F.regularProjectionOn w' * F.orderMat w w' π := by
  have hcomm : F.fρ m π * F.fQ m = F.fQ m * F.fρ m π :=
    physicalDistinctTupleProjection_commute F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural _
  have hQΛ := F.fusedRegular_sortProjection m w
  have hQΛ' := F.fusedRegular_sortProjection m w'
  unfold orderMat
  change (F.sectorMat w')ᴴ * F.fρ m π * F.sectorMat w * ((F.sectorMat w)ᴴ * F.fQ m * F.sectorMat w) =
    (F.sectorMat w')ᴴ * F.fQ m * F.sectorMat w' * ((F.sectorMat w')ᴴ * F.fρ m π * F.sectorMat w)
  calc (F.sectorMat w')ᴴ * F.fρ m π * F.sectorMat w * ((F.sectorMat w)ᴴ * F.fQ m * F.sectorMat w)
      = (F.sectorMat w')ᴴ * (F.fρ m π * ((F.sectorMat w * (F.sectorMat w)ᴴ) * F.fQ m) * F.sectorMat w) := by
        simp only [Matrix.mul_assoc]
    _ = (F.sectorMat w')ᴴ * ((F.fρ m π * F.fQ m) * (F.sortProjection w * F.sectorMat w)) := by
        rw [F.sectorMat_range w, ← hQΛ]; simp only [Matrix.mul_assoc]
    _ = ((F.sectorMat w')ᴴ * F.sortProjection w') * F.fQ m * F.fρ m π * F.sectorMat w := by
        rw [F.sortProjection_sectorMat, hcomm, F.regularProjectionOn_sortProjection w']; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [Matrix.mul_assoc _ (F.sortProjection w'), ← hQΛ', ← F.sectorMat_range w']
        simp only [Matrix.mul_assoc]

/-- **The exchange between two orders carries the exchange of two slots to the exchange of their images.** -/
theorem orderMat_exchange (hw : ∀ i, w' i = w (π⁻¹ i)) (i j : Fin (m + 2)) :
    F.orderMat w w' π * F.swapExchange w i j * (F.orderMat w w' π)ᴴ = F.swapExchange w' (π i) (π j) := by
  have hconj : F.fρ m π * F.fρ m (swap i j) * (F.fρ m π)ᴴ = F.fρ m (swap (π i) (π j)) := by
    rw [F.fρ_conjTranspose, ← map_mul, ← map_mul, swap_apply_apply]
  unfold orderMat swapExchange
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc _ = (F.sectorMat w')ᴴ * (F.fρ m π * (F.sectorMat w * (F.sectorMat w)ᴴ)) * F.fρ m (swap i j) *
          ((F.sectorMat w * (F.sectorMat w)ᴴ) * (F.fρ m π)ᴴ) * F.sectorMat w' := by simp only [Matrix.mul_assoc]
    _ = ((F.sectorMat w')ᴴ * F.sortProjection w') * (F.fρ m π * F.fρ m (swap i j) * (F.fρ m π)ᴴ) *
          (F.sortProjection w' * F.sectorMat w') := by
        rw [F.sectorMat_range w, F.fρ_sortProjection_order hw, F.sortProjection_fρ_adjoint_order hw]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [F.regularProjectionOn_sortProjection w', F.sortProjection_sectorMat, hconj]

/-- **The exchanges between orders compose.** -/
theorem orderMat_mul (hw : ∀ i, w' i = w (π⁻¹ i)) :
    F.orderMat w' w'' π' * F.orderMat w w' π = F.orderMat w w'' (π' * π) := by
  unfold orderMat
  calc _ = (F.sectorMat w'')ᴴ * F.fρ m π' * ((F.sectorMat w' * (F.sectorMat w')ᴴ) * F.fρ m π) *
        F.sectorMat w := by simp only [Matrix.mul_assoc]
    _ = (F.sectorMat w'')ᴴ * F.fρ m π' * (F.fρ m π * (F.sortProjection w * F.sectorMat w)) := by
        rw [F.sectorMat_range w', ← F.fρ_sortProjection_order hw]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [F.sortProjection_sectorMat, map_mul]; simp only [Matrix.mul_assoc]

/-- The exchange of the first two slots is the exchange between the two orders. -/
theorem frontSwapMat_eq_orderMat (w : Fin (m + 2) → σ) :
    F.frontSwapMat w = F.orderMat w (frontSwap w) (swap 0 1) :=
  rfl

/-- Swapping the first two slots is the permuted word of the swap `(0 1)`. -/
theorem frontSwap_order (w : Fin (m + 2) → σ) : ∀ i, frontSwap w i = w ((swap (0 : Fin (m + 2)) 1)⁻¹ i) :=
  fun i => (congrFun (frontSwap_eq w) i).symm

/-! ### The exchange of the second and the third slot -/

/-- **The sorts with the second and the third slot exchanged.** -/
def secondSwap {m : ℕ} (w : Fin ((m + 1) + 2) → σ) : Fin ((m + 1) + 2) → σ :=
  Fin.cons (w 0) (frontSwap (fun i : Fin (m + 2) => w i.succ))

/-- Swapping slots one and two is the permuted word of the swap `(1 2)`. -/
theorem secondSwap_order {m : ℕ} (w : Fin ((m + 1) + 2) → σ) :
    ∀ i, secondSwap w i = w ((swap (1 : Fin ((m + 1) + 2)) 2)⁻¹ i) := by
  intro i
  rw [swap_inv]
  have h12 : (swap (1 : Fin ((m + 1) + 2)) 2) = swap (0 : Fin (m + 2)).succ (1 : Fin (m + 2)).succ := by
    rw [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [h12]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
    rfl
  · rw [(Fin.succ_injective _).swap_apply]
    show frontSwap (fun i : Fin (m + 2) => w i.succ) j = w (swap 0 1 j).succ
    rw [← frontSwap_eq, swap_inv]

/-- **The exchange of the second and the third slot** between the frames on the two orders. -/
def secondSwapMat {m : ℕ} (w : Fin ((m + 1) + 2) → σ) : Matrix (F.Tup (secondSwap w)) (F.Tup w) ℂ :=
  F.orderMat w (secondSwap w) (swap 1 2)

/-- The second swap matrix is an isometry. -/
theorem secondSwapMat_iso {m : ℕ} (w : Fin ((m + 1) + 2) → σ) :
    (F.secondSwapMat w)ᴴ * F.secondSwapMat w = 1 :=
  F.orderMat_iso (secondSwap_order w)

/-- The second swap matrix is a coisometry. -/
theorem secondSwapMat_coiso {m : ℕ} (w : Fin ((m + 1) + 2) → σ) :
    F.secondSwapMat w * (F.secondSwapMat w)ᴴ = 1 :=
  F.orderMat_coiso (secondSwap_order w)

/-- The second swap matrix intertwines the regular projections. -/
theorem secondSwapMat_regular {m : ℕ} (w : Fin ((m + 1) + 2) → σ) :
    F.secondSwapMat w * F.regularProjectionOn w = F.regularProjectionOn (secondSwap w) * F.secondSwapMat w :=
  F.orderMat_regular

/-- **The entries of the exchange of the second and the third slot**: the identity on the first slot beside the
exchange of the first two slots of the others. -/
theorem secondSwapMat_cons {m : ℕ} (w : Fin ((m + 1) + 2) → σ) (x : F.X (w 0))
    (ρ' : F.Tup (frontSwap (fun i : Fin (m + 2) => w i.succ))) (z : F.X (w 0))
    (ρ : F.Tup (fun i : Fin (m + 2) => w i.succ)) :
    F.secondSwapMat w (Fin.cons x ρ' : F.Tup (secondSwap w)) (Fin.cons z ρ : F.Tup w) =
      if x = z then F.frontSwapMat (fun i : Fin (m + 2) => w i.succ) ρ' ρ else 0 := by
  have h12 : (swap (1 : Fin ((m + 1) + 2)) 2) = swap (0 : Fin (m + 2)).succ (1 : Fin (m + 2)).succ := by
    rw [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  unfold secondSwapMat orderMat frontSwapMat
  rw [h12, F.fρ_swap_succ]
  simp only [Matrix.mul_apply, conjTranspose_apply, sectorMat, of_apply, apply_ite star, star_one, star_zero,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [localizeMatrix_apply, equalOffPorts_succEmb]
  have h0 : F.sectorEmb (secondSwap w) (Fin.cons x ρ' : F.Tup (secondSwap w)) 0 =
      F.sectorEmb w (Fin.cons z ρ : F.Tup w) 0 ↔ x = z := by
    simp only [sectorEmb, Sigma.mk.inj_iff]
    exact ⟨fun h => eq_of_heq h.2, fun h => ⟨rfl, h ▸ HEq.rfl⟩⟩
  rw [h0]
  by_cases hxz : x = z
  · simp only [hxz, ↓reduceIte]
    rfl
  · simp only [hxz, ↓reduceIte]

end CodeFamily

end SymPlGH.Evaluation.Frames

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]

/-- **A matrix opened by its first slot, conjugated by the identity of the first slot beside a matrix `A` of the
others, is opened by its first slot** with the conjugate of its matrix of the others by `A`. -/
theorem FirstOpened.conj_headLift {n : ℕ} {w : Fin (n + 1) → σ} {v : Fin n → σ}
    {U : Matrix (F.Tup (Fin.cons (w 0) v : Fin (n + 1) → σ)) (F.Tup w) ℂ}
    {A : Matrix (F.Tup v) (F.Tup (slotTail w)) ℂ}
    (hU : ∀ (x : F.X (w 0)) (ρ' : F.Tup v) (z : F.X (w 0)) (ρ : F.Tup (slotTail w)),
      U (Fin.cons x ρ' : F.Tup (Fin.cons (w 0) v : Fin (n + 1) → σ)) (Fin.cons z ρ : F.Tup w) =
        if x = z then A ρ' ρ else 0)
    {M : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ} {g : Matrix (F.Tup (slotTail w) × Yb) (F.Tup (slotTail w) × Ya) ℂ}
    (hM : FirstOpened w M g) :
    FirstOpened (Fin.cons (w 0) v : Fin (n + 1) → σ)
      ((U ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M * (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)))
      ((A ⊗ₖ (1 : Matrix Yb Yb ℂ)) * g * (Aᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))) := by
  have hM₁ : ∀ (x : F.X (w 0)) (ρ₁ : F.Tup (slotTail w)) (y : Yb) (x' : F.X (w 0)) (ρ₁' : F.Tup (slotTail w))
      (y' : Ya), M ((Fin.cons x ρ₁ : F.Tup w), y) ((Fin.cons x' ρ₁' : F.Tup w), y') =
        if x = x' then g (ρ₁, y) (ρ₁', y') else 0 := hM
  intro (x : F.X (w 0)) (ρ : F.Tup v) y (x' : F.X (w 0)) (ρ' : F.Tup v) y'
  have hU₁ : ∀ (x₁ : F.X (w 0)) (x₃ : F.Tup (slotTail w)), U (Fin.cons x ρ) (Fin.cons x₁ x₃) =
      if x = x₁ then A ρ x₃ else 0 := fun x₁ x₃ => hU x ρ x₁ x₃
  have hU₂ : ∀ (x₁ : F.X (w 0)) (x₃ : F.Tup (slotTail w)), U (Fin.cons x' ρ') (Fin.cons x₁ x₃) =
      if x' = x₁ then A ρ' x₃ else 0 := fun x₁ x₃ => hU x' ρ' x₁ x₃
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [F.sum_tup_succ w]
  simp only [F.sum_tup_succ w, hM₁, hU₁, hU₂, apply_ite star, star_zero, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  split_ifs with h1 h2 h3
  · have hR : ((A ⊗ₖ (1 : Matrix Yb Yb ℂ)) * g * (Aᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))) (ρ, y) (ρ', y') =
        ∑ a, (∑ c, A ρ c * g (c, y) (a, y')) * star (A ρ' a) := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply, Matrix.one_apply, mul_ite,
        ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
    exact hR.symm
  · exact absurd h1 h2
  · exact absurd h3 h1
  · rfl

/-- **A matrix opened by the slots before the last two stays opened by them after the exchange of the second and the
third slot**, when these lie before the last two, with the same matrix of the last two. -/
theorem PairOpened.secondSwap {m : ℕ} {w : Fin (((m + 2) + 1) + 2) → σ}
    {M : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ}
    {f : Matrix (F.Tup (lastTwo w) × Yb) (F.Tup (lastTwo w) × Ya) ℂ} (hM : PairOpened w M f) :
    PairOpened (CodeFamily.secondSwap w) ((F.secondSwapMat w ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M *
      ((F.secondSwapMat w)ᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))) f := by
  obtain ⟨g, hg, hgf⟩ := hM
  exact ⟨_, FirstOpened.conj_headLift (F.secondSwapMat_cons w) hg, PairOpened.frontSwap hgf⟩

end SymPlGH.Evaluation.Odd.Fine
