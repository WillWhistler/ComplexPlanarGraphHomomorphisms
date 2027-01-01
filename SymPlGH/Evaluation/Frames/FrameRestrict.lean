module

public import SymPlGH.Evaluation.Frames.FrameHeadConst
public import SymPlGH.Evaluation.Frames.FusedCompleteness
public import SymPlGH.Evaluation.Frames.RegularCentral
public import SymPlGH.Evaluation.Frames.FrameCableCopy
public import SymPlGH.Evaluation.Frames.CompressedMate

/-!
# The regular frame on fewer slots inside the regular frame on more slots (Section 14)

See Section 14.

The frame on the slots `0, …, N` contains the frame on the slots `1, …, N` as the elements constant in
slot `0` (`FrameHeadConst`). On regular parts:

* `prod_mul_prod_of_subset`: in a commutative ring, a product of idempotents absorbs the product over a
  subset.
* `fQ_mul_localize_succ`: the distinct-tuple projection of the fused frame on `m + 3` wires absorbs the
  distinct-tuple projection of the last `m + 2` wires, placed on them: the pairs of the last wires are
  among the pairs of all wires, and the factors `1 − e_ij` are commuting idempotents
  (`FusedCompleteness`: `val_prod_localize`, `eqE_idem`, `coe_mul_eqAlg`).
* `sectorMat_localize_succ`, `sector_localize_succ`: read on the sector of the sorts, an operator placed on
  the ports after the first is the identity on slot `0` tensored with its reading on the sector of the
  slots `1, …, N` (`headKron`); the placed projection gives the regular projection of those slots.
* `regularProjection_mul_headKron`: hence the regular projection on all slots absorbs the regular
  projection of the slots `1, …, N`: a regular list stays regular when its first label is forgotten.
* `restrictRegular`: an element `v` of the frame on the slots `1, …, N` goes to `Q' (1 ⊗ v)`, the regular
  part of the element constant in slot `0`. It depends only on the regular part of `v`
  (`restrictRegular_regular`), is multiplicative for the frame products (`restrictRegular_mul`: the
  regular projection is central for the frame product, `RegularCentral`) and sends the unit to the
  regular unit (`restrictRegular_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition Finset SymPlGH.Evaluation.Odd.Opened
open scoped Kronecker

/-- **A product of idempotents absorbs the product over a subset.** -/
theorem prod_mul_prod_of_subset {A β : Type} [CommRing A] [DecidableEq β] {s t : Finset β} (h : t ⊆ s)
    (x : β → A) (idem : ∀ b, x b * x b = x b) :
    (∏ b ∈ s, x b) * ∏ b ∈ t, x b = ∏ b ∈ s, x b := by
  rw [← prod_sdiff h, mul_assoc, ← prod_mul_distrib]
  simp only [idem]

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- The regular projection of the fused frame on `m + 2` slots is the product of the slot-equality
    tests. -/
theorem fQ_eq_prod (m : ℕ) :
    F.fQ m = (letI := F.eqRing m
      ((∏ p ∈ univ.filter (fun p : Fin (m + 2) × Fin (m + 2) => p.1 ≠ p.2),
        (1 - F.eqE m p.1 p.2) : F.eqAlg m) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ)) := by
  have hfilt : (physicalDistinctTupleProjection (n := m) F.fR F.fR_square F.fR_braid F.fR_adjoint
      F.fR_fix F.fR_natural : F.eqAlg m) = (letI := F.eqRing m
        ∏ p ∈ univ.filter (fun p : Fin (m + 2) × Fin (m + 2) => p.1 ≠ p.2),
          (1 - F.eqE m p.1 p.2)) := by
    unfold physicalDistinctTupleProjection distinctTupleProjection
    ext p
    simp
  exact congrArg Subtype.val hfilt

/-- **The regular projection of all wires absorbs that of the last wires.** -/
theorem fQ_mul_localize_succ (m : ℕ) :
    F.fQ (m + 1) * localizeMatrix (Fin.succEmb (m + 2)) (F.fQ m) = F.fQ (m + 1) := by
  let _ := F.eqRing (m + 1)
  let _ := F.eqRing m
  have cons : PreservesConsecutivePorts (Fin.succEmb (m + 2)) := by intro i; simp
  have h := F.val_prod_localize (m := m) (M := m + 1) (Fin.succEmb (m + 2)) cons
    (univ.filter fun p : Fin (m + 2) × Fin (m + 2) => p.1 ≠ p.2)
  rw [F.fQ_eq_prod m, ← h, F.fQ_eq_prod (m + 1)]
  rw [← F.coe_mul_eqAlg]
  congr 1
  have hm : ∏ p ∈ univ.filter (fun p : Fin (m + 2) × Fin (m + 2) => p.1 ≠ p.2),
      (1 - F.eqE (m + 1) (Fin.succEmb (m + 2) p.1) (Fin.succEmb (m + 2) p.2)) =
      ∏ q ∈ (univ.filter fun p : Fin (m + 2) × Fin (m + 2) => p.1 ≠ p.2).map
        ((Fin.succEmb (m + 2)).prodMap (Fin.succEmb (m + 2))), (1 - F.eqE (m + 1) q.1 q.2) := by
    rw [prod_map]
    rfl
  rw [hm]
  refine prod_mul_prod_of_subset ?_ _ (fun b => ?_)
  · intro p hp
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_prodMap] at hp ⊢
    obtain ⟨q, hq, rfl⟩ := hp
    simpa using hq
  · have := F.eqE_idem (m + 1) b.1 b.2
    linear_combination this

section Sector

variable {n : ℕ} (sort : Fin ((n + 1) + 2) → σ)

/-- The sorts of the slots `1, …, N`. -/
abbrev tailSort : Fin (n + 2) → σ := fun i => sort i.succ

/-- **The identity on slot `0` tensored with an operator on the slots `1, …, N`.** -/
def headKron (A : Matrix (F.Tup (tailSort sort)) (F.Tup (tailSort sort)) ℂ) :
    Matrix (F.Tup sort) (F.Tup sort) ℂ :=
  Matrix.of fun x y => if x 0 = y 0 then A (Fin.tail x) (Fin.tail y) else 0

/-- **On the sector, an operator placed on the ports after the first** is the identity on the first slot tensored with
its reading on the sector of the other slots. -/
theorem sectorMat_localize_succ (A : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) :
    (F.sectorMat sort)ᴴ * localizeMatrix (Fin.succEmb (n + 2)) A * F.sectorMat sort =
      F.headKron sort ((F.sectorMat (tailSort sort))ᴴ * A * F.sectorMat (tailSort sort)) := by
  ext x y
  simp only [Matrix.mul_apply, conjTranspose_apply, sectorMat, of_apply, apply_ite star, star_one, star_zero,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, headKron]
  rw [localizeMatrix_apply, equalOffPorts_succEmb]
  have h0 : F.sectorEmb sort x 0 = F.sectorEmb sort y 0 ↔ x 0 = y 0 := by
    simp only [sectorEmb, Sigma.mk.inj_iff, heq_eq_eq, true_and]
  have ht : ∀ z : F.Tup sort, F.sectorEmb sort z ∘ Fin.succEmb (n + 2) =
      F.sectorEmb (tailSort sort) (Fin.tail z) := fun z => rfl
  simp only [h0, ht]

/-- **On the sector, the placed regular projection is `1 ⊗ Q` on the slots `1, …, N`.** -/
theorem sector_localize_succ :
    (F.sectorMat sort)ᴴ * localizeMatrix (Fin.succEmb (n + 2)) (F.fQ n) * F.sectorMat sort =
      F.headKron sort (F.regularProjectionOn (tailSort sort)) :=
  F.sectorMat_localize_succ sort (F.fQ n)

variable {k k' : ℕ}

/-- The adjoint of the sector matrix of a sort word absorbs the sort projection of that word. -/
theorem regularProjectionOn_sortProjection {N : ℕ} (w : Fin N → σ) :
    (F.sectorMat w)ᴴ * F.sortProjection w = (F.sectorMat w)ᴴ := by
  rw [← F.sectorMat_range w, ← Matrix.mul_assoc, F.sectorMat_iso w, Matrix.one_mul]

/-- **A regular list stays regular when its first label is forgotten**: the regular projection on all
slots absorbs `1 ⊗` the regular projection of the slots `1, …, N`. -/
theorem regularProjection_mul_headKron :
    F.regularProjectionOn sort * F.headKron sort (F.regularProjectionOn (tailSort sort)) =
      F.regularProjectionOn sort := by
  rw [← F.sector_localize_succ sort]
  unfold regularProjectionOn
  have hcomm := F.fusedRegular_sortProjection (n + 1) sort
  calc (F.sectorMat sort)ᴴ * F.fusedRegularOn ((n + 1) + 2) * F.sectorMat sort *
        ((F.sectorMat sort)ᴴ * localizeMatrix (Fin.succEmb (n + 2)) (F.fQ n) * F.sectorMat sort)
      = (F.sectorMat sort)ᴴ * F.fQ (n + 1) * (F.sectorMat sort * (F.sectorMat sort)ᴴ) *
          localizeMatrix (Fin.succEmb (n + 2)) (F.fQ n) * F.sectorMat sort := by
        simp only [Matrix.mul_assoc]; rfl
    _ = (F.sectorMat sort)ᴴ * F.sortProjection sort * (F.fQ (n + 1) *
          localizeMatrix (Fin.succEmb (n + 2)) (F.fQ n)) * F.sectorMat sort := by
        rw [F.sectorMat_range sort, Matrix.mul_assoc ((F.sectorMat sort)ᴴ), hcomm]
        simp only [Matrix.mul_assoc]
    _ = (F.sectorMat sort)ᴴ * F.fusedRegularOn ((n + 1) + 2) * F.sectorMat sort := by
        rw [F.regularProjectionOn_sortProjection sort, F.fQ_mul_localize_succ n]
        rfl

end Sector

section Restrict

variable {n : ℕ} {sort : Fin ((n + 1) + 2) → σ} {k k' : ℕ}
  (R' : F.SlotResolution sort k') (R : F.SlotResolution (tailSort sort) k)

/-- The frame product of two vectors is the frame multiplication applied to their tensor product. -/
theorem frameProd_eq_mulVec {N : ℕ} (w : Fin N → σ) (v u : F.Tup w → ℂ) :
    F.frameProd w v u = F.frameMul w *ᵥ (fun p => v p.1 * u p.2) := by
  funext z
  simp only [frameProd, mulVec, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A Kronecker product of matrices applied to a tensor product of vectors is the tensor product of
    the images. -/
theorem kron_mulVec_pair {N : ℕ} {w : Fin N → σ} (A B : Matrix (F.Tup w) (F.Tup w) ℂ) (v u : F.Tup w → ℂ) :
    (A ⊗ₖ B) *ᵥ (fun p => v p.1 * u p.2) = fun p => (A *ᵥ v) p.1 * (B *ᵥ u) p.2 := by
  funext p
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The regular projection is central for the frame product, on both factors. -/
theorem frameProd_regular {m : ℕ} {w : Fin (m + 2) → σ} {k₀ : ℕ} (S : F.SlotResolution w k₀) (v u : F.Tup w → ℂ) :
    F.frameProd w ((S.ι * S.ιᴴ) *ᵥ v) ((S.ι * S.ιᴴ) *ᵥ u) = (S.ι * S.ιᴴ) *ᵥ F.frameProd w v u := by
  have hidem : S.ι * S.ιᴴ * (S.ι * S.ιᴴ) = S.ι * S.ιᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S.ιᴴ, S.iso, Matrix.one_mul]
  rw [F.frameProd_eq_mulVec, F.frameProd_eq_mulVec, ← F.kron_mulVec_pair, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  congr 1
  have e : (S.ι * S.ιᴴ) ⊗ₖ (S.ι * S.ιᴴ) = ((S.ι * S.ιᴴ) ⊗ₖ (1 : Matrix (F.Tup w) (F.Tup w) ℂ)) *
      ((1 : Matrix (F.Tup w) (F.Tup w) ℂ) ⊗ₖ (S.ι * S.ιᴴ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [e, ← Matrix.mul_assoc, S.frameMul_regular_left, Matrix.mul_assoc, S.frameMul_regular_right,
    ← Matrix.mul_assoc, hidem]

end Restrict

section Adjoint

variable {N : ℕ} (sort : Fin (N + 1) → σ)

/-- **The column sums of the cabled crossing through slot `0`**: from the unit flip and unitarity. -/
theorem headCross_colSum (a c : F.Tup (fun i : Fin N => sort i.succ)) (y₀ : F.X (sort 0)) :
    ∑ z₀, F.headCross sort a c z₀ y₀ = if a = c then 1 else 0 := by
  have hu := cableBlocks_unitary_adj (Y := F.X (sort 0))
    (fun i : Fin N => F.cross (sort i.succ) (sort 0)) (fun i => F.magic _ _) a c
  have hf : ∀ b, cableBlocks (fun i : Fin N => F.cross (sort i.succ) (sort 0)) c b *ᵥ
      (fun _ : F.X (sort 0) => (1 : ℂ)) = if c = b then (fun _ => 1) else (0 : F.X (sort 0) → ℂ) :=
    cableBlocks_unitFlip (Y := F.X (sort 0)) _ (fun i a b => F.unitFlip _ _ a b) c
  have key : (cableBlocks (fun i : Fin N => F.cross (sort i.succ) (sort 0)) a c)ᴴ *ᵥ
      (fun _ : F.X (sort 0) => (1 : ℂ)) = if a = c then (fun _ => 1) else (0 : F.X (sort 0) → ℂ) := by
    have h1 := congrArg (fun M => M *ᵥ (fun _ : F.X (sort 0) => (1 : ℂ))) hu
    simp only [Matrix.sum_mulVec, ← Matrix.mulVec_mulVec, hf] at h1
    rw [Finset.sum_eq_single c (fun b _ hb => by simp [Ne.symm hb]) (by simp)] at h1
    simp only [ite_true] at h1
    rw [h1]
    split_ifs <;> simp
  have h2 := congrFun key y₀
  simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.conjTranspose_apply] at h2
  have h3 := congrArg star h2
  simp only [star_sum, star_star] at h3
  rw [headCross, h3]
  split_ifs <;> simp

/-- **Left multiplication** in the frame by an element. -/
def frameLeft {M : ℕ} (w' : Fin M → σ) (w : F.Tup w' → ℂ) : Matrix (F.Tup w') (F.Tup w') ℂ :=
  Matrix.of fun z y => ∑ x, F.frameMul w' z (x, y) * w x

/-- Summing the left frame action on a head-constant vector. -/
theorem sum_frameLeft_headConst (w : F.Tup (fun i : Fin N => sort i.succ) → ℂ) (y : F.Tup sort) :
    ∑ z, F.frameLeft sort (F.headConst sort w) z y =
      ∑ z', F.frameLeft (fun i : Fin N => sort i.succ) w z' (Fin.tail y) := by
  simp only [frameLeft, headConst, of_apply]
  rw [F.sum_tup_succ sort]
  calc ∑ z₀ : F.X (sort 0), ∑ z' : F.Tup (fun i : Fin N => sort i.succ), ∑ x : F.Tup sort,
        F.frameMul sort (Fin.cons z₀ z') (x, y) * w (Fin.tail x)
      = ∑ z₀ : F.X (sort 0), ∑ z' : F.Tup (fun i : Fin N => sort i.succ),
          ∑ x' : F.Tup (fun i : Fin N => sort i.succ),
          (∑ a, F.headCross sort a x' z₀ (y 0) *
            F.frameMul (fun i : Fin N => sort i.succ) z' (a, Fin.tail y)) * w x' := by
        refine Finset.sum_congr rfl fun z₀ _ => Finset.sum_congr rfl fun z' _ => ?_
        rw [F.sum_tup_succ sort]
        simp only [frameMul_succ, Fin.cons_zero, Fin.tail_cons, ite_mul, zero_mul]
        rw [Finset.sum_eq_single z₀ (fun b _ hb => by simp [hb]) (by simp)]
        simp only [ite_true]
    _ = ∑ z' : F.Tup (fun i : Fin N => sort i.succ), ∑ x' : F.Tup (fun i : Fin N => sort i.succ),
          F.frameMul (fun i : Fin N => sort i.succ) z' (x', Fin.tail y) * w x' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => ?_
        have e : ∀ z₀ : F.X (sort 0), (∑ a, F.headCross sort a x' z₀ (y 0) *
            F.frameMul (fun i : Fin N => sort i.succ) z' (a, Fin.tail y)) * w x' =
            ∑ a, F.headCross sort a x' z₀ (y 0) *
              (F.frameMul (fun i : Fin N => sort i.succ) z' (a, Fin.tail y) * w x') := by
          intro z₀
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
        simp only [e]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, F.headCross_colSum sort, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The adjoint left multiplication by an element constant in slot `0`, at the unit**, is constant in
slot `0`. -/
theorem frameLeft_adj_unit_headConst (w : F.Tup (fun i : Fin N => sort i.succ) → ℂ) :
    (F.frameLeft sort (F.headConst sort w))ᴴ *ᵥ F.frameUnit sort =
      F.headConst sort ((F.frameLeft (fun i : Fin N => sort i.succ) w)ᴴ *ᵥ
        F.frameUnit (fun i : Fin N => sort i.succ)) := by
  funext y
  simp only [Matrix.mulVec, dotProduct, frameUnit, mul_one, Matrix.conjTranspose_apply, headConst]
  rw [← star_sum, ← star_sum, F.sum_frameLeft_headConst]

end Adjoint

end SymPlGH.Evaluation.Frames.CodeFamily
