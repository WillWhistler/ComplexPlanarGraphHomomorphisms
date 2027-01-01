module

public import SymPlGH.Evaluation.Frames.SlotImages
public import SymPlGH.Evaluation.Frames.SlotResolutionFrobenius
public import SymPlGH.Evaluation.Frames.SlotMoves
public import SymPlGH.Evaluation.Frames.CentralSlots
public import SymPlGH.Core.FrobeniusCentralIdempotent

/-!
# The pointed slots of a multi-sort frame on a slot resolution (Lemma 13.19; Lemma 13.19)

See Lemma 13.19 (the coordinate embeddings `γ_i`, the central images of a point carried by the point flips,
which are central self-adjoint projections) and Lemma 13.27 (`α_g γ_i = γ_{g_s(i)}`).

For a family `F` with full slot counts and a slot resolution `R` (orthonormal coordinates `ι` of
the regular range, compressed slot action `α`), the image of a vector of a code at a slot is the
fused slot point read on the sector and compressed by `ι` (`CodeFamily.compSlotImage`). Per sort,
these give `PointedSlots` over the compressed frame product, named at a point of the code
(`CodeFamily.slotPointedAt`; only that one point enters) or at the point of a point function
(`CodeFamily.slotPointed`):

* the products, units, orthogonality and resolution of the unit pass from the fused code, because
  `ι ιᴴ` fixes the sector images (the regular projection commutes with the sort projection) and the
  sector projection is central for the fused product;
* images of a vector at a slot of another sort vanish on the sector
  (`sectorMat_adj_fusedSlotPoint_eq_zero`), so the sums over one sort are the fused sums;
* `slotPointed_moves`: `α_g z_i = z_{g_s(i)}`, from the fused exchange law
  (`RegularMoves.exchange_slotPoint`) and the commutation of the exchange of a sort-preserving
  permutation with the sort projection;
* `slotPointed_central`: the point images are central when the points are carried by the point
  flips (`regularSlots_central` for the fused code, compressed);
* `slotPointed_star`: they are self-adjoint for the involution of the compressed algebra, as
  central idempotents of a special dagger Frobenius algebra
  (`frobeniusPointAdjoint_of_central_idem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition Equiv Finset SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

/-- A Kronecker product applied to a column tensor is the column tensor of the images. -/
theorem kronecker_mul_columnTensor' {α β γ δ : Type} [Fintype β] [Fintype δ]
    (A : Matrix α β ℂ) (B : Matrix γ δ ℂ) (x : Matrix β Unit ℂ) (y : Matrix δ Unit ℂ) :
    (A ⊗ₖ B) * columnTensor x y = columnTensor (A * x) (B * y) := by
  ext ⟨a, c⟩ u
  simp only [Matrix.mul_apply, kronecker_apply, columnTensor, of_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `A ⊗ₖ A` composed with a left insertion of `w` is the left insertion of `A * w` composed with
    `A`. -/
theorem kron_self_mul_insertLeftUnit {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α β ℂ) (w : Matrix β Unit ℂ) :
    (A ⊗ₖ A) * insertLeftUnit w = insertLeftUnit (A * w) * A := by
  ext ⟨a, c⟩ b
  simp only [insertLeftUnit, Matrix.mul_apply, kronecker_apply, submatrix_apply, id, Matrix.one_apply,
    Fintype.sum_prod_type]
  simp [mul_ite, ite_mul, Finset.sum_ite_eq', mul_comm, mul_left_comm]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `A ⊗ₖ A` composed with a right insertion of `w` is the right insertion of `A * w` composed with
    `A`. -/
theorem kron_self_mul_insertRightUnit {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α β ℂ) (w : Matrix β Unit ℂ) :
    (A ⊗ₖ A) * insertRightUnit w = insertRightUnit (A * w) * A := by
  ext ⟨a, c⟩ b
  simp only [insertRightUnit, Matrix.mul_apply, kronecker_apply, submatrix_apply, id, Matrix.one_apply,
    Fintype.sum_prod_type]
  simp [mul_ite, ite_mul, Finset.sum_ite_eq', mul_comm, mul_left_comm]
  rw [Finset.mul_sum]

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {n : ℕ} (sort : Fin (n + 2) → σ)
  {k : ℕ} (R : F.SlotResolution sort k)

local notation "J" => F.sectorMat sort
local notation "Λ" => F.sortProjection sort
local notation "Q" => F.fQ n
local notation "Mf" => F.fusedMul (n + 2)
local notation "Mr" => physicalRegularProduct (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
  F.fR_natural

/-- The adjoint sector matrix absorbs the sort projection. -/
theorem sectorMat_adj_sort : Jᴴ * Λ = Jᴴ := by
  rw [← F.sectorMat_range sort, ← Matrix.mul_assoc, F.sectorMat_iso sort, Matrix.one_mul]

/-- The sort projection fixes the sector matrix. -/
theorem sort_sectorMat : Λ * J = J := by
  rw [← F.sectorMat_range sort, Matrix.mul_assoc, F.sectorMat_iso sort, Matrix.mul_one]

/-- The regular projection of the fused frame is idempotent. -/
theorem fQ_idem : Q * Q = Q := F.fused.regularProjection_idem () n

/-- The regular multiplication is the regular projection of the fused frame multiplication. -/
theorem regularMul_eq : Mr = Q * Mf := by
  rw [F.fusedMul_eq_fD n]
  rfl

variable {F sort}

/-- The range projection of the coordinates is the regular sort projection restricted to the
    sector. -/
theorem SlotResolution.range_fused : R.ι * R.ιᴴ = Jᴴ * Q * J := R.range

/-- `ι ιᴴ Jᴴ = Jᴴ Q`. -/
theorem SlotResolution.range_sectorAdj : R.ι * R.ιᴴ * Jᴴ = Jᴴ * Q := by
  rw [R.range_fused, Matrix.mul_assoc, F.sectorMat_range sort, Matrix.mul_assoc,
    F.fusedRegular_sortProjection n sort, ← Matrix.mul_assoc, sectorMat_adj_sort]

/-- `ιᴴ Jᴴ Q = ιᴴ Jᴴ`. -/
theorem SlotResolution.adj_sectorAdj_regular : R.ιᴴ * Jᴴ * Q = R.ιᴴ * Jᴴ := by
  have h : R.ιᴴ * Jᴴ = R.ιᴴ * (R.ι * R.ιᴴ * Jᴴ) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, R.iso, Matrix.one_mul]
  rw [h, R.range_sectorAdj, ← Matrix.mul_assoc, Matrix.mul_assoc _ Q Q, fQ_idem]

/-- The coordinates of a slot resolution fix every regular vector restricted to the sector. -/
theorem SlotResolution.range_fix {u : Matrix (Fin (n + 2) → F.Pt) Unit ℂ} (hu : Q * u = u) :
    R.ι * (R.ιᴴ * (Jᴴ * u)) = Jᴴ * u := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, R.range_sectorAdj, Matrix.mul_assoc, hu]

/-- The compressed multiplication of a slot resolution is the frame multiplication conjugated by
    its coordinates. -/
theorem SlotResolution.compMulOf_eq : F.compMulOf sort R.ι = R.ιᴴ * F.frameMul sort * (R.ι ⊗ₖ R.ι) :=
  (F.compMul_eq_compMulOf sort R.ι).symm

/-- The adjoint coordinates absorb the regular projection after the sector restriction. -/
theorem SlotResolution.adj_sectorAdj_regular_apply {β : Type} (Y : Matrix (Fin (n + 2) → F.Pt) β ℂ) :
    R.ιᴴ * (Jᴴ * (Q * Y)) = R.ιᴴ * (Jᴴ * Y) := by
  have h := congrArg (· * Y) R.adj_sectorAdj_regular
  simpa only [Matrix.mul_assoc] using h

/-- The adjoint sector matrix absorbs the sort projection, applied to a matrix. -/
theorem sectorMat_adj_sort_apply {β : Type} (Y : Matrix (Fin (n + 2) → F.Pt) β ℂ) :
    Jᴴ * (Λ * Y) = Jᴴ * Y := by
  rw [← Matrix.mul_assoc, sectorMat_adj_sort]

/-- The sector matrix times its adjoint is the sort projection, applied to a matrix. -/
theorem sectorMat_sectorMat_adj_apply {β : Type} (Y : Matrix (Fin (n + 2) → F.Pt) β ℂ) :
    J * (Jᴴ * Y) = Λ * Y := by
  rw [← Matrix.mul_assoc, F.sectorMat_range sort]

/-- The fused multiplication intertwines the tensor square of the sort projection, applied to a
    matrix. -/
theorem fusedMul_sort_apply {β : Type} (Y : Matrix ((Fin (n + 2) → F.Pt) × (Fin (n + 2) → F.Pt)) β ℂ) :
    Mf * ((Λ ⊗ₖ Λ) * Y) = Λ * (Mf * Y) := by
  rw [← Matrix.mul_assoc, F.fusedMul_kronecker_sector sort, Matrix.mul_assoc]

/-- **Products of compressed sector images**: `m(ιᴴJᴴu ⊗ ιᴴJᴴv) = ιᴴ Jᴴ m_reg(u ⊗ v)`. -/
theorem SlotResolution.compMulOf_columnTensor {u v : Matrix (Fin (n + 2) → F.Pt) Unit ℂ}
    (hu : Q * u = u) (hv : Q * v = v) :
    F.compMulOf sort R.ι * columnTensor (R.ιᴴ * (Jᴴ * u)) (R.ιᴴ * (Jᴴ * v)) =
      R.ιᴴ * (Jᴴ * (Mr * columnTensor u v)) := by
  rw [R.compMulOf_eq, frameMul_eq_sectorMat, regularMul_eq]
  simp only [Matrix.mul_assoc]
  rw [kronecker_mul_columnTensor', R.range_fix hu, R.range_fix hv, kronecker_mul_columnTensor',
    sectorMat_sectorMat_adj_apply, sectorMat_sectorMat_adj_apply, ← kronecker_mul_columnTensor',
    fusedMul_sort_apply, sectorMat_adj_sort_apply, R.adj_sectorAdj_regular_apply]

/-- The sort projection fixes the sector matrix, applied to a matrix. -/
theorem sort_sectorMat_apply {β : Type} (Y : Matrix (F.Tup sort) β ℂ) : J * Y = Λ * (J * Y) := by
  rw [← Matrix.mul_assoc, sort_sectorMat]

/-- Left multiplication by a compressed sector image. -/
theorem SlotResolution.compMulOf_insertLeftUnit {u : Matrix (Fin (n + 2) → F.Pt) Unit ℂ}
    (hu : Q * u = u) :
    F.compMulOf sort R.ι * insertLeftUnit (R.ιᴴ * (Jᴴ * u)) =
      R.ιᴴ * Jᴴ * (Mr * insertLeftUnit u) * J * R.ι := by
  rw [R.compMulOf_eq, frameMul_eq_sectorMat, regularMul_eq]
  simp only [Matrix.mul_assoc]
  rw [kron_self_mul_insertLeftUnit, R.range_fix hu,
    ← Matrix.mul_assoc (J ⊗ₖ J), kron_self_mul_insertLeftUnit, sectorMat_sectorMat_adj_apply,
    Matrix.mul_assoc, sort_sectorMat_apply (Y := R.ι), ← Matrix.mul_assoc (insertLeftUnit (Λ * u)),
    ← kron_self_mul_insertLeftUnit, Matrix.mul_assoc, fusedMul_sort_apply, sectorMat_adj_sort_apply,
    R.adj_sectorAdj_regular_apply, ← sort_sectorMat_apply (Y := R.ι)]

/-- Right multiplication by a compressed sector image. -/
theorem SlotResolution.compMulOf_insertRightUnit {u : Matrix (Fin (n + 2) → F.Pt) Unit ℂ}
    (hu : Q * u = u) :
    F.compMulOf sort R.ι * insertRightUnit (R.ιᴴ * (Jᴴ * u)) =
      R.ιᴴ * Jᴴ * (Mr * insertRightUnit u) * J * R.ι := by
  rw [R.compMulOf_eq, frameMul_eq_sectorMat, regularMul_eq]
  simp only [Matrix.mul_assoc]
  rw [kron_self_mul_insertRightUnit, R.range_fix hu,
    ← Matrix.mul_assoc (J ⊗ₖ J), kron_self_mul_insertRightUnit, sectorMat_sectorMat_adj_apply,
    Matrix.mul_assoc, sort_sectorMat_apply (Y := R.ι), ← Matrix.mul_assoc (insertRightUnit (Λ * u)),
    ← kron_self_mul_insertRightUnit, Matrix.mul_assoc, fusedMul_sort_apply, sectorMat_adj_sort_apply,
    R.adj_sectorAdj_regular_apply, ← sort_sectorMat_apply (Y := R.ι)]

variable (F sort) in
/-- **The compressed image of a point at a slot**: the fused slot point read on the sector and
compressed by `ι`. -/
def compSlotImage (c : F.Pt) (i : Fin (n + 2)) : Matrix (Fin k) Unit ℂ :=
  R.ιᴴ * ((F.sectorMat sort)ᴴ * F.fusedSlotPoint c i)

variable (F) in
/-- The fused slot points are regular. -/
theorem fusedSlotPoint_supported (c : F.Pt) (i : Fin (n + 2)) :
    Q * F.fusedSlotPoint c i = F.fusedSlotPoint c i :=
  physicalRegularSlotPoint_supported (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
    F.fR_natural (oneWireBasisPoint (fun _ => c)) i

variable (F) in
/-- The fused slot points at one slot are orthogonal idempotents for the regular multiplication. -/
theorem fusedSlotPoint_mul_slot (c c' : F.Pt) (i : Fin (n + 2)) :
    Mr * columnTensor (F.fusedSlotPoint c i) (F.fusedSlotPoint c' i) =
      if c = c' then F.fusedSlotPoint c i else 0 :=
  F.fused.regularMul_slotImage () n i c c'

variable (F) in
/-- When there are `n + 2` points, the fused slot points of one point at distinct slots multiply to
    zero. -/
theorem fusedSlotPoint_mul_point (full : Fintype.card F.Pt = n + 2) (c : F.Pt) (i j : Fin (n + 2)) :
    Mr * columnTensor (F.fusedSlotPoint c i) (F.fusedSlotPoint c j) =
      if i = j then F.fusedSlotPoint c i else 0 :=
  F.fused.regularMul_slotImage_point () n full c i j

/-- The compressed slot images of points at one slot are orthogonal idempotents. -/
theorem SlotResolution.compSlotImage_mul_slot (c c' : F.Pt) (i : Fin (n + 2)) :
    F.compMulOf sort R.ι * columnTensor (F.compSlotImage sort R c i) (F.compSlotImage sort R c' i) =
      if c = c' then F.compSlotImage sort R c i else 0 := by
  rw [compSlotImage, compSlotImage, R.compMulOf_columnTensor (F.fusedSlotPoint_supported c i)
    (F.fusedSlotPoint_supported c' i), F.fusedSlotPoint_mul_slot]
  split_ifs <;> simp

/-- When the fused code has exactly `n + 2` points, the compressed images of one point at distinct
    slots are orthogonal idempotents. -/
theorem SlotResolution.compSlotImage_mul_point (full : Fintype.card F.Pt = n + 2) (c : F.Pt)
    (i j : Fin (n + 2)) :
    F.compMulOf sort R.ι * columnTensor (F.compSlotImage sort R c i) (F.compSlotImage sort R c j) =
      if i = j then F.compSlotImage sort R c i else 0 := by
  rw [compSlotImage, compSlotImage, R.compMulOf_columnTensor (F.fusedSlotPoint_supported c i)
    (F.fusedSlotPoint_supported c j), F.fusedSlotPoint_mul_point full]
  split_ifs <;> simp

variable (F) in
/-- The fused slot point at the last slot: the regular projection of the units with the point on
the last wire. -/
theorem fusedSlotPoint_last (c : F.Pt) :
    F.fusedSlotPoint c (Fin.last (n + 1)) =
      Q * (horizontalCableMatrix (cableUnitMatrix (C := F.Pt) (n + 1))
        (1 : Matrix (Fin 1 → F.Pt) (Fin 1 → F.Pt) ℂ) * oneWireBasisPoint (fun _ => c)) := by
  have hs : swap (Fin.last (n + 1)) (Fin.last (n + 1)) = 1 := Equiv.swap_self _
  unfold fusedSlotPoint physicalRegularSlotPoint physicalRegularSlotMap
  rw [hs, map_one, Matrix.one_mul, Matrix.mul_assoc]
  rfl

variable (F) in
/-- The sort projection kills the units of a point whose sort differs from the last slot. -/
theorem sortProjection_units_point {w : Fin (n + 2) → σ} {c : F.Pt} (h : w (Fin.last (n + 1)) ≠ c.1) :
    F.sortProjection w * (horizontalCableMatrix (cableUnitMatrix (C := F.Pt) (n + 1))
      (1 : Matrix (Fin 1 → F.Pt) (Fin 1 → F.Pt) ℂ) * oneWireBasisPoint (fun _ => c)) = 0 := by
  rw [RegularMoves.units_eq_append]
  ext v u
  rw [sortProjection, Matrix.diagonal_mul, Matrix.mul_apply, Matrix.zero_apply]
  by_cases hv : ∀ j, (v j).1 = w j
  · have hne : v (Fin.last (n + 1)) ≠ c := fun e => h (by rw [← hv, e])
    simp only [hv, implies_true, ↓reduceIte, one_mul]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x = fun _ => c
    · subst hx
      simp [appendWireMatrix_apply, hne]
    · simp [oneWireBasisPoint, hx]
  · simp [hv]

variable (F) in
/-- **A point has no image at a slot of another sort on the sector.** -/
theorem sectorMat_adj_fusedSlotPoint_eq_zero {c : F.Pt} {i : Fin (n + 2)} (h : c.1 ≠ sort i) :
    Jᴴ * F.fusedSlotPoint c i = 0 := by
  let g : Perm (Fin (n + 2)) := swap (Fin.last (n + 1)) i
  have move : F.fρ n g * F.fusedSlotPoint c (Fin.last (n + 1)) = F.fusedSlotPoint c i := by
    have e := RegularMoves.exchange_slotPoint F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
      F.fR_natural F.fR_flip g (oneWireBasisPoint (fun _ => c)) (Fin.last (n + 1))
    rw [show g (Fin.last (n + 1)) = i from swap_apply_left _ _] at e
    exact e
  have conj : Λ * F.fρ n g = F.fρ n g * F.sortProjection (fun j => sort (g j)) := by
    rw [F.fusedExchange_sortProjection n g]
    congr 2
    funext j
    exact (congrArg sort (Equiv.apply_symm_apply g j)).symm
  have hw : (fun j => sort (g j)) (Fin.last (n + 1)) ≠ c.1 := by
    change sort (g (Fin.last (n + 1))) ≠ c.1
    rw [show g (Fin.last (n + 1)) = i from swap_apply_left _ _]
    exact Ne.symm h
  rw [← sectorMat_adj_sort_apply, ← move, ← Matrix.mul_assoc Λ, conj, Matrix.mul_assoc,
    fusedSlotPoint_last, ← Matrix.mul_assoc (F.sortProjection _),
    ← F.fusedRegular_sortProjection n, Matrix.mul_assoc, F.sortProjection_units_point hw]
  simp

/-- The compressed slot image of a point at a slot of another sort vanishes. -/
theorem SlotResolution.compSlotImage_eq_zero {c : F.Pt} {i : Fin (n + 2)} (h : c.1 ≠ sort i) :
    F.compSlotImage sort R c i = 0 := by
  rw [compSlotImage, F.sectorMat_adj_fusedSlotPoint_eq_zero h, Matrix.mul_zero]

/-- The compressed regular unit. -/
theorem SlotResolution.compUnit_col :
    R.ιᴴ * (Jᴴ * physicalRegularProductUnit (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
      F.fR_natural) = Matrix.of fun t (_ : Unit) => (R.ιᴴ *ᵥ F.frameUnit sort) t := by
  unfold physicalRegularProductUnit
  change R.ιᴴ * (Jᴴ * (Q * _)) = _
  rw [R.adj_sectorAdj_regular_apply, ← F.sectorMat_unit sort]
  ext t u
  simp [Matrix.mul_apply, mulVec, dotProduct]

/-- At a slot of sort `s` the compressed slot images of the points of sort `s` sum to the
    compressed frame unit. -/
theorem SlotResolution.sum_compSlotImage_sort {s : σ} {i : Fin (n + 2)} (hs : sort i = s) :
    ∑ x : F.X s, F.compSlotImage sort R ⟨s, x⟩ i =
      Matrix.of fun t (_ : Unit) => (R.ιᴴ *ᵥ F.frameUnit sort) t := by
  have all : ∑ c : F.Pt, F.compSlotImage sort R c i =
      Matrix.of fun t (_ : Unit) => (R.ιᴴ *ᵥ F.frameUnit sort) t := by
    rw [← R.compUnit_col]
    simp only [compSlotImage, ← Matrix.mul_sum]
    congr 2
    exact F.fused.sum_slotImage () n i
  rw [← all, Fintype.sum_sigma, Finset.sum_eq_single s]
  · intro t _ ht
    exact Finset.sum_eq_zero fun x _ => R.compSlotImage_eq_zero (by rw [hs]; exact ht)
  · simp

/-- When the fused code has exactly `n + 2` points, the compressed slot images of one point summed
    over all slots give the compressed frame unit. -/
theorem SlotResolution.sum_compSlotImage_point (full : Fintype.card F.Pt = n + 2) (c : F.Pt) :
    ∑ i : Fin (n + 2), F.compSlotImage sort R c i =
      Matrix.of fun t (_ : Unit) => (R.ιᴴ *ᵥ F.frameUnit sort) t := by
  rw [← R.compUnit_col]
  simp only [compSlotImage, ← Matrix.mul_sum]
  congr 2
  exact F.fused.sum_slotImage_point () n full c

variable (sort) in
/-- The slot of number `j` among the slots of sort `s`. -/
def slotAt (s : σ) (j : Fin (F.slotCount sort s)) : Fin (n + 2) := (slotSigma sort).symm ⟨s, j⟩

/-- The `j`th slot of sort `s` has sort `s`. -/
theorem sort_slotAt (s : σ) (j : Fin (F.slotCount sort s)) : sort (F.slotAt sort s j) = s :=
  slotSigma_symm_sort sort ⟨s, j⟩

/-- Enumerating the slots of one sort is injective. -/
theorem slotAt_injective (s : σ) : Function.Injective (F.slotAt sort s) := by
  intro j j' h
  have := (slotSigma sort).symm.injective h
  simpa using this

/-- **The pointed slots of the sort of a point** on the slot resolution: the compressed images of the
vectors of the code `s` at the slots of sort `s`, with the named point `x`. Only the point of the one
code `s` enters. -/
def slotPointedAt (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) {s : σ} (x₀ : F.X s) :
    PointedSlots (F.compMulOf sort R.ι) (R.ιᴴ *ᵥ F.frameUnit sort) where
  X := F.X s
  slots := F.slotCount sort s
  γ j := Matrix.of fun t x => F.compSlotImage sort R ⟨s, x⟩ (F.slotAt sort s j) t ()
  point := x₀
  mul j x x' t := by
    have h := congrFun (congrFun (R.compSlotImage_mul_slot ⟨s, x⟩ ⟨s, x'⟩ (F.slotAt sort s j)) t) ()
    simp only [Matrix.mul_apply, columnTensor, of_apply, Fintype.sum_prod_type, ← mul_assoc] at h
    simp only [of_apply]
    rw [h]
    by_cases hx : x = x'
    · subst hx
      simp
    · have hc : (⟨s, x⟩ : F.Pt) ≠ ⟨s, x'⟩ := fun e => hx (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
      simp [hc, hx]
  unit j t := by
    have h := congrFun (congrFun (R.sum_compSlotImage_sort (F.sort_slotAt s j)) t) ()
    simpa [Matrix.sum_apply] using h
  orth j j' t hj := by
    have h := congrFun (congrFun (R.compSlotImage_mul_point (F.card_pt_of_full sort full) ⟨s, x₀⟩
      (F.slotAt sort s j) (F.slotAt sort s j')) t) ()
    simp only [Matrix.mul_apply, columnTensor, of_apply, Fintype.sum_prod_type, ← mul_assoc] at h
    simp only [of_apply]
    rw [h]
    simp [(F.slotAt_injective s).ne hj]
  sum t := by
    have h := congrFun (congrFun (R.sum_compSlotImage_point (F.card_pt_of_full sort full) ⟨s, x₀⟩) t) ()
    simp only [Matrix.sum_apply, of_apply] at h
    rw [← h, ← (slotSigma sort).symm.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single s]
    · rfl
    · intro t' _ ht
      exact Finset.sum_eq_zero fun j _ => by
        rw [R.compSlotImage_eq_zero (by rw [slotSigma_symm_sort sort ⟨t', j⟩]; exact Ne.symm ht)]
        rfl
    · simp

/-- **The pointed slots of the sort `s`** on the slot resolution, with the named point `p s` of a point
function: the pointed slots at the point `p s`. -/
def slotPointed (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (p : ∀ s, F.X s) (s : σ) :
    PointedSlots (F.compMulOf sort R.ι) (R.ιᴴ *ᵥ F.frameUnit sort) :=
  slotPointedAt R full (p s)

omit [Fintype σ] [DecidableEq σ] in
/-- Entrywise formula for a multiplication with a vector inserted on the left input. -/
theorem mul_insertLeftUnit_apply {X : Type} [Fintype X] [DecidableEq X] (M : Matrix X (X × X) ℂ)
    (z : Matrix X Unit ℂ) (t b : X) : (M * insertLeftUnit z) t b = ∑ a, M t (a, b) * z a () := by
  simp only [insertLeftUnit, Matrix.mul_apply, kronecker_apply, submatrix_apply, id, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype σ] [DecidableEq σ] in
/-- Entrywise formula for a multiplication with a vector inserted on the right input. -/
theorem mul_insertRightUnit_apply {X : Type} [Fintype X] [DecidableEq X] (M : Matrix X (X × X) ℂ)
    (z : Matrix X Unit ℂ) (t b : X) : (M * insertRightUnit z) t b = ∑ a, M t (b, a) * z a () := by
  simp only [insertRightUnit, Matrix.mul_apply, kronecker_apply, submatrix_apply, id, Matrix.one_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq']

/-- Slot exchanges of sortwise permutations commute with the sort projection. -/
theorem fusedExchange_slotPerm_sort (g : SlotPerm (F.slotCount sort)) :
    F.fρ n (slotPerm sort g) * Λ = Λ * F.fρ n (slotPerm sort g) :=
  SymPlGH.Evaluation.Frames.CodeFamily.fρ_slotPerm_sortProjection ..

/-- **Rule 2 for the compressed images**: `α_g` carries the image at slot `i` to the image at
`g i`. -/
theorem SlotResolution.compSlotImage_moves (g : SlotPerm (F.slotCount sort)) (c : F.Pt)
    (i : Fin (n + 2)) :
    R.α g * F.compSlotImage sort R c i = F.compSlotImage sort R c (slotPerm sort g i) := by
  have ex := RegularMoves.exchange_slotPoint F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
    F.fR_natural F.fR_flip (slotPerm sort g) (oneWireBasisPoint (fun _ => c)) i
  change F.fρ n (slotPerm sort g) * F.fusedSlotPoint c i = F.fusedSlotPoint c (slotPerm sort g i) at ex
  rw [R.α_def, compSlotImage, compSlotImage]
  change R.ιᴴ * (Jᴴ * F.fρ n (slotPerm sort g) * J) * R.ι * (R.ιᴴ * (Jᴴ * F.fusedSlotPoint c i)) = _
  simp only [Matrix.mul_assoc]
  rw [R.range_fix (F.fusedSlotPoint_supported c i), sectorMat_sectorMat_adj_apply,
    ← Matrix.mul_assoc (F.fρ n _), fusedExchange_slotPerm_sort, Matrix.mul_assoc,
    sectorMat_adj_sort_apply, ex]

/-- The slot permutation of `g` sends the `j`th slot of sort `s` to the `g s j`th one. -/
theorem slotPerm_slotAt (g : SlotPerm (F.slotCount sort)) (s : σ) (j : Fin (F.slotCount sort s)) :
    slotPerm sort g (F.slotAt sort s j) = F.slotAt sort s (g s j) :=
  slotPerm_symm_mk sort g s j

variable (F) in
/-- The point flips of a family give the point flips of its fused code. -/
theorem fused_pointFlips {s : σ} {p : F.X s} (flips : F.PointFlips s p) :
    F.fused.PointFlips () ⟨s, p⟩ := by
  rintro ⟨⟩ ⟨t, a⟩ ⟨⟨t₁, b⟩, ⟨t₂, z⟩⟩
  change F.fusedCross (⟨s, p⟩, ⟨t, a⟩) (⟨t₁, b⟩, ⟨t₂, z⟩) = _
  by_cases h₁ : t₁ = t
  · by_cases h₂ : t₂ = s
    · subst h₁ h₂
      rw [F.fusedCross_mk, flips]
      by_cases e : (b, z) = (a, p)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        simp
      · have e' : ((⟨t₁, b⟩, ⟨t₂, z⟩) : F.Pt × F.Pt) ≠ (⟨t₁, a⟩, ⟨t₂, p⟩) := by
          intro h
          apply e
          simp only [Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
          rw [h.1, h.2]
        split_ifs with h1
        · exact absurd h1 e'
        · rfl
    · rw [F.fusedCross_eq_zero _ _ (Or.inr h₂)]
      have : ((⟨t₁, b⟩, ⟨t₂, z⟩) : F.Pt × F.Pt) ≠ (⟨t, a⟩, ⟨s, p⟩) := by
        intro h
        exact h₂ (congrArg Sigma.fst (Prod.mk.inj h).2)
      split_ifs with hh
      · exact absurd hh this
      · rfl
  · rw [F.fusedCross_eq_zero _ _ (Or.inl h₁)]
    have : ((⟨t₁, b⟩, ⟨t₂, z⟩) : F.Pt × F.Pt) ≠ (⟨t, a⟩, ⟨s, p⟩) := by
      intro h
      exact h₁ (congrArg Sigma.fst (Prod.mk.inj h).1)
    split_ifs with hh
    · exact absurd hh this
    · rfl

/-- The fused slot points of a point carried by the point flips are central in the regular
product. -/
theorem fusedSlotPoint_central (full : Fintype.card F.Pt = n + 2) {s : σ} {p : F.X s}
    (flips : F.PointFlips s p) (i : Fin (n + 2)) :
    Mr * insertLeftUnit (F.fusedSlotPoint ⟨s, p⟩ i) = Mr * insertRightUnit (F.fusedSlotPoint ⟨s, p⟩ i) := by
  have c := F.fused.regularSlots_central () n full (F.fused_pointFlips flips) i
  ext t b
  rw [mul_insertLeftUnit_apply, mul_insertRightUnit_apply]
  exact c t b

/-- The compressed images of a point carried by the point flips are central. -/
theorem SlotResolution.compSlotImage_central (full : Fintype.card F.Pt = n + 2) {s : σ} {p : F.X s}
    (flips : F.PointFlips s p) (i : Fin (n + 2)) :
    F.compMulOf sort R.ι * insertLeftUnit (F.compSlotImage sort R ⟨s, p⟩ i) =
      F.compMulOf sort R.ι * insertRightUnit (F.compSlotImage sort R ⟨s, p⟩ i) := by
  rw [compSlotImage, R.compMulOf_insertLeftUnit (F.fusedSlotPoint_supported _ i),
    R.compMulOf_insertRightUnit (F.fusedSlotPoint_supported _ i), F.fusedSlotPoint_central full flips]

/-- The compressed image of the point is idempotent for the left multiplication. -/
theorem SlotResolution.compSlotImage_leftAction_idem (c : F.Pt) (i : Fin (n + 2)) :
    frobeniusLeftAction (F.compMulOf sort R.ι) (F.compSlotImage sort R c i) *
        frobeniusLeftAction (F.compMulOf sort R.ι) (F.compSlotImage sort R c i) =
      frobeniusLeftAction (F.compMulOf sort R.ι) (F.compSlotImage sort R c i) := by
  set m := F.compMulOf sort R.ι
  set z := F.compSlotImage sort R c i
  have laws := R.specialDaggerFrobenius
  have inter : IntertwinesRightProduct m (frobeniusLeftAction m z * frobeniusLeftAction m z) := by
    have h := frobeniusLeftAction_intertwines m z laws.assoc
    change frobeniusLeftAction m z * m = m * (frobeniusLeftAction m z ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) at h
    change frobeniusLeftAction m z * frobeniusLeftAction m z * m =
      m * ((frobeniusLeftAction m z * frobeniusLeftAction m z) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc, ← mul_kronecker_mul,
      Matrix.one_mul]
  have read := inter.eq_leftAction laws.leftUnit (Matrix.mul_one _)
  have unitRead : frobeniusLeftAction m z * R.unitCol = z := by
    rw [frobeniusLeftAction_at_unit m z R.unitCol 1 laws.rightUnit, Matrix.one_mul]
  have square : frobeniusLeftAction m z * z = z := by
    have h := R.compSlotImage_mul_slot c c i
    simp only [↓reduceIte] at h
    rw [frobeniusLeftAction, Matrix.mul_assoc, insertLeftUnit_mul_column]
    exact h
  rw [read, Matrix.mul_assoc, unitRead, square]

end SymPlGH.Evaluation.Frames.CodeFamily
