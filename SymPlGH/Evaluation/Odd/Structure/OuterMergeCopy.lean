module

public import SymPlGH.Evaluation.Odd.Structure.OuterSlotPoints
public import SymPlGH.Evaluation.Odd.Structure.OuterMidCut
public import SymPlGH.Evaluation.Odd.Structure.BlockCommute

/-!
# The merge of one pair reads its own copy when the mixed passage is literal (Lemmas 13.19 and 15.17, Theorem 15.11)

Lemmas 13.19 and 15.17, Theorem 15.11 (the mixed passage of `O_L` and `O_R` is the literal exchange).

For a code family `F` on two sorts with an outer opening `O`, a position pair `c` and the merge
`m_c = mergeCoordOn F O 1 (fun _ => c)` of one adjoined pair with the old slots at `c`, with the slices
`R_g t₁ t = m_c (t₁, g) t` at the points `g` of the pair:

* `pairPointContract O g`: the contraction of the two new wires against the points of `g`; the slice `R_g` is the
  compression `ιᴴ X_g ι` of the old frame map `X_g = (1 ⊗ e_gᴴ) Mg_c` (`mergeCoordOn_one_slice`), `X_g ι` lies in the
  range of the old coordinates (`range_pairPointContract_merge`) and is the product of the projections of the two
  slots of `c` on the points of `g` (`pairPointContract_merge`);
* `mergeCoordOn_one_copy`: **when the mixed passage is the literal exchange, every slice is a projection**,
  `R_gᴴ R_g = R_g`, so the merge reads its own copy;
* `midCut_merge_outer_literal`: the coevaluation cut in the middle by `m_cᴴ (1 ⊗ E_π) m_c` is the pinned merge, for
  every carrier, when the mixed passage is the literal exchange.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CopyPartition

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- No spectator wires: a matrix beside no spectators is the matrix. -/
theorem withSpectators_zero_eq {a b : ℕ} (X : Matrix (Fin a → C) (Fin b → C) ℂ) :
    withSpectators 0 (rfl : a + 0 = a) (rfl : b + 0 = b) X = X := by
  ext y x
  have h2 : (splitCable a 0 a rfl y).2 = (splitCable b 0 b rfl x).2 := Subsingleton.elim _ _
  change X (splitCable a 0 a rfl y).1 (splitCable b 0 b rfl x).1 *
    (1 : Matrix (Fin 0 → C) (Fin 0 → C) ℂ) (splitCable a 0 a rfl y).2 (splitCable b 0 b rfl x).2 = X y x
  rw [h2, Matrix.one_apply_eq, mul_one]
  rfl

end SymPlGH.CopyPartition

namespace SymPlGH.Evaluation.Odd

open Equiv Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

variable (F : CodeFamily Bool) (O : OuterOpening F)

local notation "PM" => pairMerges (n := O.n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural
local notation "Q" => Subtype.val (physicalDistinctTupleProjection (n := O.n) F.fR F.fR_square F.fR_braid
  F.fR_adjoint F.fR_fix F.fR_natural)
local notation "J" => fusedOldIota F O
local notation "ι₁" => fusedAdjoinedIota F O 1

/-- **The contraction of the two new wires against the points of the pair `g`.** -/
def pairPointContract (g : Fin 1 → F.X false × F.X true) :
    Matrix (Fin (O.n + 2) → F.Pt) (Fin (O.n + 2 * 1 + 2) → F.Pt) ℂ :=
  Matrix.of fun u v => if v = (splitCable (O.n + 2) (2 * 1) (O.n + 2 * 1 + 2) (by omega)).symm
    (u, pairCable F 1 g) then 1 else 0

/-- The slice of a map into the frame with one pair at the points `g` is read by the contraction of the new wires. -/
theorem adjoint_fusedAdjoinedIota_one_apply (X : Matrix (Fin (O.n + 2 * 1 + 2) → F.Pt) (Fin O.k) ℂ)
    (g : Fin 1 → F.X false × F.X true) (t₁ t : Fin O.k) :
    ((ι₁)ᴴ * X) (t₁, g) t = ((J)ᴴ * (pairPointContract F O g * X)) t₁ t := by
  rw [fusedAdjoinedIota_eq_split]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Equiv.refl_apply, adjPairsMat, pairPointContract, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← (splitCable (O.n + 2) (2 * 1) (O.n + 2 * 1 + 2) (by omega)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (pairCable F 1 g)]
  · simp
  · intro w _ hw
    simp [hw]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The slice of the merge at the points `g` is the compression of the contracted merge.** -/
theorem mergeCoordOn_one_slice (c : Fin 1 → PositionPair F O) (g : Fin 1 → F.X false × F.X true) (t₁ t : Fin O.k) :
    mergeCoordOn F O 1 c (t₁, g) t =
      ((J)ᴴ * (pairPointContract F O g * (PM 1 (fun j => pairSlots F O (c j)) * J))) t₁ t := by
  rw [mergeCoordOn_eq, Matrix.mul_assoc]
  exact adjoint_fusedAdjoinedIota_one_apply F O _ g t₁ t

/-- The contraction of the new wires carries the coordinates of the frame with one pair to the old coordinates. -/
theorem pairPointContract_mul_iota (g : Fin 1 → F.X false × F.X true) :
    pairPointContract F O g * ι₁ = J * Matrix.of fun (t : Fin O.k) (x : Fin O.k × (Fin 1 → F.X false × F.X true)) =>
      if t = x.1 then adjPairsMat F 1 (pairCable F 1 g) x.2 else 0 := by
  rw [fusedAdjoinedIota_eq_split]
  ext u ⟨t₁, g'⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.refl_apply,
    pairPointContract, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Equiv.apply_symm_apply, mul_ite, mul_zero]

/-- **The contracted merge lies in the range of the old coordinates.** -/
theorem range_pairPointContract_merge (c : Fin 1 → PositionPair F O) (g : Fin 1 → F.X false × F.X true) :
    J * ((J)ᴴ * (pairPointContract F O g * (PM 1 (fun j => pairSlots F O (c j)) * J))) =
      pairPointContract F O g * (PM 1 (fun j => pairSlots F O (c j)) * J) := by
  have proj := fusedAdjoinedIota_proj_pairMerges F O 1 (fun j => c j)
  rw [← proj, ← Matrix.mul_assoc (pairPointContract F O g), pairPointContract_mul_iota, Matrix.mul_assoc J,
    ← Matrix.mul_assoc (J)ᴴ, ← Matrix.mul_assoc J, fusedOldIota_iso, Matrix.mul_one]

/-- The cable of the old wires with the points of one pair appended. -/
theorem pairCable_join (u : Fin (O.n + 2) → F.Pt) (g : Fin 1 → F.X false × F.X true) :
    ((splitCable (O.n + 2) (2 * 1) (O.n + 2 * 1 + 2) (by omega)).symm (u, pairCable F 1 g) :
        Fin (O.n + 2 * 1 + 2) → F.Pt) =
      Fin.snoc (Fin.snoc u (⟨false, (g 0).1⟩ : F.Pt)) (⟨true, (g 0).2⟩ : F.Pt) := by
  funext k
  rw [snoc_snoc_apply]
  change (if hk : k.val < O.n + 2 then u ⟨k, hk⟩ else pairCable F 1 g ⟨k.val - (O.n + 2), by omega⟩) = _
  by_cases hk : k.val < O.n + 2
  · rw [dite_eq_left hk, dite_eq_left hk]
  · rw [dite_eq_right hk, dite_eq_right hk]
    by_cases h2 : k.val = O.n + 2
    · rw [ite_eq_left h2]
      simp [pairCable, h2]
    · have h3 : k.val = O.n + 3 := by omega
      rw [ite_eq_right h2]
      simp [pairCable, h3]

/-- **The contraction of the new wires against `g` is the contraction of the last wire twice.** -/
theorem pairPointContract_eq (g : Fin 1 → F.X false × F.X true)
    (X : Matrix (Fin (O.n + 2 * 1 + 2) → F.Pt) (Fin O.k) ℂ) :
    pairPointContract F O g * X =
      lastPointContract (N := O.n + 2) (⟨false, (g 0).1⟩ : F.Pt) *
        (lastPointContract (N := O.n + 3) (⟨true, (g 0).2⟩ : F.Pt) * X) := by
  ext u t
  simp only [Matrix.mul_apply, pairPointContract, lastPointContract, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [pairCable_join]

/-- The merges of one pair are the raw copy of its slots after the regular projection. -/
theorem pairMerges_one_eq (c : Fin 1 → Fin (O.n + 2) × Fin (O.n + 2)) :
    PM 1 c = rawTwoSlotCopy (n := O.n) F.fR F.fR_square F.fR_braid (c 0).1 (c 0).2 * Q := by
  rw [pairMerges_eq_raw F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural]
  change withSpectators 0 _ _ (rawTwoSlotCopy (n := O.n) F.fR F.fR_square F.fR_braid (c 0).1 (c 0).2) * 1 * Q = _
  rw [withSpectators_zero_eq, Matrix.mul_one]

local notation "P" => slotPointProj (n := O.n) F.fR F.fR_square F.fR_braid

/-- **The contracted merge is the product of the projections of the two slots on the points of the pair.** -/
theorem pairPointContract_merge (c : PositionPair F O) (g : Fin 1 → F.X false × F.X true) :
    pairPointContract F O g * (PM 1 (fun _ => pairSlots F O c) * J) =
      P (pairSlots F O c).1 ⟨false, (g 0).1⟩ * P (pairSlots F O c).2 ⟨true, (g 0).2⟩ * J := by
  rw [pairPointContract_eq, pairMerges_one_eq, Matrix.mul_assoc _ Q, regular_mul_fusedOldIota,
    ← lastPointContract_rawTwoSlotCopy F.fR F.fR_square F.fR_braid F.fR_adjoint]
  simp only [Matrix.mul_assoc]

variable (hlit : F.cross false true = coordinateCodeExchange (D := F.X false) (X := F.X true))

include hlit in
/-- **The merge of one pair reads its own copy** when the mixed passage is literal: every slice `R_g` of
`m_c = mergeCoordOn F O 1 (fun _ => c)` is a projection, `R_gᴴ R_g = R_g`. -/
theorem mergeCoordOn_one_copy (c : PositionPair F O) (g : Fin 1 → F.X false × F.X true) (t t₀ : Fin O.k) :
    ∑ t₁, star (mergeCoordOn F O 1 (fun _ => c) (t₁, g) t) * mergeCoordOn F O 1 (fun _ => c) (t₁, g) t₀ =
      mergeCoordOn F O 1 (fun _ => c) (t, g) t₀ := by
  have hslice : ∀ t₁ t', mergeCoordOn F O 1 (fun _ => c) (t₁, g) t' =
      ((J)ᴴ * (pairPointContract F O g * (PM 1 (fun _ => pairSlots F O c) * J))) t₁ t' :=
    fun t₁ t' => mergeCoordOn_one_slice F O _ g t₁ t'
  simp only [hslice]
  have hrange := range_pairPointContract_merge F O (fun _ => c) g
  rw [pairPointContract_merge] at hrange ⊢
  set A := P (pairSlots F O c).1 ⟨false, (g 0).1⟩ with hA
  set B := P (pairSlots F O c).2 ⟨true, (g 0).2⟩ with hB
  have hAa : Aᴴ = A := slotPointProj_adjoint F.fR F.fR_square F.fR_braid F.fR_adjoint _ _
  have hBa : Bᴴ = B := slotPointProj_adjoint F.fR F.fR_square F.fR_braid F.fR_adjoint _ _
  have hAA : A * A = A := slotPointProj_idem F.fR F.fR_square F.fR_braid _ _
  have hBB : B * B = B := slotPointProj_idem F.fR F.fR_square F.fR_braid _ _
  have hS : F.sortProjection O.sort * J = J := sortProjection_mul_fusedOldIota F O
  have hsort : O.sort (pairSlots F O c).1 ≠ O.sort (pairSlots F O c).2 := by
    rw [(pairSlots_sort F O c).1, (pairSlots_sort F O c).2]
    decide
  have hcomm := slotPointProj_commute_sector F hlit O.n (pairSlots F O c).1 (pairSlots F O c).2
    ⟨false, (g 0).1⟩ ⟨true, (g 0).2⟩ O.sort hsort
  rw [← hA, ← hB] at hcomm
  have hBAB : B * A * B * J = A * B * J := by
    calc B * A * B * J = B * (A * B * F.sortProjection O.sort) * J := by simp only [Matrix.mul_assoc, hS]
      _ = (B * B) * A * (F.sortProjection O.sort * J) := by rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = B * A * F.sortProjection O.sort * J := by rw [hBB]; simp only [Matrix.mul_assoc, hS]
      _ = A * B * J := by rw [← hcomm, Matrix.mul_assoc _ (F.sortProjection O.sort), hS]
  have key : ((J)ᴴ * (A * B * J))ᴴ * ((J)ᴴ * (A * B * J)) = (J)ᴴ * (A * B * J) := by
    calc ((J)ᴴ * (A * B * J))ᴴ * ((J)ᴴ * (A * B * J)) = (A * B * J)ᴴ * (J * ((J)ᴴ * (A * B * J))) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      _ = (J)ᴴ * (B * (A * A) * B * J) := by
          rw [hrange, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAa, hBa]; simp only [Matrix.mul_assoc]
      _ = (J)ᴴ * (A * B * J) := by rw [hAA, hBAB]
  have e := congrFun (congrFun key t) t₀
  rw [Matrix.mul_apply] at e
  simpa only [Matrix.conjTranspose_apply] using e

include hlit in
/-- **The coevaluation cut in the middle by the merged projection on one point of the pair is the pinned merge**
(Section 15) when the mixed passage is literal: the passage of the pair is magic (the blocks of the two sorts commute
by the literal half-braid) and the merge reads its own copy (`mergeCoordOn_one_copy`). -/
theorem midCut_merge_outer_literal {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : F.Carrier Y) (c : PositionPair F O)
    (π : Fin 1 → F.X false × F.X true) {Y' : Type} [Fintype Y'] [DecidableEq Y'] (cup : Matrix (Y × Y') Unit ℂ) :
    ltensorMat (F.compPass Pc O.sort O.res.ι)
        (((mergeCoordOn F O 1 (fun _ => c))ᴴ * ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ Matrix.single π π (1 : ℂ)) *
          mergeCoordOn F O 1 (fun _ => c)) ⊗ₖ (1 : Matrix Y' Y' ℂ)) *
        ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ cup) =
      (((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ blockPin (fun g => passageBlock (Codes.slotPairsPass Pc 1) π g) cup) *
        mergeCoordOn F O 1 (fun _ => c)).submatrix id Prod.fst := by
  have hbraid := Pc.braid false true
  rw [hlit] at hbraid
  exact midCut_merge_outer F O Pc c (slotPairsPass_one_magic F Pc (ProbeHalfBraid.blocks_commute_of_literal hbraid)) π
    (mergeCoordOn_one_copy F O hlit c) cup

end SymPlGH.Evaluation.Odd
