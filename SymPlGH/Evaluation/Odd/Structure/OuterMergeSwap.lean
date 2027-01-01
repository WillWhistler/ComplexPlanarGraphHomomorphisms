module

public import SymPlGH.Core.RawMergesSpectatorPoint
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedMergeNewPoints
public import SymPlGH.Evaluation.Odd.Record.FrameSlotPoints
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentRight

/-!
# The merges of two pairs made in the other order (Lemma 15.17, Section 13)

Lemma 15.17 (with several independent pairs the merges are made one pair at a time),
Section 13 (slot products, units, adjoints and permutations on the full frame are actual), Lemma 13.19 (the merges copy
slots of the regular frame into new wires).

The raw merges of two pairs at the position pairs `c 0, c 1` and at `c 1, c 0` differ by the exchange of the wires of
the two pairs. Read on the sectors, the adjoints of both are algebra maps of the frames; they agree on the points at
single slots, which generate the frame:

* `sectorConj_adjoint_mulVec_tupSlotPoint`: a product of exchanges and COPYs read on the sectors carries a slot point
  as it carries the wire point;
* `frameHom_eq_of_points`, `sectorConj_eq_of_wirePoints`: **two algebra maps of the frames agreeing on the slot points
  are equal**; so are two products of exchanges and COPYs carrying every wire point to the same wire point;
* `pairBlockSwap`, `adjoinedSort_two_pairBlockSwap`: the exchange of the wires of the two pairs, which keeps the sorts;
* `rawAdjoinedMergeOn_two_swap`: **the raw merges at `c` are the exchange of the two pairs after the raw merges at
  `c 1, c 0`**;
* `mergeCoordOn_two_swap`: the same for the merges in the coordinates, the exchange compressed by the coordinates of
  the frame with two pairs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section Points

variable (F : CodeFamily Bool)

/-- **A product of exchanges and COPYs read on the sectors carries a slot point as it carries the wire point.** -/
theorem sectorConj_adjoint_mulVec_tupSlotPoint {a b : ℕ} {w : Fin (a + 1) → Bool} {v : Fin (b + 1) → Bool}
    {M : Matrix (Fin (b + 1) → F.Pt) (Fin (a + 1) → F.Pt) ℂ} (h : F.ExchangeCopy w v M) (k : Fin (b + 1))
    (k' : Fin (a + 1)) (t : F.Pt) (hw : Mᴴ *ᵥ wirePoint k t = wirePoint k' t) :
    ((F.sectorMat v)ᴴ * M * F.sectorMat w)ᴴ *ᵥ tupSlotPoint F v k t = tupSlotPoint F w k' t := by
  have hsec' : F.sortProjection w * Mᴴ = Mᴴ * F.sortProjection v := by
    have e := congrArg conjTranspose h.sector
    rw [conjTranspose_mul, conjTranspose_mul, F.sortProjection_adjoint, F.sortProjection_adjoint] at e
    exact e
  have hM : (F.sectorMat w)ᴴ * Mᴴ * F.sectorMat v * (F.sectorMat v)ᴴ = (F.sectorMat w)ᴴ * Mᴴ := by
    rw [Matrix.mul_assoc _ (F.sectorMat v), F.sectorMat_range, Matrix.mul_assoc, ← hsec', ← Matrix.mul_assoc,
      sectorMat_adjoint_mul_sortProjection]
  rw [tupSlotPoint_eq_sector, tupSlotPoint_eq_sector, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hM, ← Matrix.mulVec_mulVec, hw]

/-- The point of a label at a slot is the point of the fused code at that slot. -/
private alias slotPoint_eq_tup := SymPlGH.Evaluation.Odd.Codes.FrameChain.slotPoint_eq_tupSlotPoint

/-- The points of the fused code at one slot sum to the unit. -/
private theorem sum_tup_point {N : ℕ} (s : Fin N → Bool) (k : Fin N) :
    ∑ t : F.Pt, tupSlotPoint F s k t = F.frameUnit s := by
  funext x
  simp [Finset.sum_apply, tupSlotPoint, CodeFamily.frameUnit]

/-- An algebra map of the frames carries frame products to frame products. -/
private theorem mulVec_frameProd_hom {N N' : ℕ} {s : Fin N → Bool} {s' : Fin N' → Bool}
    (A : Matrix (F.Tup s) (F.Tup s') ℂ) (h : A * F.frameMul s' = F.frameMul s * (A ⊗ₖ A)) (v w : F.Tup s' → ℂ) :
    A *ᵥ F.frameProd s' v w = F.frameProd s (A *ᵥ v) (A *ᵥ w) := by
  have hk : (A ⊗ₖ A) *ᵥ (fun q : F.Tup s' × F.Tup s' => v q.1 * w q.2) =
      fun q => (A *ᵥ v) q.1 * (A *ᵥ w) q.2 := by
    funext q
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [F.frameProd_eq_mulVec, F.frameProd_eq_mulVec, Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, hk]

/-- **Two algebra maps of the frames agreeing on the points at single slots are equal**: the slot points generate the
frame. -/
theorem frameHom_eq_of_points {N N' : ℕ} {s : Fin (N + 1) → Bool} {s' : Fin N' → Bool}
    (A B : Matrix (F.Tup s') (F.Tup s) ℂ) (hA : A * F.frameMul s = F.frameMul s' * (A ⊗ₖ A))
    (hB : B * F.frameMul s = F.frameMul s' * (B ⊗ₖ B))
    (hgen : ∀ (k : Fin (N + 1)) (t : F.Pt), A *ᵥ tupSlotPoint F s k t = B *ᵥ tupSlotPoint F s k t) : A = B := by
  have key : ∀ x : F.Tup s → ℂ, A *ᵥ x = B *ᵥ x := by
    intro x
    refine Codes.frame_induction F s (fun x => A *ᵥ x = B *ᵥ x) ?_ ?_ ?_ ?_ ?_ x
    · intro k a
      rw [slotPoint_eq_tup]
      exact hgen k _
    · rw [← sum_tup_point F s 0, Matrix.mulVec_sum, Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun t _ => hgen 0 t
    · intro x y hx hy
      rw [Matrix.mulVec_add, Matrix.mulVec_add, hx, hy]
    · intro c x hx
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hx]
    · intro x y hx hy
      rw [mulVec_frameProd_hom F A hA, mulVec_frameProd_hom F B hB, hx, hy]
  ext i j
  have e := congrFun (key (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using e

/-- **Two products of exchanges and COPYs carrying every wire point to the same wire point agree on the sectors.** -/
theorem sectorConj_eq_of_wirePoints {a b : ℕ} {w : Fin (a + 1) → Bool} {v : Fin (b + 1) → Bool}
    {M M' : Matrix (Fin (b + 1) → F.Pt) (Fin (a + 1) → F.Pt) ℂ} (h : F.ExchangeCopy w v M)
    (h' : F.ExchangeCopy w v M')
    (hpt : ∀ (k : Fin (b + 1)) (t : F.Pt), ∃ k' : Fin (a + 1),
      Mᴴ *ᵥ wirePoint k t = wirePoint k' t ∧ M'ᴴ *ᵥ wirePoint k t = wirePoint k' t) :
    (F.sectorMat v)ᴴ * M * F.sectorMat w = (F.sectorMat v)ᴴ * M' * F.sectorMat w := by
  have hAB := frameHom_eq_of_points F ((F.sectorMat v)ᴴ * M * F.sectorMat w)ᴴ
    ((F.sectorMat v)ᴴ * M' * F.sectorMat w)ᴴ h.sectorConj_adjoint_mul_frameMul h'.sectorConj_adjoint_mul_frameMul
    (fun k t => by
      obtain ⟨k', e, e'⟩ := hpt k t
      rw [sectorConj_adjoint_mulVec_tupSlotPoint F h k k' t e, sectorConj_adjoint_mulVec_tupSlotPoint F h' k k' t e'])
  have e := congrArg conjTranspose hAB
  rwa [conjTranspose_conjTranspose, conjTranspose_conjTranspose] at e

end Points

/-! ### Two pairs merged in the other order -/

/-- **The exchange of the wires of the two pairs** of the frame with two pairs. -/
def pairBlockSwap (n : ℕ) : Equiv.Perm (Fin (n + 2 * 2 + 2)) :=
  Equiv.swap ⟨n + 2, by omega⟩ ⟨n + 4, by omega⟩ * Equiv.swap ⟨n + 3, by omega⟩ ⟨n + 5, by omega⟩

/-- The inverse of the pair block swap, explicitly. -/
theorem pairBlockSwap_inv_val (n : ℕ) (k : Fin (n + 2 * 2 + 2)) :
    ((pairBlockSwap n)⁻¹ k).val = if k.val = n + 2 then n + 4 else if k.val = n + 4 then n + 2 else
      if k.val = n + 3 then n + 5 else if k.val = n + 5 then n + 3 else k.val := by
  have e : (pairBlockSwap n)⁻¹ k =
      Equiv.swap ⟨n + 3, by omega⟩ ⟨n + 5, by omega⟩ (Equiv.swap ⟨n + 2, by omega⟩ ⟨n + 4, by omega⟩ k) := by
    simp only [pairBlockSwap, _root_.mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply]
  rw [e]
  by_cases h2 : k.val = n + 2
  · rw [show k = ⟨n + 2, by omega⟩ from Fin.ext h2, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    simp
  by_cases h4 : k.val = n + 4
  · rw [show k = ⟨n + 4, by omega⟩ from Fin.ext h4, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    simp
  by_cases h3 : k.val = n + 3
  · have i1 : Equiv.swap (⟨n + 2, by omega⟩ : Fin (n + 2 * 2 + 2)) ⟨n + 4, by omega⟩ ⟨n + 3, by omega⟩ =
        ⟨n + 3, by omega⟩ := Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    rw [show k = ⟨n + 3, by omega⟩ from Fin.ext h3, i1, Equiv.swap_apply_left]
    simp
  by_cases h5 : k.val = n + 5
  · have i1 : Equiv.swap (⟨n + 2, by omega⟩ : Fin (n + 2 * 2 + 2)) ⟨n + 4, by omega⟩ ⟨n + 5, by omega⟩ =
        ⟨n + 5, by omega⟩ := Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    rw [show k = ⟨n + 5, by omega⟩ from Fin.ext h5, i1, Equiv.swap_apply_right]
    simp
  have i1 : Equiv.swap (⟨n + 2, by omega⟩ : Fin (n + 2 * 2 + 2)) ⟨n + 4, by omega⟩ k = k :=
    Equiv.swap_apply_of_ne_of_ne (fun h => h2 (congrArg Fin.val h)) (fun h => h4 (congrArg Fin.val h))
  rw [i1, Equiv.swap_apply_of_ne_of_ne (fun h => h3 (congrArg Fin.val h)) (fun h => h5 (congrArg Fin.val h))]
  simp [h2, h3, h4, h5]

section TwoPairs

variable (F : CodeFamily Bool) (O : OuterOpening F)

local notation "RM" => rawPairMerges (n := O.n) F.fR F.fR_square F.fR_braid

/-- **The exchange of the two pairs keeps the sorts of the frame with two pairs.** -/
theorem adjoinedSort_two_pairBlockSwap :
    adjoinedSort F O 2 = fun i => adjoinedSort F O 2 ((pairBlockSwap O.n)⁻¹ i) := by
  funext i
  have hv := pairBlockSwap_inv_val O.n i
  have hi := i.isLt
  rw [adjoinedSort_apply, adjoinedSort_apply]
  by_cases h : i.val < O.n + 2
  · have e : (pairBlockSwap O.n)⁻¹ i = i := Fin.ext (by rw [hv]; split_ifs <;> omega)
    rw [e]
  · have h' : ¬ ((pairBlockSwap O.n)⁻¹ i).val < O.n + 2 := by rw [hv]; split_ifs <;> omega
    rw [dite_eq_right h, dite_eq_right h', decide_eq_decide, hv]
    split_ifs <;> constructor <;> intro hh <;> omega

/-- The slot carried by the adjoints of the raw merges of two pairs at `c` from a wire. -/
def twoPairsTarget (c : Fin 2 → PositionPair F O) (k : Fin (O.n + 2 * 2 + 2)) : Fin (O.n + 2) :=
  if h : k.val < O.n + 2 then ⟨k.val, h⟩ else if k.val = O.n + 2 then (pairSlots F O (c 0)).1 else
    if k.val = O.n + 3 then (pairSlots F O (c 0)).2 else if k.val = O.n + 4 then (pairSlots F O (c 1)).1 else
      (pairSlots F O (c 1)).2

/-- **The adjoints of the raw merges of two pairs carry each wire point to the point of its slot.** -/
theorem rawPairMerges_two_points (c : Fin 2 → PositionPair F O) (k : Fin (O.n + 2 * 2 + 2)) (t : F.Pt) :
    (RM 2 (fun j => pairSlots F O (c j)))ᴴ *ᵥ wirePoint k t = wirePoint (twoPairsTarget F O c k) t := by
  have hk := k.isLt
  have hf := rawPairMerges_adjoint_mulVec_first F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_flip 1
    (fun j => pairSlots F O (c j)) t
  have hs := rawPairMerges_two_adjoint_mulVec_second F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_flip
    (fun j => pairSlots F O (c j)) t
  unfold twoPairsTarget
  by_cases h : k.val < O.n + 2
  · rw [dite_eq_left h]
    exact rawPairMerges_adjoint_mulVec_wirePoint F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_flip 2
      (fun j => pairSlots F O (c j)) k.val h t
  · rw [dite_eq_right h]
    rcases (by omega : k.val = O.n + 2 ∨ k.val = O.n + 3 ∨ k.val = O.n + 4 ∨ k.val = O.n + 5) with h2 | h2 | h2 | h2
    · rw [show k = ⟨O.n + 2, by omega⟩ from Fin.ext h2]
      rw [ite_eq_left rfl]
      exact hf.1
    · rw [show k = ⟨O.n + 3, by omega⟩ from Fin.ext h2]
      rw [ite_eq_right (by simp), ite_eq_left rfl]
      exact hf.2
    · rw [show k = ⟨O.n + 4, by omega⟩ from Fin.ext h2]
      rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_left rfl]
      exact hs.1
    · rw [show k = ⟨O.n + 5, by omega⟩ from Fin.ext h2]
      rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_right (by simp)]
      exact hs.2

/-- The exchange of the pairs moves the targets of the merges in the other order. -/
theorem twoPairsTarget_swap (c : Fin 2 → PositionPair F O) (k : Fin (O.n + 2 * 2 + 2)) :
    twoPairsTarget F O ![c 1, c 0] ((pairBlockSwap O.n)⁻¹ k) = twoPairsTarget F O c k := by
  have hv := pairBlockSwap_inv_val O.n k
  have hk := k.isLt
  unfold twoPairsTarget
  by_cases h : k.val < O.n + 2
  · have e : ((pairBlockSwap O.n)⁻¹ k).val = k.val := by rw [hv]; split_ifs <;> omega
    rw [dite_eq_left h, dite_eq_left (by omega)]
    exact Fin.ext e
  · have h' : ¬ ((pairBlockSwap O.n)⁻¹ k).val < O.n + 2 := by rw [hv]; split_ifs <;> omega
    rw [dite_eq_right h, dite_eq_right h']
    rcases (by omega : k.val = O.n + 2 ∨ k.val = O.n + 3 ∨ k.val = O.n + 4 ∨ k.val = O.n + 5) with h2 | h2 | h2 | h2
    · have e : ((pairBlockSwap O.n)⁻¹ k).val = O.n + 4 := by rw [hv, ite_eq_left h2]
      rw [e]
      simp [h2]
    · have e : ((pairBlockSwap O.n)⁻¹ k).val = O.n + 5 := by
        rw [hv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
      rw [e]
      simp [h2]
    · have e : ((pairBlockSwap O.n)⁻¹ k).val = O.n + 2 := by rw [hv, ite_eq_right (by omega), ite_eq_left h2]
      rw [e]
      simp [h2]
    · have e : ((pairBlockSwap O.n)⁻¹ k).val = O.n + 3 := by
        rw [hv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
      rw [e]
      simp [h2]

/-- **The exchange of the pairs after the raw merges is a product of exchanges and COPYs.** -/
theorem pairBlockSwap_merges_exchangeCopy (c : Fin 2 → PositionPair F O) :
    F.ExchangeCopy O.sort (adjoinedSort F O 2)
      (F.fρ (O.n + 2 * 2) (pairBlockSwap O.n) * RM 2 (fun j => pairSlots F O (c j))) :=
  CodeFamily.ExchangeCopy.comp (rawPairMerges_exchangeCopy F O 2 c)
    (CodeFamily.ExchangeCopy.exchange (pairBlockSwap O.n) (adjoinedSort F O 2) (adjoinedSort F O 2)
      (adjoinedSort_two_pairBlockSwap F O))

/-- **The adjoint of the exchange of the pairs after the raw merges at `c 1, c 0` carries each wire point to the
point of the slot of the raw merges at `c`.** -/
theorem pairBlockSwap_merges_points (c : Fin 2 → PositionPair F O) (k : Fin (O.n + 2 * 2 + 2)) (t : F.Pt) :
    (F.fρ (O.n + 2 * 2) (pairBlockSwap O.n) * RM 2 (fun j => pairSlots F O (![c 1, c 0] j)))ᴴ *ᵥ wirePoint k t =
      wirePoint (twoPairsTarget F O c k) t := by
  rw [conjTranspose_mul, ← Matrix.mulVec_mulVec, physicalExchangeRepresentation_conjTranspose _ _ _ F.fR_adjoint,
    physicalExchangeRepresentation_mulVec_wirePoint _ _ _ F.fR_flip, rawPairMerges_two_points, twoPairsTarget_swap]

/-- **The raw merges of two pairs at `c` are the exchange of the two pairs after the raw merges at `c 1, c 0`**
(Lemma 15.17: the merges are made one pair at a time, in either order). -/
theorem rawAdjoinedMergeOn_two_swap (c : Fin 2 → PositionPair F O) :
    rawAdjoinedMergeOn F O 2 c = ((F.sectorMat (adjoinedSort F O 2))ᴴ * F.fρ (O.n + 2 * 2) (pairBlockSwap O.n) *
      F.sectorMat (adjoinedSort F O 2)) * rawAdjoinedMergeOn F O 2 ![c 1, c 0] := by
  have h := sectorConj_eq_of_wirePoints F (rawPairMerges_exchangeCopy F O 2 c)
    (pairBlockSwap_merges_exchangeCopy F O ![c 1, c 0])
    (fun k t => ⟨twoPairsTarget F O c k, rawPairMerges_two_points F O c k t, pairBlockSwap_merges_points F O c k t⟩)
  unfold rawAdjoinedMergeOn
  rw [h]
  exact F.sectorConj_comp O.sort (adjoinedSort F O 2) (adjoinedSort F O 2) _ _
    (rawPairMerges_exchangeCopy F O 2 ![c 1, c 0]).sector

/-- **The merges of two pairs at `c` in the coordinates are the compressed exchange of the two pairs after the merges
at `c 1, c 0`.** -/
theorem mergeCoordOn_two_swap (c : Fin 2 → PositionPair F O) :
    mergeCoordOn F O 2 c = ((fusedAdjoinedIota F O 2)ᴴ * F.fρ (O.n + 2 * 2) (pairBlockSwap O.n) *
      fusedAdjoinedIota F O 2) * mergeCoordOn F O 2 ![c 1, c 0] := by
  have h1 : ∀ c' : Fin 2 → PositionPair F O, mergeCoordOn F O 2 c' =
      (adjoinedIotaOn F O 2)ᴴ * (rawAdjoinedMergeOn F O 2 c' * O.res.ι) := by
    intro c'
    rw [mergeCoordOn, Matrix.mul_assoc, adjoinedMergeOn_mul_iota]
  have h2 : rawAdjoinedMergeOn F O 2 ![c 1, c 0] * O.res.ι = adjoinedIotaOn F O 2 * (adjoinedIotaOn F O 2)ᴴ *
      (rawAdjoinedMergeOn F O 2 ![c 1, c 0] * O.res.ι) := by
    rw [← Matrix.mul_assoc, rawAdjoinedMergeOn_regular, Matrix.mul_assoc, Matrix.mul_assoc, O.res.iso,
      Matrix.mul_one]
  rw [h1 c, h1, rawAdjoinedMergeOn_two_swap F O c, Matrix.mul_assoc _ (rawAdjoinedMergeOn F O 2 _)]
  conv_lhs => rw [h2]
  unfold fusedAdjoinedIota
  simp only [conjTranspose_mul, Matrix.mul_assoc]

end TwoPairs

end SymPlGH.Evaluation.Odd
