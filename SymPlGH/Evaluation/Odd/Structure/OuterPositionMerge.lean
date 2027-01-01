module

public import SymPlGH.Evaluation.Odd.Structure.OuterStepMerges
public import SymPlGH.Evaluation.Odd.Structure.OuterMergeZero
public import SymPlGH.Evaluation.Odd.Structure.ShoreSide
public import SymPlGH.Evaluation.Odd.Fine.OpenedPosition

/-!
# The position of a point pair is the merged projection on the pair (Lemmas 15.16, 15.17 and 13.19)

Lemma 15.16 (the point projections `z_c = z^L_l z^R_r`), Lemma 15.17 (the merge of one pair with the old slots of
a position pair), Lemma 13.19 (opened points).

For a code family `F` on two sorts with an outer opening `O`, a position pair `c` and the merge
`m_c = mergeCoordOn O 1 (fun _ => c)` of one pair with the old slots of `c`:

* `mergeCoordOn_one_apply`: the merge of one pair is the step merge `stepOne c`;
* `stepOne_adjoint_slotImages`: the adjoint of the step merge read at a pair of points `g` is the right multiplication
  by the image of `g.2` at the slot of sort `true` after that of `g.1` at the slot of sort `false`;
* `position_eq_rightAction`: a position whose point carries the point flips is the right multiplication by the slot
  image;
* `mergeOne_adjoint_single_mul`: **the product of the positions of the points `π` at the two slots of `c` is the
  projection on the pair point `π` pulled back along the merge**, `z^L z^R = m_cᴴ (1 ⊗ E_π) m_c`, when both points
  carry the point flips (the reference point pair).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable (F : CodeFamily Bool) (O : OuterOpening F)

/-- **The merge of one pair is the step merge.** -/
theorem mergeCoordOn_one_apply (c : PositionPair F O) (a : Fin O.k) (f : Fin 1 → F.X false × F.X true)
    (b : Fin O.k) : mergeCoordOn F O 1 (fun _ => c) (a, f) b = stepOne F O c (a, f 0) b := by
  rw [mergeCoordOn_succ, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [stepCoord_apply_zero, mergeCoordOn_zero_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]

/-- **The adjoint of the step merge read at a pair of points**: the right multiplication by the image of the point of
sort `true` after that of the point of sort `false`. -/
theorem stepOne_adjoint_slotImages (x : PositionPair F O) (t a : Fin O.k) (p : F.X false × F.X true) :
    (stepOne F O x)ᴴ t (a, p) =
      (frobeniusRightAction (F.compMulOf O.sort O.res.ι)
          (F.compSlotImage O.sort O.res ⟨true, p.2⟩ (pairSlots F O x).2) *
        frobeniusRightAction (F.compMulOf O.sort O.res.ι)
          (F.compSlotImage O.sort O.res ⟨false, p.1⟩ (pairSlots F O x).1)) t a := by
  have hs : ∀ (s : Bool) (j : Fin (O.n + 2)) (u : F.X s),
      (compSlotCols O.res s j).submatrix id (fun _ : Unit => u) = F.compSlotImage O.sort O.res ⟨s, u⟩ j := by
    intro s j u
    ext t' w
    exact compSlotCols_apply O.res s j t' u
  rw [← hs, ← hs, stepOne_adjoint_eq_merges]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, kroneckerMap_apply, Equiv.prodAssoc_symm_apply,
    Fintype.sum_prod_type, Matrix.one_apply, frobeniusRightAction_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single a (fun b _ hb => Finset.sum_eq_zero fun c _ => by simp [hb]) (by simp)]
  simp only [ite_true]
  ring

/-- **A position whose point carries the point flips is the right multiplication by its slot image.** -/
theorem position_eq_rightAction {s : Bool} {u : F.X s} (flips : F.PointFlips s u) (i : Fin (O.n + 2)) :
    ((O.position u i : O.res.refAlg) : Matrix (Fin O.k) (Fin O.k) ℂ) =
      frobeniusRightAction (F.compMulOf O.sort O.res.ι) (F.compSlotImage O.sort O.res ⟨s, u⟩ i) := by
  have hc : ∀ a, frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, u⟩ i) *
      frobeniusLeftAction O.mul a =
      frobeniusLeftAction O.mul a * frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, u⟩ i) :=
    fun a => O.position_central flips i _ (frobeniusLeftAction_intertwines O.mul a O.laws.assoc)
  have e := Fine.eq_frobRight_of_comm O.laws _ hc
  rw [Fine.leftAction_unit O.laws] at e
  change frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, u⟩ i) = _
  rw [e]
  ext j k
  rw [frobeniusRightAction_apply]
  rfl

/-- The merge of one pair read through the adjoint of the step merge. -/
theorem mergeCoordOn_one_eq_star (c : PositionPair F O) (a : Fin O.k) (f : Fin 1 → F.X false × F.X true)
    (b : Fin O.k) :
    mergeCoordOn F O 1 (fun _ => c) (a, f) b =
      star ((frobeniusRightAction (F.compMulOf O.sort O.res.ι)
          (F.compSlotImage O.sort O.res ⟨true, (f 0).2⟩ (pairSlots F O c).2) *
        frobeniusRightAction (F.compMulOf O.sort O.res.ι)
          (F.compSlotImage O.sort O.res ⟨false, (f 0).1⟩ (pairSlots F O c).1)) b a) := by
  rw [mergeCoordOn_one_apply, ← stepOne_adjoint_slotImages, Matrix.conjTranspose_apply, star_star]

/-- The merged projection on a pair point is the Gram product of the read blocks. -/
theorem mergeOne_adjoint_single_mul_eq (c : PositionPair F O) (π : Fin 1 → F.X false × F.X true)
    (N : Matrix (Fin O.k) (Fin O.k) ℂ)
    (hN : ∀ a b, mergeCoordOn F O 1 (fun _ => c) (a, π) b = star (N b a)) :
    (mergeCoordOn F O 1 (fun _ => c))ᴴ * ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ Matrix.single π π (1 : ℂ)) *
        mergeCoordOn F O 1 (fun _ => c) = N * Nᴴ := by
  ext t t₀
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.single_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, ite_and,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single π (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp only [eq_self_iff_true, ite_true, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ]
  rw [hN, hN, star_star]

/-- **The product of the positions of the reference point pair at the two slots of `c` is the projection on the pair
point pulled back along the merge** (Lemmas 15.16 and 15.17): `z^L z^R = m_cᴴ (1 ⊗ E_π) m_c`. -/
theorem mergeOne_adjoint_single_mul (c : PositionPair F O) (π : Fin 1 → F.X false × F.X true)
    (flipsL : F.PointFlips false (π 0).1) (flipsR : F.PointFlips true (π 0).2) :
    (mergeCoordOn F O 1 (fun _ => c))ᴴ * ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ Matrix.single π π (1 : ℂ)) *
        mergeCoordOn F O 1 (fun _ => c) =
      ((O.position (π 0).1 (F.slotAt O.sort false c.1) : O.res.refAlg) : Matrix (Fin O.k) (Fin O.k) ℂ) *
        ((O.position (π 0).2 (F.slotAt O.sort true c.2) : O.res.refAlg) : Matrix (Fin O.k) (Fin O.k) ℂ) := by
  set PL := ((O.position (π 0).1 (F.slotAt O.sort false c.1) : O.res.refAlg) : Matrix (Fin O.k) (Fin O.k) ℂ)
    with hPL
  set PR := ((O.position (π 0).2 (F.slotAt O.sort true c.2) : O.res.refAlg) : Matrix (Fin O.k) (Fin O.k) ℂ)
    with hPR
  have eL : frobeniusRightAction (F.compMulOf O.sort O.res.ι)
      (F.compSlotImage O.sort O.res ⟨false, (π 0).1⟩ (pairSlots F O c).1) = PL :=
    (position_eq_rightAction F O flipsL _).symm
  have eR : frobeniusRightAction (F.compMulOf O.sort O.res.ι)
      (F.compSlotImage O.sort O.res ⟨true, (π 0).2⟩ (pairSlots F O c).2) = PR :=
    (position_eq_rightAction F O flipsR _).symm
  have hN : ∀ a b, mergeCoordOn F O 1 (fun _ => c) (a, π) b = star ((PR * PL) b a) := by
    intro a b
    rw [mergeCoordOn_one_eq_star, eL, eR]
  rw [mergeOne_adjoint_single_mul_eq F O c π (PR * PL) hN, Matrix.conjTranspose_mul, hPL, hPR,
    O.position_herm flipsL, O.position_herm flipsR, ← hPL, ← hPR]
  have iL : PL * PL = PL := by
    have h := O.position_mul ⟨false, (π 0).1⟩ (F.slotAt O.sort false c.1) (F.slotAt O.sort false c.1)
    simp only [eq_self_iff_true, ite_true] at h
    exact h
  have iR : PR * PR = PR := by
    have h := O.position_mul ⟨true, (π 0).2⟩ (F.slotAt O.sort true c.2) (F.slotAt O.sort true c.2)
    simp only [eq_self_iff_true, ite_true] at h
    exact h
  have cm : PL * PR = PR * PL := O.position_central flipsL _ PR (O.position (π 0).2 _).2
  calc PR * PL * (PL * PR) = PR * (PL * PL) * PR := by simp only [Matrix.mul_assoc]
    _ = PL * PR := by rw [iL, ← cm, Matrix.mul_assoc, iR]

end SymPlGH.Evaluation.Odd
