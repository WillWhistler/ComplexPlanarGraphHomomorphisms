module

public import SymPlGH.Evaluation.Frames.BlockOpening
public import SymPlGH.Evaluation.Frames.SlotPointed
public import SymPlGH.Evaluation.Frames.SlotResolutionExists
public import SymPlGH.Core.Physical.PhysicalRegularPointReadout

/-!
# The slot readers of a slot resolution

See Lemma 13.19 (the
regular range), Lemma 13.19 (the images of a point at distinct slots are orthogonal).

On a slot resolution `R` of a full code family, the merge of a code line carrying the point `x` of the
code `s` into the slot `j` of the sort `s`, read in the regular coordinates `ι`, is the right
multiplication `R.slotRight ⟨s, x⟩ j` by the compressed image of the point at the slot. These
are slot readers (`SlotResolution.slotReaders`), vanishing at a slot of another sort
(`slotRight_eq_zero`):

* `slotRight_herm`: each is self-adjoint. It is the compression of the right multiplication by the
  fused slot point, which is the physical readout of the point after the slot copy, a Hermitian
  operator (`physicalRegularSlotPoint_rightRead`, `physicalRegularSlotPoint_read_hermitian`);
* `slotRight_mul_slotRight`: right multiplications compose to the right multiplication by the
  product, in reverse order (associativity of the compressed product);
* the images of one point at two slots multiply to `[i = j]` times the image
  (`SlotResolution.compSlotImage_mul_point`), those of two points at one slot to `[c = c']` times the
  image (`SlotResolution.compSlotImage_mul_slot`); the images of all points at one slot sum to the unit
  (`sum_compSlotImage`), and so do the images of one point at all slots
  (`SlotResolution.sum_compSlotImage_point`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition
open scoped BigOperators Kronecker

/-- **Right multiplications compose in reverse order** for an associative product:
`R_u R_v = R_{v u}`. -/
theorem rightMul_mul_rightMul_of_assoc {X : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ)
    (assoc : ∀ i a b c, ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c))
    (u v : Matrix X Unit ℂ) :
    (m * insertRightUnit u) * (m * insertRightUnit v) = m * insertRightUnit (m * columnTensor v u) := by
  ext i b
  rw [Matrix.mul_apply, mul_insertRightUnit_apply]
  simp only [mul_insertRightUnit_apply]
  simp only [Matrix.mul_apply, columnTensor_apply, Fintype.sum_prod_type]
  have key : ∀ c d, ∑ t, m i (t, c) * m t (b, d) = ∑ t, m i (b, t) * m t (d, c) := fun c d => assoc i b d c
  calc ∑ t, (∑ c, m i (t, c) * u c ()) * (∑ d, m t (b, d) * v d ())
      = ∑ t, ∑ c, ∑ d, u c () * v d () * (m i (t, c) * m t (b, d)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    _ = ∑ c, ∑ d, ∑ t, u c () * v d () * (m i (t, c) * m t (b, d)) := by
        conv_lhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ d, u c () * v d () * ∑ t, m i (b, t) * m t (d, c) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.mul_sum, key]
    _ = ∑ c, ∑ d, ∑ t, m i (b, t) * (m t (d, c) * (v d () * u c ())) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ t, ∑ d, ∑ c, m i (b, t) * (m t (d, c) * (v d () * u c ())) := by
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => enter [2, d]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = ∑ t, m i (b, t) * ∑ d, ∑ c, m t (d, c) * (v d () * u c ()) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [Finset.mul_sum]

/-- A Hermitian operator compressed by `B C` stays Hermitian. -/
theorem herm_sandwich {α β γ : Type} [Fintype α] [Fintype β] (A : Matrix α α ℂ) (B : Matrix α β ℂ)
    (C : Matrix β γ ℂ) (h : Aᴴ = A) : (Cᴴ * Bᴴ * A * B * C)ᴴ = Cᴴ * Bᴴ * A * B * C := by
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, h, Matrix.mul_assoc]

/-- Right multiplication is additive in the multiplier. -/
theorem rightMul_sum {X ι' : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ) (s : Finset ι')
    (u : ι' → Matrix X Unit ℂ) :
    ∑ a ∈ s, m * insertRightUnit (u a) = m * insertRightUnit (∑ a ∈ s, u a) := by
  ext i b
  simp only [Matrix.sum_apply, mul_insertRightUnit_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

namespace SlotResolution

/-- **The merge of a point into a slot**, read on the regular range: the right multiplication by the
compressed image of the point at the slot. -/
def slotRight (c : F.Pt) (i : Fin (n + 2)) : Matrix (Fin k) (Fin k) ℂ :=
  F.compMulOf sort R.ι * insertRightUnit (F.compSlotImage sort R c i)

/-- **The merge of a point into a slot is self-adjoint** (Lemma 13.19: the merges intertwine the
dagger). -/
theorem slotRight_herm (c : F.Pt) (i : Fin (n + 2)) : (R.slotRight c i)ᴴ = R.slotRight c i := by
  unfold slotRight compSlotImage
  rw [R.compMulOf_insertRightUnit (F.fusedSlotPoint_supported c i)]
  rw [← physicalRegularSlotPoint_rightRead F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
    F.fR_natural F.fR_flip (oneWireBasisPoint (fun _ => c)) i]
  have h := physicalRegularSlotPoint_read_hermitian F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
    F.fR_natural (oneWireBasisPoint (fun _ => c)) (oneWireBasisPoint_copyPoint _) i
  exact herm_sandwich _ _ _ h

/-- The merges of two points compose to the merge of their product, in reverse order. -/
theorem slotRight_mul_slotRight (c c' : F.Pt) (i i' : Fin (n + 2)) :
    R.slotRight c i * R.slotRight c' i' =
      F.compMulOf sort R.ι * insertRightUnit
        (F.compMulOf sort R.ι * columnTensor (F.compSlotImage sort R c' i') (F.compSlotImage sort R c i)) :=
  rightMul_mul_rightMul_of_assoc _ R.compMulOf_assoc _ _

/-- The images of all points at one slot sum to the unit. -/
theorem sum_compSlotImage (i : Fin (n + 2)) :
    ∑ c : F.Pt, F.compSlotImage sort R c i = R.unitCol := by
  change _ = Matrix.of fun t (_ : Unit) => (R.ιᴴ *ᵥ F.frameUnit sort) t
  rw [← R.compUnit_col]
  simp only [compSlotImage, ← Matrix.mul_sum]
  congr 2
  exact F.fused.sum_slotImage () n i

/-- The merge of a point into a slot of another sort vanishes. -/
theorem slotRight_eq_zero {c : F.Pt} {i : Fin (n + 2)} (h : c.1 ≠ sort i) : R.slotRight c i = 0 := by
  unfold slotRight
  rw [R.compSlotImage_eq_zero h]
  ext a b
  simp [mul_insertRightUnit_apply]

/-- **The slot readers of a slot resolution** of a full code family (Lemma 13.19): the merge of
a point of any code into any slot of the frame. -/
def slotReaders (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) :
    SlotReaders k F.Pt (Fin (n + 2)) where
  z c i := R.slotRight c i
  herm c i := R.slotRight_herm c i
  mul_point c i j := by
    rw [R.slotRight_mul_slotRight, R.compSlotImage_mul_point (F.card_pt_of_full sort full)]
    by_cases h : i = j
    · subst h
      simp only [ite_true]
      rfl
    · have h' : ¬ j = i := fun e => h e.symm
      simp only [h', h, ite_false]
      ext a b
      simp [mul_insertRightUnit_apply]
  mul_slot c c' i := by
    rw [R.slotRight_mul_slotRight, R.compSlotImage_mul_slot]
    by_cases h : c = c'
    · subst h
      simp only [ite_true]
      rfl
    · have h' : ¬ c' = c := fun e => h e.symm
      simp only [h', h, ite_false]
      ext a b
      simp [mul_insertRightUnit_apply]
  sum i := by
    simp only [slotRight]
    rw [rightMul_sum (F.compMulOf sort R.ι) Finset.univ (fun c => F.compSlotImage sort R c i),
      R.sum_compSlotImage]
    exact R.specialDaggerFrobenius.rightUnit
  sum_slot c := by
    simp only [slotRight]
    rw [rightMul_sum (F.compMulOf sort R.ι) Finset.univ (fun i => F.compSlotImage sort R c i),
      R.sum_compSlotImage_point (F.card_pt_of_full sort full)]
    exact R.specialDaggerFrobenius.rightUnit

end SlotResolution

end SymPlGH.Evaluation.Frames.CodeFamily
