module

public import SymPlGH.Evaluation.Frames.RegularProjection
public import SymPlGH.Evaluation.Odd.Structure.OpenedReader
public import SymPlGH.Core.Physical.PhysicalRegularSlotBasisProducts
public import SymPlGH.Core.Physical.PhysicalRegularPointIdempotents
public import SymPlGH.Core.Physical.PhysicalRegularSlotBasisUnit
public import SymPlGH.Core.Physical.PhysicalRegularFrobenius
public import SymPlGH.Core.OneWireCopyPointBasis
public import SymPlGH.Core.Matrix.MatrixColumnTensor

/-!
# The slot images of a code in its regular algebra (Lemma 13.19, opened points; Lemma 13.19)

See Lemma 13.19: each coordinate embedding `γ_i : D_s → K` taking a
function to its value at slot `i` intertwines the passages, and if a physical point is carried by the
point flips, its coordinate images are central, with distinct-slot relations as in Lemma 13.19.

For one code `s` of a `CodeFamily` with `n + 2` points, at full width (`n + 2` slots, the regular
lists being bijections), the regular algebra is the physical regular product
(`physicalRegularProduct`) on the range of the regular projection, and the slot images of the basis
vectors of the code are the slot points. They form a `PointedSlots` datum
(`CodeFamily.regularSlots`): each slot map is a unital algebra map, and the images of a point at
different slots are orthogonal and sum to the unit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

namespace CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

/-- The regular product of the code `s` on `n + 2` slots. -/
def regularMul : Matrix (Fin (n + 2) → F.X s) ((Fin (n + 2) → F.X s) × (Fin (n + 2) → F.X s)) ℂ :=
  physicalRegularProduct (n := n) (F.selfPorts s) (F.selfPorts_square s) (F.selfPorts_braid s)
    (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)

/-- The regular unit of the code `s` on `n + 2` slots. -/
def regularUnit : (Fin (n + 2) → F.X s) → ℂ := fun k =>
  physicalRegularProductUnit (n := n) (F.selfPorts s) (F.selfPorts_square s) (F.selfPorts_braid s)
    (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s) k ()

/-- The image of the basis vector `e_x` of the code at slot `i`. -/
def slotImage (i : Fin (n + 2)) (x : F.X s) : Matrix (Fin (n + 2) → F.X s) Unit ℂ :=
  physicalRegularSlotPoint (n := n) (F.selfPorts s) (F.selfPorts_square s) (F.selfPorts_braid s)
    (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)
    (oneWireBasisPoint (fun _ => x)) i

/-- The slot images of points at one slot are orthogonal idempotents for the regular
    multiplication. -/
theorem regularMul_slotImage (i : Fin (n + 2)) (x x' : F.X s) :
    F.regularMul s n * columnTensor (F.slotImage s n i x) (F.slotImage s n i x') =
      if x = x' then F.slotImage s n i x else 0 := by
  have prod := physicalRegularSlotPoint_basisReads_product (n := n) (F.selfPorts s)
    (F.selfPorts_square s) (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s)
    (F.selfPorts_natural s) (F.selfPorts_flip s) i (fun _ => x') (fun _ => x)
  have laws := physicalRegularProduct_specialDaggerFrobenius (n := n) (F.selfPorts s)
    (F.selfPorts_square s) (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s)
    (F.selfPorts_natural s) (F.selfPorts_flip s)
  have supp := fun (d : Fin 1 → F.X s) => physicalRegularSlotPoint_supported (n := n) (F.selfPorts s)
    (F.selfPorts_square s) (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s)
    (F.selfPorts_natural s) (oneWireBasisPoint d) i
  set η := physicalRegularProductUnit (n := n) (F.selfPorts s) (F.selfPorts_square s)
    (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)
  -- right multiplication by a slot image sends the unit to it
  have onUnit : ∀ d : Fin 1 → F.X s, F.regularMul s n * insertRightUnit
      (physicalRegularSlotPoint (n := n) (F.selfPorts s) (F.selfPorts_square s) (F.selfPorts_braid s)
        (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s) (oneWireBasisPoint d) i) * η =
      physicalRegularSlotPoint (n := n) (F.selfPorts s) (F.selfPorts_square s) (F.selfPorts_braid s)
        (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s) (oneWireBasisPoint d) i := by
    intro d
    rw [Matrix.mul_assoc, insertRightUnit_mul_column, ← insertLeftUnit_mul_column, ← Matrix.mul_assoc]
    change physicalRegularProduct _ _ _ _ _ _ * insertLeftUnit η * _ = _
    rw [laws.leftUnit, supp d]
  set A : (Fin 1 → F.X s) → Matrix (Fin (n + 2) → F.X s) (Fin (n + 2) → F.X s) ℂ := fun d =>
    physicalRegularProduct (n := n) (F.selfPorts s) (F.selfPorts_square s) (F.selfPorts_braid s)
      (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s) * insertRightUnit
        (physicalRegularSlotPoint (n := n) (F.selfPorts s) (F.selfPorts_square s) (F.selfPorts_braid s)
          (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s) (oneWireBasisPoint d) i)
    with hA
  have onA : ∀ d, A d * η = physicalRegularSlotPoint (n := n) (F.selfPorts s) (F.selfPorts_square s)
      (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)
      (oneWireBasisPoint d) i := fun d => by simpa only [hA, regularMul] using onUnit d
  calc F.regularMul s n * columnTensor (F.slotImage s n i x) (F.slotImage s n i x')
      = A (fun _ => x') * (A (fun _ => x) * η) := by
        rw [onA, hA, Matrix.mul_assoc, insertRightUnit_mul_column]; rfl
    _ = (A (fun _ => x') * A (fun _ => x)) * η := (Matrix.mul_assoc _ _ _).symm
    _ = _ := by
        rw [prod]
        by_cases hx : x = x'
        · subst hx; simp only [↓reduceIte]; rw [onA]; rfl
        · have hne : (fun _ : Fin 1 => x') ≠ (fun _ => x) := fun e => hx (congrFun e 0).symm
          simp only [hne, hx, ↓reduceIte, Matrix.zero_mul]

/-- At each slot the slot images of all points sum to the regular unit. -/
theorem sum_slotImage (i : Fin (n + 2)) :
    ∑ x, F.slotImage s n i x =
      physicalRegularProductUnit (n := n) (F.selfPorts s) (F.selfPorts_square s) (F.selfPorts_braid s)
        (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s) := by
  have points : (∑ x : F.X s, oneWireBasisPoint (fun _ : Fin 1 => x)) =
      physicalCableUnit (C := F.X s) 1 := by
    rw [← oneWireBasisPoint_sum]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (F.X s)).symm _ _ (fun x => by congr 1)
  simp only [slotImage, physicalRegularSlotPoint]
  rw [← Matrix.mul_sum, points]
  exact physicalRegularSlotMap_unit (n := n) (F.selfPorts s) (F.selfPorts_square s)
    (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)
    (F.selfPorts_flip s) i

/-- The Kronecker product of two columns, reindexed, is their column tensor. -/
theorem kronecker_column_eq_columnTensor {I J : Type} (a : Matrix I Unit ℂ) (b : Matrix J Unit ℂ) :
    (a ⊗ₖ b).submatrix id (fun _ => ((), ())) = columnTensor a b := by
  ext ⟨i, j⟩ u; rfl

/-- When the code has exactly `n + 2` points, the images of one point at distinct slots multiply to
    zero, and at one slot it is idempotent. -/
theorem regularMul_slotImage_point (full : Fintype.card (F.X s) = n + 2) (p : F.X s)
    (i j : Fin (n + 2)) :
    F.regularMul s n * columnTensor (F.slotImage s n i p) (F.slotImage s n j p) =
      if i = j then F.slotImage s n i p else 0 := by
  have h := physicalRegularSlotPoint_product (n := n) (F.selfPorts s) (F.selfPorts_square s)
    (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)
    (F.selfPorts_flip s) full (oneWireBasisPoint (fun _ => p))
    (oneWireBasisPoint_copyPoint _) i j
  rw [kronecker_column_eq_columnTensor] at h
  exact h

/-- When the code has exactly `n + 2` points, the slot images of one point summed over all slots
    give the regular unit. -/
theorem sum_slotImage_point (full : Fintype.card (F.X s) = n + 2) (p : F.X s) :
    ∑ i, F.slotImage s n i p =
      physicalRegularProductUnit (n := n) (F.selfPorts s) (F.selfPorts_square s) (F.selfPorts_braid s)
        (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s) :=
  physicalRegularSlotPoint_sum (n := n) (F.selfPorts s) (F.selfPorts_square s)
    (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)
    (F.selfPorts_flip s) full (oneWireBasisPoint (fun _ => p)) (oneWireBasisPoint_copyPoint _)

/-- **The slot images of a pointed code in its regular algebra** (Lemma 13.19 opened points,
Lemma 13.19): at full width, the slot maps are unital algebra maps, and the images of the point at
different slots are orthogonal and sum to the unit. -/
def regularSlots (full : Fintype.card (F.X s) = n + 2) (p : F.X s) :
    PointedSlots (F.regularMul s n) (F.regularUnit s n) where
  X := F.X s
  slots := n + 2
  γ i := Matrix.of fun a x => F.slotImage s n i x a ()
  point := p
  mul i x x' k := by
    simp only [Matrix.of_apply]
    rw [show (∑ a, ∑ b, F.regularMul s n k (a, b) * F.slotImage s n i x a () *
        F.slotImage s n i x' b ()) =
        (F.regularMul s n * columnTensor (F.slotImage s n i x) (F.slotImage s n i x')) k () by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, columnTensor_apply, mul_assoc],
      F.regularMul_slotImage]
    by_cases hx : x = x' <;> simp [hx]
  unit i k := by
    have := congrFun (congrFun (F.sum_slotImage s n i) k) ()
    simpa [Matrix.sum_apply, regularUnit] using this
  orth i j k hij := by
    simp only [Matrix.of_apply]
    rw [show (∑ a, ∑ b, F.regularMul s n k (a, b) * F.slotImage s n i p a () *
        F.slotImage s n j p b ()) =
        (F.regularMul s n * columnTensor (F.slotImage s n i p) (F.slotImage s n j p)) k () by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, columnTensor_apply, mul_assoc],
      F.regularMul_slotImage_point s n full p i j]
    simp [hij]
  sum k := by
    have := congrFun (congrFun (F.sum_slotImage_point s n full p) k) ()
    simpa [Matrix.sum_apply, regularUnit] using this

end CodeFamily

end SymPlGH.Evaluation.Frames
