module

public import SymPlGH.Evaluation.Frames.CentralSlots
public import SymPlGH.Evaluation.Frames.FrameCarrier
public import SymPlGH.Even.Record.ActionReaderLine
public import SymPlGH.Core.Physical.PhysicalRegularPointReadout
public import SymPlGH.Core.RegularProductBraidedCommutativity

/-!
# A label wire with a numbering adjoined is a sum of numbered wires

For a code `s` of a family with as many slots as points (`n + 2`), the algebra of numberings is
the range of the regular projection `O` with the regular product `m` (`CodeFamily.regularMul`).
The image of the basis vector `e_x` at slot `i` is `γ_i(e_x)` (`CodeFamily.slotImage`), and the maps
`β_i (η ⊗ v) = η γ_i(v)` (`numberedBeta`) are the products with these images.

* `numberedBeta_mul_adjoint`, `sum_numberedBeta_adjoint_mul`: the `β_i` together form a unitary
  from the algebra of numberings tensor the label wire onto the direct sum of copies of the algebra
  of numberings: `β_i β_j^* = [i = j] O` and `∑_i β_i^* β_i = O ⊗ 1`;
* `numberedBeta_leftAction`: each `β_i` commutes with the left action;
* `numberedBeta₂_exchange`: for two label wires side by side, `β_{ij} (1 ⊗ P) = β_{ji}` with the
  self-passage `P` of the code and `β_{ij} (η ⊗ v ⊗ v') = η γ_i(v) γ_j(v')`.

The two inputs: right multiplication by a slot image is Hermitian
(`physicalRegularSlotPoint_read_hermitian`), and the regular product absorbs the exchange of two
lists, through which the slot images pass as the code passes the frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.NumberedWires

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

local notation "H" => (Fin (n + 2) → F.X s)

/-- The slot images at slot `i`, one column `γ_i(e_x)` for each point `x`. -/
def slotMat (i : Fin (n + 2)) : Matrix H (F.X s) ℂ :=
  Matrix.of fun a x => F.slotImage s n i x a ()

/-- `β_i (η ⊗ v) = η γ_i(v)`. -/
def numberedBeta (i : Fin (n + 2)) : Matrix H (H × F.X s) ℂ :=
  F.regularMul s n * ((1 : Matrix H H ℂ) ⊗ₖ slotMat F s n i)

/-- Right multiplication by the image of `e_x` at slot `i`. -/
def rightImage (x : F.X s) (i : Fin (n + 2)) : Matrix H H ℂ :=
  rightMulM (F.regularMul s n) (fun k => F.slotImage s n i x k ())

theorem numberedBeta_apply (i : Fin (n + 2)) (k η : H) (x : F.X s) :
    numberedBeta F s n i k (η, x) = rightImage F s n x i k η := by
  simp only [numberedBeta, rightImage, slotMat, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, rightMulM, mul_ite, ite_mul, one_mul,
    zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The regular product is associative, in entry form. -/
theorem regularMul_assoc (i a b c : H) :
    ∑ t, F.regularMul s n i (t, c) * F.regularMul s n t (a, b) =
      ∑ t, F.regularMul s n i (a, t) * F.regularMul s n t (b, c) := by
  have h := congrFun (congrFun (physicalRegularProduct_specialDaggerFrobenius (n := n)
    (F.selfPorts s) (F.selfPorts_square s) (F.selfPorts_braid s) (F.selfPorts_adjoint s)
    (F.selfPorts_fix s) (F.selfPorts_natural s) (F.selfPorts_flip s)).assoc i) (a, (b, c))
  simp only [Matrix.mul_apply, multiplyFirstPair, kronecker_apply, Matrix.one_apply, submatrix_apply, id_eq,
    Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [Finset.sum_comm] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact h

theorem rightMulM_eq_insert (m : Matrix H (H × H) ℂ) (w : Matrix H Unit ℂ) :
    rightMulM m (fun k => w k ()) = m * insertRightUnit w := by
  ext k k'
  simp only [rightMulM, Matrix.of_apply, Matrix.mul_apply, insertRightUnit, submatrix_apply, id,
    kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, mul_ite, mul_zero,
    one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Right multiplication by a slot image is Hermitian.** -/
theorem rightImage_hermitian (x : F.X s) (i : Fin (n + 2)) :
    (rightImage F s n x i)ᴴ = rightImage F s n x i := by
  have read := physicalRegularSlotPoint_rightRead (n := n) (F.selfPorts s) (F.selfPorts_square s)
    (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)
    (F.selfPorts_flip s) (oneWireBasisPoint (fun _ => x)) i
  have herm := physicalRegularSlotPoint_read_hermitian (n := n) (F.selfPorts s)
    (F.selfPorts_square s) (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s)
    (F.selfPorts_natural s) (oneWireBasisPoint (fun _ => x)) (oneWireBasisPoint_copyPoint _) i
  rw [read] at herm
  rw [rightImage, rightMulM_eq_insert]
  exact herm

/-- Right multiplications compose in the opposite order: `R_a R_b = R_{b a}`. -/
theorem rightImage_mul (x x' : F.X s) (i j : Fin (n + 2)) :
    rightImage F s n x i * rightImage F s n x' j =
      rightMulM (F.regularMul s n) (fun t => ∑ a, ∑ b, F.regularMul s n t (a, b) *
        F.slotImage s n j x' a () * F.slotImage s n i x b ()) :=
  rightMulM_mul _ (regularMul_assoc F s n) _ _

/-- The unit acts as the regular projection. -/
theorem rightMulM_unit_eq :
    rightMulM (F.regularMul s n) (fun k => physicalRegularProductUnit (n := n) (F.selfPorts s)
      (F.selfPorts_square s) (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s)
      (F.selfPorts_natural s) k ()) = F.regularProjection s n := by
  rw [rightMulM_eq_insert]
  exact (physicalRegularProduct_specialDaggerFrobenius (n := n) (F.selfPorts s)
    (F.selfPorts_square s) (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s)
    (F.selfPorts_natural s) (F.selfPorts_flip s)).rightUnit

/-- Products of the images of one point at two slots. -/
theorem slotImage_point_product (full : Fintype.card (F.X s) = n + 2) (x : F.X s)
    (i j : Fin (n + 2)) (t : H) :
    ∑ a, ∑ b, F.regularMul s n t (a, b) * F.slotImage s n i x a () * F.slotImage s n j x b () =
      if i = j then F.slotImage s n i x t () else 0 := by
  have h := congrFun (congrFun (F.regularMul_slotImage_point s n full x i j) t) ()
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, columnTensor_apply] at h
  rw [show (if i = j then F.slotImage s n i x t () else 0) =
    (if i = j then F.slotImage s n i x else 0) t () by split_ifs <;> rfl, ← h]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Products of the images of two points at one slot. -/
theorem slotImage_slot_product (x x' : F.X s) (i : Fin (n + 2)) (t : H) :
    ∑ a, ∑ b, F.regularMul s n t (a, b) * F.slotImage s n i x a () * F.slotImage s n i x' b () =
      if x = x' then F.slotImage s n i x t () else 0 := by
  have h := congrFun (congrFun (F.regularMul_slotImage s n i x x') t) ()
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, columnTensor_apply] at h
  rw [show (if x = x' then F.slotImage s n i x t () else 0) =
    (if x = x' then F.slotImage s n i x else 0) t () by split_ifs <;> rfl, ← h]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem rightMulM_zero (m : Matrix H (H × H) ℂ) : rightMulM m (fun _ => (0 : ℂ)) = 0 := by
  ext k k'
  simp [rightMulM]

/-- **`β_i β_j^* = [i = j] O`.** -/
theorem numberedBeta_mul_adjoint (full : Fintype.card (F.X s) = n + 2) (i j : Fin (n + 2)) :
    numberedBeta F s n i * (numberedBeta F s n j)ᴴ =
      if i = j then F.regularProjection s n else 0 := by
  have blocks : numberedBeta F s n i * (numberedBeta F s n j)ᴴ =
      ∑ x, rightImage F s n x i * (rightImage F s n x j)ᴴ := by
    ext k k'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      numberedBeta_apply, Matrix.sum_apply]
    rw [Finset.sum_comm]
  rw [blocks]
  simp only [rightImage_hermitian, rightImage_mul, slotImage_point_product F s n full]
  by_cases h : i = j
  · subst h
    simp only [ite_true]
    rw [← rightMulM_sum]
    have sum := F.sum_slotImage s n i
    have e : (∑ x, fun t => F.slotImage s n i x t ()) = fun t =>
        physicalRegularProductUnit (n := n) (F.selfPorts s) (F.selfPorts_square s)
          (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)
          t () := by
      funext t
      rw [← sum]
      simp only [Finset.sum_apply, Matrix.sum_apply]
    rw [e, rightMulM_unit_eq]
  · simp only [h, Ne.symm h, ite_false, rightMulM_zero, Finset.sum_const_zero]

omit [DecidableEq σ] in
/-- A reordering of iterated sums. -/
theorem sum3_rot' {K₁ K₂ K₃ : Type} [Fintype K₁] [Fintype K₂] [Fintype K₃] (f : K₁ → K₂ → K₃ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq σ] in
/-- A reordering of iterated sums. -/
theorem sum3_rot'' {K₁ K₂ K₃ : Type} [Fintype K₁] [Fintype K₂] [Fintype K₃] (f : K₁ → K₂ → K₃ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

omit [DecidableEq σ] in
/-- A reordering of iterated sums. -/
theorem sum3_swap13' {K₁ K₂ K₃ : Type} [Fintype K₁] [Fintype K₂] [Fintype K₃] (f : K₁ → K₂ → K₃ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **`∑_i β_i^* β_i = O ⊗ 1`**: with the previous statement, the `β_i` together form a unitary from
the algebra of numberings tensor the label wire onto the direct sum of copies of the algebra. -/
theorem sum_numberedBeta_adjoint_mul (full : Fintype.card (F.X s) = n + 2) :
    ∑ i, (numberedBeta F s n i)ᴴ * numberedBeta F s n i =
      F.regularProjection s n ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ) := by
  ext ⟨η, x⟩ ⟨η', x'⟩
  have entry : ∀ i, ((numberedBeta F s n i)ᴴ * numberedBeta F s n i) (η, x) (η', x') =
      (rightImage F s n x i * rightImage F s n x' i) η η' := by
    intro i
    conv_rhs => rw [← rightImage_hermitian F s n x i]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, numberedBeta_apply]
  simp only [Matrix.sum_apply, entry, rightImage_mul, slotImage_slot_product, kroneckerMap_apply,
    Matrix.one_apply]
  by_cases h : x = x'
  · subst h
    simp only [ite_true, mul_one]
    rw [← Matrix.sum_apply, ← rightMulM_sum]
    have sum := F.sum_slotImage_point s n full x
    have e : (∑ i, fun t => F.slotImage s n i x t ()) = fun t =>
        physicalRegularProductUnit (n := n) (F.selfPorts s) (F.selfPorts_square s)
          (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)
          t () := by
      funext t
      rw [← sum]
      simp only [Finset.sum_apply, Matrix.sum_apply]
    rw [e, rightMulM_unit_eq]
  · simp only [Ne.symm h, h, ite_false, rightMulM_zero, Matrix.zero_apply, Finset.sum_const_zero,
      mul_zero]

omit [DecidableEq σ] in
/-- Right and left multiplications commute in an associative algebra. -/
theorem rightMulM_leftMulM_of_assoc {G : Type} [Fintype G] (m : Matrix G (G × G) ℂ)
    (assoc : ∀ i a b c, ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c))
    (w z : G → ℂ) : rightMulM m z * leftMulM m w = leftMulM m w * rightMulM m z := by
  ext k η
  simp only [rightMulM, leftMulM, Matrix.mul_apply, Matrix.of_apply]
  calc ∑ j, (∑ s, m k (j, s) * z s) * ∑ a, m j (a, η) * w a
      = ∑ s, ∑ a, z s * w a * ∑ j, m k (j, s) * m j (a, η) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [sum3_swap13']
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ s, ∑ a, z s * w a * ∑ j, m k (a, j) * m j (η, s) := by simp only [assoc]
    _ = ∑ j, (∑ a, m k (a, j) * w a) * ∑ s, m j (η, s) * z s := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [sum3_rot'']
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

/-- Right and left multiplications commute. -/
theorem rightMulM_leftMulM (w z : H → ℂ) :
    rightMulM (F.regularMul s n) z * leftMulM (F.regularMul s n) w =
      leftMulM (F.regularMul s n) w * rightMulM (F.regularMul s n) z :=
  rightMulM_leftMulM_of_assoc _ (regularMul_assoc F s n) w z

/-- **Each `β_i` commutes with the left action** of the algebra of numberings. -/
theorem numberedBeta_leftAction (i : Fin (n + 2)) (w : H → ℂ) :
    numberedBeta F s n i * (leftMulM (F.regularMul s n) w ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) =
      leftMulM (F.regularMul s n) w * numberedBeta F s n i := by
  ext k ⟨η, x⟩
  have h := congrFun (congrFun (rightMulM_leftMulM F s n w (fun t => F.slotImage s n i x t ())) k) η
  simp only [Matrix.mul_apply] at h
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    numberedBeta_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact h

/-- The regular product absorbs the exchange of two lists. -/
theorem regularMul_exchange :
    F.regularMul s n * physicalCableBlockExchange (n := n) (F.selfPorts s) (F.selfPorts_square s)
      (F.selfPorts_braid s) = F.regularMul s n := by
  have fixed : (physicalCableCopy (n := n) (F.selfPorts s) (F.selfPorts_square s)
      (F.selfPorts_braid s))ᴴ * physicalCableBlockExchange (n := n) (F.selfPorts s)
      (F.selfPorts_square s) (F.selfPorts_braid s) =
      (physicalCableCopy (n := n) (F.selfPorts s) (F.selfPorts_square s) (F.selfPorts_braid s))ᴴ := by
    simpa only [Matrix.conjTranspose_mul, physicalCableBlockExchange_adjoint (n := n) (F.selfPorts s)
      (F.selfPorts_square s) (F.selfPorts_braid s) (F.selfPorts_adjoint s)] using
      congrArg Matrix.conjTranspose (physicalCableBlockExchange_copy (n := n) (F.selfPorts s)
        (F.selfPorts_square s) (F.selfPorts_braid s) (F.selfPorts_fix s))
  have hm : F.regularMul s n = (physicalDistinctTupleProjection (n := n) (F.selfPorts s)
      (F.selfPorts_square s) (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s)
      (F.selfPorts_natural s)).val * (physicalCableCopy (n := n) (F.selfPorts s)
      (F.selfPorts_square s) (F.selfPorts_braid s))ᴴ := rfl
  rw [hm, Matrix.mul_assoc, fixed]

/-- The passage of the label wire through the frame moves a slot image across the self-passage. -/
theorem framePass_slotMat (full : Fintype.card (F.X s) = n + 2) (i : Fin (n + 2)) :
    F.framePass s (n + 2) * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ slotMat F s n i) =
      (slotMat F s n i ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * F.cross s s := by
  have hne : Nonempty (F.X s) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨p⟩ := hne
  have line : orderedCablePassage (F.cross s s) (n + 2) *
      (slotMat F s n i ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) =
      ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ slotMat F s n i) * F.cross s s :=
    CodeFamily.opening_slotPassage F s n full p (F.lineCarrier s) i
  have unitC := orderedCablePassage_unitary (F.cross s s) (F.unitary s s).1 (F.unitary s s).2 (n + 2)
  have selfAdj : (F.cross s s)ᴴ = F.cross s s := (F.opposite s s).symm
  unfold CodeFamily.framePass
  calc (orderedCablePassage (F.cross s s) (n + 2))ᴴ *
        ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ slotMat F s n i)
      = (orderedCablePassage (F.cross s s) (n + 2))ᴴ *
          (((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ slotMat F s n i) * F.cross s s) *
          (F.cross s s)ᴴ := by
        symm
        rw [Matrix.mul_assoc, Matrix.mul_assoc, (F.unitary s s).2, Matrix.mul_one]
    _ = ((orderedCablePassage (F.cross s s) (n + 2))ᴴ * orderedCablePassage (F.cross s s) (n + 2)) *
          (slotMat F s n i ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * (F.cross s s)ᴴ := by
        rw [← line]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [unitC.1, Matrix.one_mul, selfAdj]

/-- **The exchange of two lists moves two slot images across the self-passage**:
`T (γ_j ⊗ γ_i) = (γ_i ⊗ γ_j) P`. -/
theorem exchange_slotMat (full : Fintype.card (F.X s) = n + 2) (i j : Fin (n + 2)) :
    physicalCableBlockExchange (n := n) (F.selfPorts s) (F.selfPorts_square s) (F.selfPorts_braid s) *
        (slotMat F s n j ⊗ₖ slotMat F s n i) =
      (slotMat F s n i ⊗ₖ slotMat F s n j) * F.cross s s := by
  have hne : Nonempty (F.X s) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨p⟩ := hne
  have frame : orderedCablePassage (F.framePass s (n + 2)) (n + 2) *
      (slotMat F s n j ⊗ₖ (1 : Matrix H H ℂ)) =
      ((1 : Matrix H H ℂ) ⊗ₖ slotMat F s n j) * F.framePass s (n + 2) :=
    CodeFamily.opening_slotPassage (F.single s) () n full p (F.frameCarrier s n) j
  rw [F.physicalCableBlockExchange_eq_frame s n]
  calc orderedCablePassage (F.framePass s (n + 2)) (n + 2) * (slotMat F s n j ⊗ₖ slotMat F s n i)
      = orderedCablePassage (F.framePass s (n + 2)) (n + 2) *
          (slotMat F s n j ⊗ₖ (1 : Matrix H H ℂ)) *
          ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ slotMat F s n i) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    _ = ((1 : Matrix H H ℂ) ⊗ₖ slotMat F s n j) * (F.framePass s (n + 2) *
          ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ slotMat F s n i)) := by
        rw [frame, Matrix.mul_assoc]
    _ = _ := by
        rw [framePass_slotMat F s n full i, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_one]

/-- `β_{ij} (η ⊗ v ⊗ v') = η γ_i(v) γ_j(v')`, the product of the two images formed first (the
product is associative). -/
def numberedBeta₂ (i j : Fin (n + 2)) : Matrix H (H × (F.X s × F.X s)) ℂ :=
  F.regularMul s n * ((1 : Matrix H H ℂ) ⊗ₖ (F.regularMul s n * (slotMat F s n i ⊗ₖ slotMat F s n j)))

/-- **Passing two label wires through each other exchanges their numbers**:
`β_{ij} (1 ⊗ P) = β_{ji}` with the self-passage `P` of the code. -/
theorem numberedBeta₂_exchange (full : Fintype.card (F.X s) = n + 2) (i j : Fin (n + 2)) :
    numberedBeta₂ F s n i j * ((1 : Matrix H H ℂ) ⊗ₖ F.cross s s) = numberedBeta₂ F s n j i := by
  unfold numberedBeta₂
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc,
    ← exchange_slotMat F s n full i j, ← Matrix.mul_assoc (F.regularMul s n), regularMul_exchange]

end SymPlGH.Paper.NumberedWires
