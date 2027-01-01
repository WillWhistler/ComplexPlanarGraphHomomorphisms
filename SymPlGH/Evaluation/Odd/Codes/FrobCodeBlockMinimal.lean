module

public import SymPlGH.Evaluation.Odd.Codes.FrobCodeBlockUnits
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramIdemPoint

/-!
# The central block units of a code are minimal (Lemma 15.17)

Lemma 15.17 (the block units of a special algebra; each block is simple), Lemma 15.17.

For matrix units `e(a, i, j)` of a code and the central unit `z_a = Σ_i e(a, i, i)` of a block
(`FrobCode.blockUnit`):

* `corner_blockMuVec`: the corner of the range at a diagonal unit is a line, `e(a, 0, 0) x e(a, 0, 0) ∈ ℂ e(a, 0, 0)`;
* `vmul_blockUnit_central`: **a central vector of the range acts on `z_a` by a scalar**, `z_a w = c z_a`: the centre
  of every block is `ℂ z_a`, so the `z_a` are the minimal central idempotents of the code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition

namespace FrobCode

variable {K : FrobCode} (MU : EmbeddedRegularMatrixUnits (algebraMap ℂ ℂ) K.P K.m K.η)

/-- The vector multiplication of a code is additive in the first argument. -/
theorem blockVmul_add_left (a b w : K.H → ℂ) : K.vmul (a + b) w = K.vmul a w + K.vmul b w := by
  funext h
  simp only [vmul, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

/-- The vector multiplication of a code is homogeneous in its first argument. -/
theorem blockVmul_smul_left (c : ℂ) (a w : K.H → ℂ) : K.vmul (c • a) w = c • K.vmul a w := by
  funext g
  simp only [vmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- The vector multiplication of a code is homogeneous in its second argument. -/
theorem blockVmul_smul_right (c : ℂ) (a w : K.H → ℂ) : K.vmul a (c • w) = c • K.vmul a w := by
  funext g
  simp only [vmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- The vector multiplication of a code is additive over finite sums in its first argument. -/
theorem blockVmul_sum_left {ι : Type} (s : Finset ι) (f : ι → K.H → ℂ) (w : K.H → ℂ) :
    K.vmul (∑ i ∈ s, f i) w = ∑ i ∈ s, K.vmul (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext g
    simp [vmul]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, blockVmul_add_left, ih]

/-- The product of two matrix units of one block: `e(a, i, j) e(a, u, v) = [j = u] e(a, i, v)`. -/
theorem vmul_blockMuVec (a : Fin MU.blocks) (i j u v : Fin (MU.width a)) :
    K.vmul (blockMuVec MU a i j) (blockMuVec MU a u v) = if j = u then blockMuVec MU a i v else 0 := by
  have e := vmul_eq_colTensor (blockMuCol MU a i j) (blockMuCol MU a u v)
  refine e.trans ?_
  rw [MU.same]
  funext g
  by_cases h : j = u
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

/-- **The corner of the range at a diagonal unit is a line**: `e(a, i, i) x e(a, i, i) = c e(a, i, i)`. -/
theorem corner_blockMuVec (a : Fin MU.blocks) (i : Fin (MU.width a)) {x : Matrix K.H Unit ℂ}
    (hx : K.P * x = x) :
    ∃ c : ℂ, K.m * columnTensor (K.m * columnTensor (blockMuCol MU a i i) x) (blockMuCol MU a i i) =
      c • blockMuCol MU a i i := by
  have hmem : x ∈ Submodule.span ℂ (Set.range (fun s : Σ a, Fin (MU.width a) × Fin (MU.width a) =>
      (MU.column s.1 s.2.1 s.2.2).map (algebraMap ℂ ℂ))) := by
    rw [MU.span]
    exact hx
  clear hx
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨b, u, v⟩, rfl⟩ := hy
    by_cases hab : a = b
    · subst hab
      have e1 := MU.same a i i u v
      by_cases hu : i = u
      · subst hu
        rw [ite_eq_left rfl] at e1
        have e2 := MU.same a i v i i
        refine ⟨if v = i then 1 else 0, ?_⟩
        change K.m * columnTensor (K.m * columnTensor (blockMuCol MU a i i) (blockMuCol MU a i v))
          (blockMuCol MU a i i) = _
        rw [e1, e2]
        by_cases hv : v = i
        · rw [ite_eq_left hv, ite_eq_left hv, one_smul]
        · rw [ite_eq_right hv, ite_eq_right hv, zero_smul]
      · rw [ite_eq_right hu] at e1
        refine ⟨0, ?_⟩
        change K.m * columnTensor (K.m * columnTensor (blockMuCol MU a i i) (blockMuCol MU a u v))
          (blockMuCol MU a i i) = _
        rw [e1, blockTensor_zero_left, Matrix.mul_zero, zero_smul]
    · refine ⟨0, ?_⟩
      have e1 := MU.different a b hab i i u v
      change K.m * columnTensor (K.m * columnTensor (blockMuCol MU a i i) (blockMuCol MU b u v))
        (blockMuCol MU a i i) = _
      rw [e1, blockTensor_zero_left, Matrix.mul_zero, zero_smul]
  | zero =>
    refine ⟨0, ?_⟩
    rw [blockTensor_zero_right, Matrix.mul_zero, blockTensor_zero_left, Matrix.mul_zero, zero_smul]
  | add y y' _ _ hy hy' =>
    obtain ⟨c, hc⟩ := hy
    obtain ⟨c', hc'⟩ := hy'
    refine ⟨c + c', ?_⟩
    rw [blockTensor_add_right, Matrix.mul_add, blockTensor_add_left, Matrix.mul_add, hc, hc', add_smul]
  | smul l y _ hy =>
    obtain ⟨c, hc⟩ := hy
    refine ⟨l * c, ?_⟩
    rw [blockTensor_smul_right, Matrix.mul_smul, blockTensor_smul_left, Matrix.mul_smul, hc, smul_smul]

/-- The corner at a diagonal unit in vector form: `e(a, i, i) w e(a, i, i) = c e(a, i, i)` for `w` in the range. -/
theorem corner_blockMuVec_vec (a : Fin MU.blocks) (i : Fin (MU.width a)) {w : K.H → ℂ} (hw : K.P *ᵥ w = w) :
    ∃ c : ℂ, K.vmul (K.vmul (blockMuVec MU a i i) w) (blockMuVec MU a i i) = c • blockMuVec MU a i i := by
  let x : Matrix K.H Unit ℂ := Matrix.of fun h _ => w h
  have hx : K.P * x = x := by
    ext h u
    have e := congrFun hw h
    simp only [Matrix.mulVec, dotProduct] at e
    simp only [x, Matrix.mul_apply, Matrix.of_apply]
    exact e
  obtain ⟨c, hc⟩ := corner_blockMuVec MU a i hx
  refine ⟨c, ?_⟩
  have e1 : K.vmul (blockMuVec MU a i i) w = fun g => (K.m * columnTensor (blockMuCol MU a i i) x) g () :=
    vmul_eq_colTensor (blockMuCol MU a i i) x
  rw [e1]
  have e2 := vmul_eq_colTensor (K.m * columnTensor (blockMuCol MU a i i) x) (blockMuCol MU a i i)
  refine e2.trans ?_
  rw [hc]
  rfl

/-- **A central vector of the range acts on the central unit of a block by a scalar**: `z_a w = c z_a`. -/
theorem vmul_blockUnit_central (a : Fin MU.blocks) {w : K.H → ℂ} (hw : K.P *ᵥ w = w)
    (hc : ∀ x, K.P *ᵥ x = x → K.vmul w x = K.vmul x w) :
    ∃ c : ℂ, K.vmul (blockUnit MU a) w = c • blockUnit MU a := by
  have i0 : Fin (MU.width a) := ⟨0, MU.positive a⟩
  obtain ⟨c, hc0⟩ := corner_blockMuVec_vec MU a i0 hw
  have hrange : ∀ i j, K.P *ᵥ blockMuVec MU a i j = blockMuVec MU a i j := fun i j => by
    have h : blockMuCol MU a i j ∈ frobeniusSupportedPoints K.P := by
      rw [← MU.span]
      exact Submodule.subset_span ⟨⟨a, i, j⟩, rfl⟩
    funext g
    have e := congrFun (congrFun h g) ()
    rw [Matrix.mul_apply] at e
    exact e
  let E := blockMuVec MU a
  have hcomm : ∀ j k, K.vmul w (E j k) = K.vmul (E j k) w := fun j k => hc _ (hrange j k)
  have hEE : ∀ j k l, K.vmul (E j k) (E k l) = E j l := fun j k l => by
    have e := vmul_blockMuVec MU a j k k l
    rw [ite_eq_left rfl] at e
    exact e
  have hB : K.vmul (E i0 i0) w = c • E i0 i0 := by
    calc K.vmul (E i0 i0) w = K.vmul (K.vmul (E i0 i0) (E i0 i0)) w := by rw [hEE]
      _ = K.vmul (E i0 i0) (K.vmul (E i0 i0) w) := vmul_vmul_assoc _ _ _
      _ = K.vmul (E i0 i0) (K.vmul w (E i0 i0)) := by rw [hcomm]
      _ = K.vmul (K.vmul (E i0 i0) w) (E i0 i0) := (vmul_vmul_assoc _ _ _).symm
      _ = c • E i0 i0 := hc0
  have key : ∀ i, K.vmul (E i i) w = c • E i i := by
    intro i
    have hA : K.vmul (E i0 i) w = K.vmul (K.vmul (K.vmul (E i0 i) w) (E i i0)) (E i0 i) := by
      calc K.vmul (E i0 i) w = K.vmul (K.vmul (E i0 i) (E i i)) w := by rw [hEE]
        _ = K.vmul (E i0 i) (K.vmul (E i i) w) := vmul_vmul_assoc _ _ _
        _ = K.vmul (E i0 i) (K.vmul w (E i i)) := by rw [hcomm]
        _ = K.vmul (K.vmul (E i0 i) w) (E i i) := (vmul_vmul_assoc _ _ _).symm
        _ = K.vmul (K.vmul (E i0 i) w) (K.vmul (E i i0) (E i0 i)) := by rw [hEE]
        _ = K.vmul (K.vmul (K.vmul (E i0 i) w) (E i i0)) (E i0 i) := (vmul_vmul_assoc _ _ _).symm
    have hC : K.vmul (K.vmul (E i0 i) w) (E i i0) = K.vmul (E i0 i0) w := by
      calc K.vmul (K.vmul (E i0 i) w) (E i i0) = K.vmul (E i0 i) (K.vmul w (E i i0)) := vmul_vmul_assoc _ _ _
        _ = K.vmul (E i0 i) (K.vmul (E i i0) w) := by rw [hcomm]
        _ = K.vmul (K.vmul (E i0 i) (E i i0)) w := (vmul_vmul_assoc _ _ _).symm
        _ = K.vmul (E i0 i0) w := by rw [hEE]
    calc K.vmul (E i i) w = K.vmul (K.vmul (E i i0) (E i0 i)) w := by rw [hEE]
      _ = K.vmul (E i i0) (K.vmul (E i0 i) w) := vmul_vmul_assoc _ _ _
      _ = K.vmul (E i i0) (K.vmul (K.vmul (K.vmul (E i0 i) w) (E i i0)) (E i0 i)) := by rw [← hA]
      _ = K.vmul (E i i0) (K.vmul (c • E i0 i0) (E i0 i)) := by rw [hC, hB]
      _ = c • E i i := by rw [blockVmul_smul_left, blockVmul_smul_right, hEE, hEE]
  refine ⟨c, ?_⟩
  have hz : blockUnit MU a = ∑ i, E i i := by
    funext h
    simp only [blockUnit, blockCol, Matrix.sum_apply, Finset.sum_apply]
    rfl
  rw [hz, blockVmul_sum_left, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => key i

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
