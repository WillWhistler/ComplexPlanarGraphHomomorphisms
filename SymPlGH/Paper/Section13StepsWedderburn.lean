module

public import SymPlGH.Paper.Section13StepsSingleParts
public import SymPlGH.Paper.Section13StepsFamilyNumbering
public import SymPlGH.Core.SupportedRegularCoefficientMatrixUnits
public import SymPlGH.Core.HermitianProjectionCoordinates
public import SymPlGH.Evaluation.Frames.SlotResolutionFrobenius

/-!
# The simple summands of an algebra of numberings (Section 13.7, Lemma 13.28(a))

The product of the algebra of numberings `N` and its adjoint satisfy the relations of a copying
tensor, and the left multiplications form an algebra of matrices closed under adjoints; so `N` is a
direct sum of full matrix algebras, its *simple summands*. Here the summands are made explicit as a
system of matrix units (`Wedderburn`): for an algebra of numberings in coordinates whose product,
unit and support projection are special dagger Frobenius, there are matrix units `e_b(i, j)` of
sizes `s_b`, multiplying as matrix units, with the unit of `N` as the sum of the diagonal ones, and
spanning `N` (`exists_wedderburn`).

* `codeAlg`: the algebra of numberings of one label wire of a family (Section 13.7), with
  `codeAlg_wedderburn` its simple summands;
* `famAlg_wedderburn`: the simple summands of the algebra of numberings of a family
  (Lemma 13.28(a)).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.StepsWedderburn

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Paper.StepsNumberedAlgebra
open SymPlGH.Paper.StepsSingleParts
open scoped Matrix Kronecker

variable {K : Type} [Fintype K] [DecidableEq K]

/-- A vector of `ℂ^K` as a column. -/
def numCol (u : K → ℂ) : Matrix K Unit ℂ := Matrix.of fun i _ => u i

theorem mul_eq_columnTensor (A : NumAlg K) (x y : K → ℂ) (k : K) :
    A.mul x y k = (A.m * columnTensor (numCol x) (numCol y)) k () := by
  simp only [NumAlg.mul, Matrix.mul_apply, Fintype.sum_prod_type, columnTensor_apply, numCol,
    Matrix.of_apply, mul_assoc]

section Laws

variable {m : Matrix K (K × K) ℂ} {η : Matrix K Unit ℂ} {P : Matrix K K ℂ}

/-- Associativity of a special dagger Frobenius product, in entries. -/
theorem sdf_assoc (D : SpecialDaggerFrobeniusMatrix m η P) (i a b c : K) :
    ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c) := by
  have h := congrFun (congrFun D.assoc i) (a, (b, c))
  simp only [Matrix.mul_apply, multiplyFirstPair, kronecker_apply, Matrix.one_apply, submatrix_apply, id_eq,
    Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [Finset.sum_comm] at h
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact h

/-- The unit on the left, in entries. -/
theorem sdf_unit_left (D : SpecialDaggerFrobeniusMatrix m η P) (i b : K) :
    ∑ a, m i (a, b) * η a () = P i b := by
  have h := congrFun (congrFun D.leftUnit i) b
  simp only [Matrix.mul_apply, insertLeftUnit, kronecker_apply, Matrix.one_apply, submatrix_apply, id_eq,
    Fintype.sum_prod_type, Fintype.sum_unique, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [← h]

/-- The unit on the right, in entries. -/
theorem sdf_unit_right (D : SpecialDaggerFrobeniusMatrix m η P) (i b : K) :
    ∑ a, m i (b, a) * η a () = P i b := by
  have h := congrFun (congrFun D.rightUnit i) b
  simp only [Matrix.mul_apply, insertRightUnit, kronecker_apply, Matrix.one_apply, submatrix_apply, id_eq,
    Fintype.sum_prod_type, Fintype.sum_unique, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [Finset.sum_comm] at h
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [← h]

end Laws

/-! ### Matrix units of an algebra of numberings -/

section Units

variable (A : NumAlg K)

theorem map_id_col (v : Matrix K Unit ℂ) : v.map (algebraMap ℂ ℂ) = v := by
  ext i u; simp

/-- **The simple summands from matrix units on the support**: a full system of matrix units of the
product on the range of `O`, summing on the diagonal to the unit, is a `Wedderburn` decomposition. -/
def ofUnits (MU : EmbeddedRegularMatrixUnits (algebraMap ℂ ℂ) A.O A.m (numCol A.u)) : Wedderburn A where
  B := Fin MU.blocks
  size := MU.width
  size_pos := MU.positive
  e := fun b i j x => MU.column b i j x ()
  inN := fun b i j => by
    have mem : (MU.column b i j).map (algebraMap ℂ ℂ) ∈ frobeniusSupportedPoints A.O := by
      rw [← MU.span]
      exact Submodule.subset_span ⟨⟨b, i, j⟩, rfl⟩
    have h : A.O * MU.column b i j = MU.column b i j := by
      have := mem; rw [map_id_col] at this; exact this
    funext x
    have := congrFun (congrFun h x) ()
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  ne := fun b i j h => by
    apply MU.nonzero b i j
    rw [map_id_col]
    ext x u
    exact congrFun h x
  mul_same := fun b i j l => by
    funext x
    rw [mul_eq_columnTensor]
    have h := MU.same b i j j l
    simp only [map_id_col, ite_true] at h
    have hc : ∀ b i j, numCol (fun x => MU.column b i j x ()) = MU.column b i j := by
      intro b i j; ext x u; rfl
    rw [hc, hc, h]
  mul_idx := fun b i j k l hjk => by
    funext x
    rw [mul_eq_columnTensor]
    have h := MU.same b i j k l
    simp only [map_id_col, hjk, ite_false] at h
    have hc : ∀ b i j, numCol (fun x => MU.column b i j x ()) = MU.column b i j := by
      intro b i j; ext x u; rfl
    rw [hc, hc, h]
    rfl
  mul_blk := fun b b' i j k l hb => by
    funext x
    rw [mul_eq_columnTensor]
    have h := MU.different b b' hb i j k l
    simp only [map_id_col] at h
    have hc : ∀ b i j, numCol (fun x => MU.column b i j x ()) = MU.column b i j := by
      intro b i j; ext x u; rfl
    rw [hc, hc, h]
    rfl
  sum := by
    funext x
    have h := congrFun (congrFun MU.resolves x) ()
    simp only [map_id_col, Matrix.sum_apply] at h
    simp only [Finset.sum_apply]
    rw [h]
    rfl
  span := fun x hx => by
    have mem : numCol x ∈ Submodule.span ℂ (Set.range (fun s : Σ a, Fin (MU.width a) × Fin (MU.width a) =>
        (MU.column s.1 s.2.1 s.2.2).map (algebraMap ℂ ℂ))) := by
      rw [MU.span]
      change A.O * numCol x = numCol x
      ext i u
      have := congrFun hx i
      simpa [numCol, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp mem
    refine ⟨fun b i j => c ⟨b, i, j⟩, ?_⟩
    funext p
    have h := congrFun (congrFun hc p) ()
    simp only [map_id_col, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_sigma] at h
    simp only [Fintype.sum_prod_type] at h
    exact h.symm

/-- **An algebra of numberings is a direct sum of full matrix algebras** (Section 13.7): if its
product, unit and support are special dagger Frobenius and the unit lies in `N`, then `N` has a
`Wedderburn` decomposition, its simple summands given by matrix units. -/
theorem exists_wedderburn (hu : A.InNum A.u) (D : SpecialDaggerFrobeniusMatrix A.m (numCol A.u) A.O) :
    Nonempty (Wedderburn A) := by
  obtain ⟨d, E, iso, range⟩ := hermitianProjection_coordinates A.O A.O_idem A.O_adj
  have sup : SupportedUnitalProduct A.O A.m (numCol A.u) :=
    ⟨A.out, A.left, A.right, by
      ext i u
      have := congrFun hu i
      simpa [numCol, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this,
      D.leftUnit, D.rightUnit, D.assoc⟩
  have readId : ∀ {I J : Type} (M : Matrix I J ℂ), M.map (algebraMap ℂ ℂ) = M := by
    intro I J M; ext i j; simp
  obtain ⟨MU⟩ := exists_embeddedRegularMatrixUnits (K := ℂ) sup E iso range A.m (readId A.m)
    (numCol A.u) (readId _) A.O (readId A.O) D (starRingEnd ℂ) (fun c => by simp)
  exact ⟨ofUnits A MU⟩

end Units

/-! ### The algebra of numberings of one label wire -/

section Code

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

theorem regularUnit_col :
    numCol (F.regularUnit s n) = physicalRegularProductUnit (n := n) (F.selfPorts s)
      (F.selfPorts_square s) (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s)
      (F.selfPorts_natural s) := by
  ext k u; rfl

/-- **The algebra of numberings of one label wire** (Section 13.7): the range of the regular
projection of the code `s` on `n + 2` slots, with the regular product and unit. -/
def codeAlg : NumAlg (Fin (n + 2) → F.X s) where
  m := F.regularMul s n
  u := F.regularUnit s n
  O := F.regularProjection s n
  O_idem := F.regularProjection_idem s n
  O_adj := F.regularProjection_adjoint s n
  assoc := sdf_assoc (StepsNumbering.sdf F s n)
  unit_left := StepsNumbering.numUnit_left_apply F s n
  unit_right := StepsNumbering.numUnit_right_apply F s n
  out := StepsNumbering.regularMul_output F s n
  left := StepsNumbering.regularMul_left F s n
  right := StepsNumbering.regularMul_right F s n

theorem codeAlg_unit_inNum : (codeAlg F s n).InNum (codeAlg F s n).u := by
  have h : F.regularProjection s n * physicalRegularProductUnit (n := n) (F.selfPorts s)
      (F.selfPorts_square s) (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s)
      (F.selfPorts_natural s) = physicalRegularProductUnit (n := n) (F.selfPorts s)
      (F.selfPorts_square s) (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s)
      (F.selfPorts_natural s) := by
    unfold physicalRegularProductUnit
    rw [← Matrix.mul_assoc]
    exact congrArg (· * _) (F.regularProjection_idem s n)
  funext k
  have := congrFun (congrFun h k) ()
  simpa [codeAlg, NumAlg.InNum, CodeFamily.regularUnit, Matrix.mul_apply, Matrix.mulVec,
    dotProduct] using this

/-- **The simple summands of the algebra of numberings of one label wire.** -/
theorem codeAlg_wedderburn : Nonempty (Wedderburn (codeAlg F s n)) :=
  exists_wedderburn (codeAlg F s n) (codeAlg_unit_inNum F s n) (by
    change SpecialDaggerFrobeniusMatrix (F.regularMul s n) (numCol (F.regularUnit s n))
      (F.regularProjection s n)
    rw [regularUnit_col]
    exact StepsNumbering.sdf F s n)

end Code

/-! ### The algebra of numberings of a family -/

section Family

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- **Lemma 13.28(a), the simple summands**: the algebra of numberings of a family is a direct sum of
full matrix algebras, given by matrix units. -/
theorem famAlg_wedderburn : Nonempty (Wedderburn (StepsFamilyNumbering.famAlg R)) :=
  exists_wedderburn _ (by
    funext i
    simp [NumAlg.InNum, StepsFamilyNumbering.famAlg]) (by
    change SpecialDaggerFrobeniusMatrix (F.compMulOf sort R.ι) (numCol (R.ιᴴ *ᵥ F.frameUnit sort)) 1
    exact R.specialDaggerFrobenius)

end Family

end SymPlGH.Paper.StepsWedderburn
