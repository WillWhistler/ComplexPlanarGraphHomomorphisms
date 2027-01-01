module

public import SymPlGH.Evaluation.Odd.Record.Datum
public import SymPlGH.Evaluation.Odd.Structure.OpenedFrobenius

/-!
# The reference algebra of the record datum over `ℂ` (Section 13)

Section 13 (the squared norm of `1_K` counts the regular lists, and the orthogonal resolution by the `π_g`
gives `(dim K)^2 = |G| dim K`; the passage laws) and Lemma 13.19 (`‖1_K‖² = dim K` by the regular-list count and the
resolution of the identity).

The laws of the record datum, read in `ℂ` through the complex embedding of the record field:

* `RecordDatum.Laws.specialDaggerFrobenius`: the reference algebra is special dagger Frobenius in
  the matrix conventions of `SpecialDaggerFrobeniusMatrix`.
* `RecordDatum.Laws.unit_normSq`: the squared norm of the unit is `dim K`. Indeed `π_g(1 ⊗ 1) = 1`
  for every slot permutation, so the resolution `∑_g π_g^* π_g = 1` gives `‖1‖⁴ = |G| ‖1‖²`, and its
  trace with `π_g π_g^* = 1` gives `(dim K)² = |G| dim K`.
* `RecordDatum.Laws.passage_productNatural`, `passage_coproductNatural`, `passage_unitNatural`:
  each passage is natural for the product, the coproduct and the unit of the reference algebra.
* `RecordDatum.Laws.opened_unitValue_eq_leftTrace`: Lemma 15.16 at the datum, the opening of an
  algebra letter has the standard Frobenius form.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker ComplexOrder

namespace RecordDatum

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L)

/-- The product of the reference algebra in `ℂ`. -/
def mulC : Matrix R.Reg (R.Reg × R.Reg) ℂ := R.mul.map L.complexEmbedding

/-- The unit of the reference algebra in `ℂ`, as a column. -/
def unitC : Matrix R.Reg Unit ℂ := Matrix.of fun i _ => L.complexEmbedding (R.unit i)

/-- The passage through a letter in `ℂ`. -/
def passageC (a : Fin R.letters) : Matrix (Fin (R.letterDim a) × R.Reg) (R.Reg × Fin (R.letterDim a)) ℂ :=
  (R.passage a).map L.complexEmbedding

variable {R}

/-- The complex embedding carries the adjoint of the datum to the conjugate transpose. -/
theorem Laws.map_adj (laws : R.Laws) {m n : Type} (M : Matrix m n L.K) :
    (R.adj M).map L.complexEmbedding = (M.map L.complexEmbedding)ᴴ := by
  ext i j
  simp [RecordDatum.adj, laws.conj_embedding]

/-- **The reference algebra is special dagger Frobenius** in `ℂ`. -/
theorem Laws.specialDaggerFrobenius (laws : R.Laws) :
    SpecialDaggerFrobeniusMatrix R.mulC R.unitC 1 where
  leftUnit := by
    ext i b
    simp only [mulC, unitC, insertLeftUnit, Matrix.mul_apply, Matrix.map_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type, id,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h := congrArg L.complexEmbedding (laws.unit_mul i b)
    simp only [map_sum, map_mul, apply_ite L.complexEmbedding, map_one, map_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rightUnit := by
    ext i a
    simp only [mulC, unitC, insertRightUnit, Matrix.mul_apply, Matrix.map_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type, id,
      ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
    simp only [ite_true]
    have h := congrArg L.complexEmbedding (laws.mul_unit i a)
    simp only [map_sum, map_mul, apply_ite L.complexEmbedding, map_one, map_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  assoc := by
    ext i ⟨a, b, c⟩
    simp only [mulC, multiplyFirstPair, Matrix.mul_apply, Matrix.map_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, id,
      Equiv.prodAssoc_symm_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    conv_rhs => rw [Finset.sum_comm]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    have h := congrArg L.complexEmbedding (laws.mul_assoc i a b c)
    simp only [map_sum, map_mul] at h
    exact h
  special := by
    have adj := laws.map_adj R.mul
    change R.mul.map L.complexEmbedding * (R.mul.map L.complexEmbedding)ᴴ = 1
    rw [← adj, ← Matrix.map_mul, show R.mul * R.adj R.mul = 1 from laws.special, Matrix.map_one _ (map_zero _) (map_one _)]
  frobenius := by
    ext ⟨i, j⟩ ⟨a, b⟩
    simp only [mulC, multiplyFirstPair, Matrix.mul_apply, Matrix.map_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, id,
      Equiv.prodAssoc_symm_apply]
    conv_rhs => rw [Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    conv_rhs => enter [2, x]; rw [Finset.sum_eq_single j (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    simp only [ite_true, mul_one, one_mul]
    have h := congrArg L.complexEmbedding (laws.frobenius i j a b)
    simp only [map_sum, map_mul, RecordDatum.comul, RecordDatum.adj, Matrix.map_apply,
      Matrix.transpose_apply, laws.conj_embedding] at h
    exact h.symm

/-- `π_g(1 ⊗ 1) = 1` Lemma 13.27. -/
theorem Laws.pi_unit (laws : R.Laws) (g : R.Perms) (i : R.Reg) :
    ∑ a, ∑ b, R.pi g i (a, b) * R.unit a * R.unit b = R.unit i := by
  have slot := fun t => congrFun (laws.slotAction_unit g) t
  simp only [Matrix.mulVec, dotProduct] at slot
  calc
    _ = ∑ a, ∑ t, R.unit a * R.mul i (a, t) * ∑ b, R.slotAction g t b * R.unit b := by
      simp only [RecordDatum.pi, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t, (∑ a, R.unit a * R.mul i (a, t)) * R.unit t := by
      simp only [slot, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [laws.unit_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The map of a finite sum of matrices. -/
private theorem map_finset_sum {ι m n : Type} (s : Finset ι) (f : ι → Matrix m n L.K) :
    (∑ i ∈ s, f i).map L.complexEmbedding = ∑ i ∈ s, (f i).map L.complexEmbedding := by
  ext a b
  simp [Matrix.sum_apply, map_sum]

/-- **The squared norm of the unit of the reference algebra is its dimension** (Lemma 13.19). -/
theorem Laws.unit_normSq (laws : R.Laws) :
    (R.unitCᴴ * R.unitC) () () = Fintype.card R.Reg := by
  let e := L.complexEmbedding
  let π : R.Perms → Matrix R.Reg (R.Reg × R.Reg) ℂ := fun g => (R.pi g).map e
  let u := R.unitC
  let w := columnTensor u u
  have orth : ∀ g, π g * (π g)ᴴ = 1 := by
    intro g
    have h : (R.pi g * R.adj (R.pi g)).map e = (1 : Matrix R.Reg R.Reg L.K).map e := by
      rw [laws.pi_orth g g]; simp
    rw [Matrix.map_mul, laws.map_adj, Matrix.map_one _ (map_zero _) (map_one _)] at h
    exact h
  have complete : ∑ g, (π g)ᴴ * π g = 1 := by
    have h : (∑ g, R.adj (R.pi g) * R.pi g).map e = (1 : Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K).map e := by
      rw [laws.pi_complete]
    rw [map_finset_sum, Matrix.map_one _ (map_zero _) (map_one _)] at h
    simp only [Matrix.map_mul, laws.map_adj] at h
    exact h
  have onUnit : ∀ g, π g * w = u := by
    intro g
    ext i x
    have h := congrArg e (laws.pi_unit g i)
    simp only [map_sum, map_mul] at h
    simp only [π, w, u, unitC, Matrix.mul_apply, Matrix.map_apply, columnTensor_apply, Matrix.of_apply,
      Fintype.sum_prod_type]
    rw [← h]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have square : (wᴴ * w) () () = Fintype.card R.Perms * (uᴴ * u) () () := by
    calc
      _ = (wᴴ * (∑ g, (π g)ᴴ * π g) * w) () () := by rw [complete, Matrix.mul_one]
      _ = (∑ g, (π g * w)ᴴ * (π g * w)) () () := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        rw [show (∑ a, wᴴ * ((π a)ᴴ * π a) * w) = ∑ g, (π g * w)ᴴ * (π g * w) from
          Finset.sum_congr rfl fun g _ => by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]]
      _ = _ := by
        simp only [onUnit, Finset.sum_const, Finset.card_univ, Matrix.smul_apply, nsmul_eq_mul]
  have dims : (Fintype.card R.Reg : ℂ) * Fintype.card R.Reg = Fintype.card R.Perms * Fintype.card R.Reg := by
    have t := congrArg Matrix.trace complete
    rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_prod] at t
    simp only [Matrix.trace_mul_comm _ (π _), orth, Matrix.trace_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at t
    push_cast at t
    linear_combination -t
  rw [columnTensor_unitNormSq] at square
  by_cases zero : Fintype.card R.Reg = 0
  · have : IsEmpty R.Reg := Fintype.card_eq_zero_iff.mp zero
    simp [Matrix.mul_apply]
  · have cardNe : (Fintype.card R.Reg : ℂ) ≠ 0 := by exact_mod_cast zero
    have perms : (Fintype.card R.Perms : ℂ) = Fintype.card R.Reg :=
      (mul_right_cancel₀ cardNe dims).symm
    have live : (uᴴ * u) () () ≠ 0 := by
      intro h0
      have zeroM : uᴴ * u = 0 := by ext i j; cases i; cases j; exact h0
      rw [Matrix.conjTranspose_mul_self_eq_zero] at zeroM
      obtain ⟨i⟩ : Nonempty R.Reg := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero zero)
      have hu := laws.unit_mul i i
      have u0 : ∀ a, R.unit a = 0 := fun a => by
        have := congrFun (congrFun zeroM a) ()
        simp only [u, unitC, Matrix.of_apply, Matrix.zero_apply] at this
        exact (map_eq_zero_iff _ L.complexEmbedding.injective).mp this
      simp [u0] at hu
    rw [perms] at square
    exact mul_left_cancel₀ live (by
      show (uᴴ * u) () () * (uᴴ * u) () () = _
      linear_combination square)

/-- Each passage is unitary in `ℂ`. -/
theorem Laws.passageC_unitary (laws : R.Laws) (a : Fin R.letters) :
    (R.passageC a)ᴴ * R.passageC a = 1 ∧ R.passageC a * (R.passageC a)ᴴ = 1 := by
  constructor
  · have h : (R.adj (R.passage a) * R.passage a).map L.complexEmbedding =
        (1 : Matrix _ _ L.K).map L.complexEmbedding := by rw [laws.passage_unitary_left]
    rwa [Matrix.map_mul, laws.map_adj, Matrix.map_one _ (map_zero _) (map_one _)] at h
  · have h : (R.passage a * R.adj (R.passage a)).map L.complexEmbedding =
        (1 : Matrix _ _ L.K).map L.complexEmbedding := by rw [laws.passage_unitary_right]
    rwa [Matrix.map_mul, laws.map_adj, Matrix.map_one _ (map_zero _) (map_one _)] at h

/-- **Each passage is natural for the product of the reference algebra** (Lemma 13.19). -/
theorem Laws.passage_productNatural (laws : R.Laws) (a : Fin R.letters) :
    MatrixPassNatural (successiveCablePassage (R.passageC a) (R.passageC a)) (R.passageC a) R.mulC := by
  unfold MatrixPassNatural
  ext ⟨y', v⟩ ⟨⟨x, y''⟩, y⟩
  simp only [passageC, mulC, successiveCablePassage, passageBlock, Matrix.mul_apply, Matrix.map_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  conv_rhs => rw [Finset.sum_eq_single y' (fun x₁ _ hx => by simp [Ne.symm hx]) (by simp)]
  simp only [ite_true, one_mul]
  have h := congrArg L.complexEmbedding (laws.passage_mul a y' v x y y'')
  simp only [map_sum, map_mul] at h
  rw [h]
  simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun x => (x.2.2, x.2.1, x.1), fun z => (z.2.2, z.2.1, z.1),
    fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

/-- **Each passage is natural for the coproduct of the reference algebra.** -/
theorem Laws.passage_coproductNatural (laws : R.Laws) (a : Fin R.letters) :
    MatrixPassNatural (R.passageC a) (successiveCablePassage (R.passageC a) (R.passageC a)) R.mulCᴴ := by
  obtain ⟨iso, coiso⟩ := laws.passageC_unitary a
  exact (laws.passage_productNatural a).adjoint
    (successiveCablePassage_unitary _ _ iso coiso iso coiso).2 iso

/-- **Each passage carries the unit of the reference algebra** (Lemma 13.19). -/
theorem Laws.passage_unitNatural (laws : R.Laws) (a : Fin R.letters) :
    MatrixPassNatural unitCarrierPassage (R.passageC a) R.unitC := by
  unfold MatrixPassNatural
  ext ⟨y', v⟩ ⟨⟨⟩, y⟩
  simp only [passageC, unitC, unitCarrierPassage, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.submatrix_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.univ_unique,
    Finset.sum_singleton]
  have h := congrArg L.complexEmbedding (laws.passage_unit a y' v y)
  simp only [map_sum, map_mul, apply_ite L.complexEmbedding, map_zero] at h
  rw [show (∑ x, L.complexEmbedding (R.passage a (y', v) (x, y)) * L.complexEmbedding (R.unit x)) =
    ∑ u, L.complexEmbedding (R.unit u) * L.complexEmbedding (R.passage a (y', v) (u, y)) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, h]
  by_cases e : y' = y
  · subst e; simp
  · simp [e]

/-- **At the record datum the opening of an algebra letter is special dagger Frobenius
with the standard form** (Lemma 15.16). For a letter `a` carrying a special dagger Frobenius algebra `μ` with unit
`v` of squared norm `dim A`, whose coproduct and unit pass the reference algebra, the opened algebra
`F(A)` pairs its unit with every element as the trace of the left regular representation. -/
theorem Laws.opened_unitValue_eq_leftTrace (laws : R.Laws) (a : Fin R.letters)
    (μ : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a) × Fin (R.letterDim a)) ℂ)
    (v : Matrix (Fin (R.letterDim a)) Unit ℂ) (lA : SpecialDaggerFrobeniusMatrix μ v 1)
    (natA : MatrixPassNatural (R.passageC a)ᴴ
      (successiveCablePassage (R.passageC a)ᴴ (R.passageC a)ᴴ) μᴴ)
    (unitA : MatrixPassNatural unitCarrierPassage (R.passageC a)ᴴ v)
    (normA : (vᴴ * v) () () = Fintype.card (Fin (R.letterDim a)))
    (x : Matrix (R.Reg × Fin (R.letterDim a)) Unit ℂ) :
    ((columnTensor R.unitC v)ᴴ * x) () () =
      (frobeniusLeftAction (openedMul R.mulC (R.passageC a)ᴴ μ) x).trace := by
  obtain ⟨iso, coiso⟩ := laws.passageC_unitary a
  exact SymPlGH.Evaluation.Odd.Structure.opened_unitValue_eq_leftTrace R.mulC (R.passageC a) μ R.unitC v laws.specialDaggerFrobenius lA
    iso coiso (laws.passage_coproductNatural a) natA (laws.passage_unitNatural a) unitA
    laws.unit_normSq normA x

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
