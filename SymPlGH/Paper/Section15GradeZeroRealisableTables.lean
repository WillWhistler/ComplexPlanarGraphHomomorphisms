module

public import SymPlGH.Paper.Section15GradeZeroRealisableMaps

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.29: the realisable tables of the label wire

With the label wire `A` of the grade code of a side and its fine wire `F`:

* `labelRow`, `labelRow_map`: the row of the label `0`, `e₀^*`, read from `𝟙^* R (1 ⊗ 𝟙)` (`P_x 𝟙 = [x = 0] 𝟙`).
* `labelCup`, `labelCup_map`: the cup `Σ_x e_x ⊗ e_x` of the label wire, the code product after the row of ones.
* `gradeTableMap`, `gradeTableMap_map`: the table `ϑ` of Step 4 as a realisable map `A A → A`,
  `(a, c) ↦ Σ_e ϑ(a, c, e) e_e`: the trace of the last fine wire of `R^* μ (R ⊗ 1) (1 ⊗ (1 ⊗ R)(γ ⊗ 1)) (1 ⊗ μ^*)`.
* `runTableMap`, `runTableMap_map`: the table bent, `z ↦ Σ ϑ(z, x, g) e_g ⊗ e_x`.
* `dualTable`, `dualTable_map`: `x ↦ Σ_z ϑ(z, x, 0) e_z`, the coefficients of the label read on a dual letter.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Classical Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)

/-- The row of the label `0`. -/
def labelRow (b : Bool) : Matrix Unit (Fin (fineCount d b)) ℂ :=
  Matrix.of fun _ z => if z = fineZero d b then 1 else 0

/-- The cup of the label wire. -/
def labelCup (b : Bool) : Matrix (Fin (fineCount d b) × Fin (fineCount d b)) Unit ℂ :=
  Matrix.of fun p _ => if p.1 = p.2 then 1 else 0

/-- **The reader of the labels on the fine wire**, `R(y; (x, y')) = P_x(y, y')`. -/
def readerM (b : Bool) : Matrix (fineWire d b) (Fin (fineCount d b) × fineWire d b) ℂ :=
  Matrix.of fun y p => fineLabel d b p.1 y p.2

theorem readerM_map (b : Bool) :
    BankMap ((BankWire.code d b).tens (BankWire.fine d b)) (BankWire.fine d b) (readerM d b) :=
  reader_map d b

theorem labelRow_eq (b : Bool) :
    (onesCol (fineWire d b))ᴴ * readerM d b *
        ((1 : Matrix (Fin (fineCount d b)) (Fin (fineCount d b)) ℂ) ⊗ₖ onesCol (fineWire d b)) *
        (1 : Matrix (Fin (fineCount d b)) (Fin (fineCount d b)) ℂ).submatrix (Equiv.prodPUnit _) _root_.id =
      ((Fintype.card (fineWire d b) : ℕ) : ℂ) • labelRow d b := by
  ext ⟨⟩ z
  have e := fineLabel_ones d b z
  have e' : ∀ y, ∑ y', fineLabel d b z y y' = if z = fineZero d b then 1 else 0 := by
    intro y
    have := congrFun e y
    simp only [Matrix.mulVec, dotProduct, mul_one] at this
    rw [this]
    by_cases hz : z = fineZero d b <;> simp [hz]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodPUnit_apply, onesCol, Matrix.conjTranspose_apply, Matrix.of_apply,
    star_one, one_mul, mul_one,
    readerM, labelRow, Matrix.smul_apply, smul_eq_mul,
    _root_.id]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
  rw [Finset.sum_eq_single z (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [ite_true]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun y _ => e' y]
  by_cases hz : z = fineZero d b <;> simp [hz]

theorem labelRow_map (b : Bool) : BankMap (BankWire.code d b) (BankWire.unit d) (labelRow d b) := by
  have hR := readerM_map d b
  have h1 := (BankMap.id (BankWire.code d b)).tens (ones_map d b)
  have hu := (BankMap.id (BankWire.code d b)).unitOutR (d := d)
  have ho := (ones_map d b).adj
  have h := hu.comp (h1.comp (hR.comp ho))
  have hcard : ((Fintype.card (fineWire d b) : ℕ) : ℂ) ≠ 0 := by
    have := d.nonempty b
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact BankMap.of_smul hcard (h.congr (labelRow_eq d b))

theorem labelCup_eq (b : Bool) :
    (coordinateCopy (C := Fin (fineCount d b)))ᴴᴴ *
        (SymPlGH.Evaluation.Frames.CodeFamily.Carrier.onesRow (Fin (fineCount d b)))ᴴ = labelCup d b := by
  rw [Matrix.conjTranspose_conjTranspose]
  ext ⟨x, y⟩ ⟨⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    SymPlGH.Evaluation.Frames.CodeFamily.Carrier.onesRow, Matrix.of_apply, star_one, mul_one, coordinateCopy,
    labelCup, Prod.mk.injEq]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ite_false]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact absurd rfl hxy

theorem labelCup_map (b : Bool) : BankMap (BankWire.unit d) ((BankWire.code d b).tens (BankWire.code d b))
    (labelCup d b) := by
  have h := (onesRow_map d b).adj.comp (codeMul_map d b).adj
  exact h.congr (labelCup_eq d b)

/-- **The label `c` led across one copy of the fine wire and read on the other**: from `A ⊗ F` to
`F ⊗ F`, `e_c ⊗ e_f ↦ Σ_y Σ_{g₁ g₂} γ((g₁, y), (c, f)) P_y(g₂, f) e_{g₁} ⊗ e_{g₂}`. -/
def secondRead (b : Bool) : Matrix (fineWire d b × fineWire d b) (Fin (fineCount d b) × fineWire d b) ℂ :=
  Matrix.of fun p r => ∑ y, d.pass b b (p.1, y) (r.1, r.2) * fineLabel d b y p.2 r.2

theorem secondRead_map (b : Bool) :
    BankMap ((BankWire.code d b).tens (BankWire.fine d b))
      ((BankWire.fine d b).tens (BankWire.fine d b)) (secondRead d b) := by
  have g1 := (BankMap.id (BankWire.code d b)).tens (copy_map d b)
  have g2 := g1.assocOut'
  have g3 := g2.comp ((pass_map d b b).tens (BankMap.id (BankWire.fine d b)))
  have g4 := g3.assocOut
  have g5 := g4.comp ((BankMap.id (BankWire.fine d b)).tens (readerM_map d b))
  refine g5.congr ?_
  ext ⟨g₁, g₂⟩ ⟨c, f⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, coordinateCopy, readerM,
    Matrix.of_apply, secondRead, _root_.id, Prod.mk.injEq]
  simp only [ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The sum to which the trace of the table `ϑ` is brought. -/
def tableSum (b : Bool) (a c e : Fin (fineCount d b)) : ℂ :=
  ∑ f, ∑ g, ∑ u, ∑ y, star (fineLabel d b e g f) * fineLabel d b a g u * d.pass b b (u, y) (c, f) *
    fineLabel d b y g f

theorem fineLabel_star (b : Bool) (x : Fin (fineCount d b)) (i j : fineWire d b) :
    star (fineLabel d b x i j) = fineLabel d b x j i := by
  have h := ((d.D b).codeAtom_hermitian x).eq
  have := congrFun (congrFun h j) i
  change star ((d.D b).codeAtom x i j) = (d.D b).codeAtom x j i
  simpa [Matrix.conjTranspose_apply] using this

theorem pass_star (c p : Bool) (y x : Fin (fineCount d c)) (f u : fineWire d p) :
    star (d.pass c p (f, y) (x, u)) = d.pass c p (u, y) (x, f) := by
  have h := ((d.pass_magic c p).hermitian y x).eq
  have := congrFun (congrFun h u) f
  simpa [Matrix.conjTranspose_apply, passageBlock] using this

theorem star_ite' (P : Prop) [Decidable P] (x y : ℂ) :
    star (if P then x else y) = if P then star x else star y := by
  split_ifs <;> rfl

theorem tableTrace_eq (b : Bool) (a c e : Fin (fineCount d b)) :
    (fineLabel d b e * (fineMul d b * ((fineLabel d b a ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
      secondLabel d b b c) * (fineMul d b)ᴴ)).trace = tableSum d b a c e := by
  unfold tableSum secondLabel
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, fineMul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_apply, coordinateCopy,
    Matrix.sum_apply, passageBlock, Prod.mk.injEq]
  simp only [ite_and, star_ite', star_one, star_zero, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    pass_star, fineLabel_star]
  simp only [Finset.mul_sum, mul_assoc]

/-- **The table `ϑ` as a map** `A A → A`: `(a, c) ↦ Σ_e ϑ(a, c, e) e_e`. -/
def gradeTableMap (b : Bool) : Matrix (Fin (fineCount d b)) (Fin (fineCount d b) × Fin (fineCount d b)) ℂ :=
  Matrix.of fun e p => gradeTable d b p.1 p.2 e

theorem gradeTableMap_map (b : Bool) :
    BankMap ((BankWire.code d b).tens (BankWire.code d b)) (BankWire.code d b) (gradeTableMap d b) := by
  have h1 := ((BankMap.id (BankWire.code d b)).tens (secondRead_map d b)).assocIn'
  have h2 := h1.assocOut'
  have h3 := h2.comp ((readerM_map d b).tens (BankMap.id (BankWire.fine d b)))
  have h4 := h3.comp (copy_map d b).adj
  have h5 := h4.comp (readerM_map d b).adj
  have h := h5.traceLast
  have hr : ((fineRank d b : ℕ) : ℂ) ≠ 0 := by
    have h0 := (d.D b).atomColumnLength_ne_zero (d.root b)
    intro hz
    apply h0
    simp only [SplitExpectationModel.atomColumnLength]
    have : ((d.D b).size (d.root b) : ℝ) = 0 := by exact_mod_cast hz
    rw [this, Real.sqrt_zero, Complex.ofReal_zero]
  have hs : ((fineCount d b : ℕ) : ℂ) ≠ 0 := by
    have := (fine_projection d b).2.2.2.2.2.2.2.2.2.1
    exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp this)
  refine BankMap.of_smul (div_ne_zero hr hs) (h.congr ?_)
  ext e ⟨a, c⟩
  have rhs : (((((fineRank d b : ℕ) : ℂ) / ((fineCount d b : ℕ) : ℂ))) • gradeTableMap d b) e (a, c) =
      tableSum d b a c e := by
    rw [Matrix.smul_apply, smul_eq_mul]
    simp only [gradeTableMap, Matrix.of_apply, gradeTable]
    rw [tableTrace_eq]
    field_simp
  rw [rhs, Matrix.of_apply]
  unfold tableSum
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, coordinateCopy, readerM,
    Matrix.of_apply, secondRead, _root_.id, Prod.mk.injEq, Matrix.conjTranspose_apply]
  simp only [ite_and, star_ite', star_one, star_zero, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.mul_sum, mul_assoc]

/-- **The table `ϑ` bent**: `z ↦ Σ_{g, x} ϑ(z, x, g) e_g ⊗ e_x`, the running label `g` on the left. -/
def bentTable (b : Bool) : Matrix (Fin (fineCount d b) × Fin (fineCount d b)) (Fin (fineCount d b)) ℂ :=
  Matrix.of fun p z => gradeTable d b z p.2 p.1

theorem bentTable_map (b : Bool) :
    BankMap (BankWire.code d b) ((BankWire.code d b).tens (BankWire.code d b)) (bentTable d b) := by
  have t1 := (BankMap.id (BankWire.code d b)).unitOutR (d := d)
  have t2 := (BankMap.id (BankWire.code d b)).tens (labelCup_map d b)
  have t3 := (t1.comp t2).assocOut'
  have h := t3.comp ((gradeTableMap_map d b).tens (BankMap.id (BankWire.code d b)))
  refine h.congr ?_
  ext ⟨g, x⟩ z
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, Equiv.prodPUnit_apply, labelCup, gradeTableMap,
    Matrix.of_apply, bentTable, _root_.id]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.univ_unit,
    Finset.sum_singleton]

/-- **The coefficients of the label read on a dual letter**: `x ↦ Σ_z ϑ(z, x, 0) e_z` (`dualHead`). -/
def dualTable (b : Bool) : Matrix (Fin (fineCount d b)) (Fin (fineCount d b)) ℂ :=
  Matrix.of fun x z => gradeTable d b z x (fineZero d b)

theorem dualTable_map (b : Bool) : BankMap (BankWire.code d b) (BankWire.code d b) (dualTable d b) := by
  have h1 := (bentTable_map d b).comp ((labelRow_map d b).tens (BankMap.id (BankWire.code d b)))
  have h := h1.comp (BankMap.id (BankWire.code d b)).unitInL
  refine h.congr ?_
  ext x z
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.punitProd_apply, labelRow, bentTable, Matrix.of_apply, dualTable, _root_.id]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Fintype.univ_unit,
    Finset.sum_singleton]

/-- **The running table of a letter**: the bent table, its letter leg turned by `dualTable` on a dual
letter; `t((g, x), z)` is the coefficient of `MagicUnitary.runOne`. -/
def runTableMap (b du : Bool) : Matrix (Fin (fineCount d b) × Fin (fineCount d b)) (Fin (fineCount d b)) ℂ :=
  if du then ((1 : Matrix (Fin (fineCount d b)) (Fin (fineCount d b)) ℂ) ⊗ₖ dualTable d b) * bentTable d b
  else bentTable d b

theorem runTableMap_map (b du : Bool) :
    BankMap (BankWire.code d b) ((BankWire.code d b).tens (BankWire.code d b)) (runTableMap d b du) := by
  unfold runTableMap
  split_ifs
  · exact (bentTable_map d b).comp ((BankMap.id (BankWire.code d b)).tens (dualTable_map d b))
  · exact bentTable_map d b

theorem runTableMap_apply (b du : Bool) (g x z : Fin (fineCount d b)) :
    runTableMap d b du (g, x) z =
      if du then ∑ y, gradeTable d b y x (fineZero d b) * gradeTable d b z y g else gradeTable d b z x g := by
  unfold runTableMap
  split_ifs
  · simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      dualTable, bentTable, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single g (fun x1 _ hx => by simp [Ne.symm hx]) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · rfl

end SymPlGH.Paper.Section15Steps
