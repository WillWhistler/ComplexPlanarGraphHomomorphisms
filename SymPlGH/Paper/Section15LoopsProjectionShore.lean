module

public import SymPlGH.Paper.Section15LoopsDoubledProduct
public import SymPlGH.Paper.Section15StepsSymmetryStrings
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramBank

@[expose] public section

/-!
# Section 15.12, Step 4 (Lemma 15.64) and Lemma 15.67(a): the loops, the centre and the pairs of loops

On the doubled wire `𝖢` (the string `[(b, false), (!b, false)]` with the product `m` of
`Section15LoopsDoubledProduct`; `b = true` is `F_R F_L`), the passage `c` of `𝖢` through `𝖢` is made of the passages
of Step 1 letter by letter, and `x ◁ y = m c (y ⊗ x)`. Let `Q` be the part of grade zero of the string, whose range
is the grade-zero algebra `𝔅`, `λ = m (Q ⊗ 1)` the left multiplication by `𝔅`, `A = λ*`, `𝔴 = A 𝟙` the cup,
`B x = Σ 𝔴₁ ⊗ (x ◁ 𝔴₂)` and `U = 𝟙* ⊗ 1`. The unit laws of `m` and the passages of the vectors `𝟙` give
`U A = U B = 1` and `A 𝟙 = B 𝟙`; all these maps are realisable. So, by the projection onto the equalizer of two maps
of finite type, `A* A = B* B = t` for a positive number `t`, and the map of Step 4 ("Loops")

  `Λ x = t⁻¹ λ B x = t⁻¹ Σ 𝔴₁ (x ◁ 𝔴₂)`

is a realisable orthogonal projection that fixes `𝟙`, onto the space of the `x` with `A x = B x`.

The projections `Λ` and `Q` commute (they fix the common nonzero vector `𝟙`), and the centre `Z = Q Λ` is a
realisable orthogonal projection below the part of grade zero that fixes `𝟙`. On the string `𝖢 𝖢` the projection
`Λ ⊗ Λ` and the part of grade zero `P₄` commute likewise, and `E_J = P₄ (Λ ⊗ Λ)` is a realisable orthogonal
projection below the part of grade zero that fixes `𝟙`: the projection of the object `J` of the pairs of loops for
`b = true`, and of `J′`, with the two letters of the doubled wire in the other order, for `b = false`
(Lemmas 15.65, 15.67(a)). These are exactly the inputs of an object of grade zero of the kind (O2).

* `loopCross`, `loopCross_passed_ones`, `loopCross_wire_ones`, `bankMap_loopCross`: the passage `c`.
* `loopLam`, `loopLeft`, `loopCup`, `loopRightMul`, `loopRight`, `loopUnitRow`: `λ`, `A`, `𝔴`, `x ◁ y`, `B`, `U`.
* `loopProj`, `loopProj_spec`: **the projection `Λ` of the loops** (Step 4).
* `centreProj`, `centreProj_spec`: **the projection of the centre** `Z = Q Λ`.
* `pairLoopsProj`, `pairLoopsProj_spec`: **the projection of the pairs of loops** `E_J = P₄ (Λ ⊗ Λ)` (`J` for `b = true`,
  `J′` for `b = false`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-! ### Finite type and realisability of the endomorphisms of a string -/

/-- **A realisable endomorphism of a string has its positive powers on finitely many rays.** -/
theorem finitePowerRays_of_bankMap {L : List FineLetter} {G : Matrix (stringWire d L) (stringWire d L) ℂ}
    (h : BankMap (BankWire.string d L) (BankWire.string d L) G) : FinitePowerRays G := by
  obtain ⟨c, hc, hm⟩ := h
  have hr := SymPlGH.Evaluation.Odd.Codes.finitePowerRays_of_mem_bank X.palette (stringChart_isometry d L)
    (X.finite _) hm
  have h' := SymPlGH.Evaluation.Odd.finitePowerRays_smul c⁻¹ hr
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h'

/-- **A realisable idempotent of a string, up to a scalar, is realisable.** -/
theorem mem_of_bankMap_idem {L : List FineLetter} {E : Matrix (stringWire d L) (stringWire d L) ℂ}
    (h : BankMap (BankWire.string d L) (BankWire.string d L) E) (idem : E * E = E) (ne : E ≠ 0) :
    E ∈ X.palette.currentCodeMapBank (stringWord d L) (stringWord d L) 0 0 (stringChart d L) (stringChart d L) :=
  X.palette.currentCodeMapBank_of_scaled_idem (stringChart_isometry d L) h idem ne

theorem bankMap_gradeZeroProj (L : List FineLetter) :
    BankMap (BankWire.string d L) (BankWire.string d L) (gradeZeroProj d L) :=
  BankMap.of_mem (gradeZeroProj_actual d L)

theorem gradeZeroProj_isOrth (L : List FineLetter) : IsOrthProjection (gradeZeroProj d L) :=
  ⟨gradeZeroProj_idem d L, gradeZeroProj_herm d L⟩

theorem gradeZeroProj_row_sum (L : List FineLetter) (y : stringWire d L) : ∑ x, gradeZeroProj d L y x = 1 := by
  have h := congrFun (gradeZeroProj_ones d L) y
  simpa [Matrix.mulVec, dotProduct] using h

theorem stringOnes_ne' (L : List FineLetter) : (fun _ : stringWire d L => (1 : ℂ)) ≠ 0 := stringOnes_ne d L

/-! ### The passage of the doubled wire through itself -/

/-- **The passage `c` of the doubled wire through itself**, letter by letter by the passages of Step 1:
`c (y ⊗ x) = Σ c((x', y'), (y, x)) x' ⊗ y'`. -/
abbrev loopCross (b : Bool) :
    Matrix (stringWire d (loopWord b) × stringWire d (loopWord b))
      (stringWire d (loopWord b) × stringWire d (loopWord b)) ℂ :=
  stringPass d (stringWireA d (loopWord b)).pass (loopWord b)

/-- **The passed `𝟙` is carried across**: `c (𝟙 ⊗ x) = x ⊗ 𝟙`. -/
theorem loopCross_passed_ones (b : Bool) (x' y' x : stringWire d (loopWord b)) :
    ∑ y, loopCross d b (x', y') (y, x) = if x' = x then 1 else 0 := by
  have h := (stringWireA d (loopWord b)).stringPass_rowSum (loopWord b) y'
  have e := congrFun (congrFun h x') x
  rw [Matrix.sum_apply] at e
  exact e.trans (Matrix.one_apply)

/-- **The crossed `𝟙` is transparent**: `c (y ⊗ 𝟙) = 𝟙 ⊗ y`. -/
theorem loopCross_wire_ones (b : Bool) (x' y' y : stringWire d (loopWord b)) :
    ∑ x, loopCross d b (x', y') (y, x) = if y' = y then 1 else 0 := by
  have h := (stringWireA d (loopWord b)).stringPass_transparent (loopWord b)
    (fun l _ => stringWireA_ones d (loopWord b) l.1) y' y
  have e := congrFun h x'
  simp only [Matrix.mulVec, dotProduct, passageBlock, mul_one] at e
  refine e.trans ?_
  split_ifs <;> rfl

theorem bankMap_loopCross (b : Bool) :
    BankMap ((BankWire.string d (loopWord b)).tens (BankWire.string d (loopWord b)))
      ((BankWire.string d (loopWord b)).tens (BankWire.string d (loopWord b))) (loopCross d b) :=
  BankMap.of_mem ((stringWireA d (loopWord b)).stringPass_mem (loopWord b))

/-! ### The two maps of Step 4 -/

/-- **The left multiplication by the grade-zero algebra**, `λ = m (Q ⊗ 1)`. -/
def loopLam (b : Bool) : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b) × stringWire d (loopWord b)) ℂ :=
  loopMul d b * (gradeZeroProj d (loopWord b) ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ))

/-- **The map `A = λ*`.** -/
def loopLeft (b : Bool) : Matrix (stringWire d (loopWord b) × stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ :=
  (loopLam d b)ᴴ

/-- **The cup `𝔴 = A 𝟙 = λ* 𝟙`** of the grade-zero algebra. -/
def loopCup (b : Bool) : stringWire d (loopWord b) × stringWire d (loopWord b) → ℂ :=
  loopLeft d b *ᵥ fun _ => 1

/-- **The product on the right after the passage**, `y ⊗ x ↦ x ◁ y = m c (y ⊗ x)`. -/
def loopRightMul (b : Bool) :
    Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b) × stringWire d (loopWord b)) ℂ :=
  loopMul d b * loopCross d b

/-- **The map `B x = Σ 𝔴₁ ⊗ (x ◁ 𝔴₂)`.** -/
def loopRight (b : Bool) : Matrix (stringWire d (loopWord b) × stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ :=
  Matrix.of fun k x => ∑ y, loopCup d b (k.1, y) * loopRightMul d b k.2 (y, x)

/-- **The map `U = 𝟙* ⊗ 1`.** -/
def loopUnitRow (b : Bool) :
    Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b) × stringWire d (loopWord b)) ℂ :=
  Matrix.of fun z p => if p.2 = z then 1 else 0

theorem loopLam_sum (b : Bool) (x z : stringWire d (loopWord b)) :
    ∑ y, loopLam d b x (y, z) = if x = z then 1 else 0 := by
  have e : ∀ y, loopLam d b x (y, z) = ∑ y', loopMul d b x (y', z) * gradeZeroProj d (loopWord b) y' y := by
    intro y
    simp only [loopLam, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Finset.sum_eq_single z (fun w _ hw => by simp [hw]) (by simp)]
    simp
  simp only [e]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, gradeZeroProj_row_sum, mul_one]
  exact loopMul_left_unit d b x z

theorem loopUnitRow_left (b : Bool) : loopUnitRow d b * loopLeft d b = 1 := by
  ext z x
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [loopUnitRow, Matrix.of_apply]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single z (fun w _ hw => Finset.sum_eq_zero fun y _ => by simp [hw]) (by simp)]
  simp only [↓reduceIte, ite_true, one_mul, loopLeft, Matrix.conjTranspose_apply]
  rw [← star_sum, loopLam_sum, Matrix.one_apply]
  by_cases h : x = z
  · subst h; simp
  · simp [h, Ne.symm h]

theorem loopCup_sum (b : Bool) (y' : stringWire d (loopWord b)) : ∑ y, loopCup d b (y, y') = 1 := by
  have h := congrFun (congrFun (loopUnitRow_left d b) y')
  simp only [loopCup, Matrix.mulVec, dotProduct, mul_one]
  rw [Finset.sum_comm]
  have e : ∀ x, ∑ y, loopLeft d b (y, y') x = (loopUnitRow d b * loopLeft d b) y' x := by
    intro x
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [loopUnitRow, Matrix.of_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single y' (fun w _ hw => by simp [hw]) (by simp)]
    simp
  simp only [e, loopUnitRow_left, Matrix.one_apply]
  simp

theorem loopRightMul_sum_left (b : Bool) (z x : stringWire d (loopWord b)) :
    ∑ y, loopRightMul d b z (y, x) = if z = x then 1 else 0 := by
  simp only [loopRightMul, Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  simp only [loopCross_passed_ones, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact loopMul_right_unit d b z x

theorem loopRightMul_sum_right (b : Bool) (z y : stringWire d (loopWord b)) :
    ∑ x, loopRightMul d b z (y, x) = if z = y then 1 else 0 := by
  simp only [loopRightMul, Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  simp only [loopCross_wire_ones, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact loopMul_left_unit d b z y

theorem loopUnitRow_right (b : Bool) : loopUnitRow d b * loopRight d b = 1 := by
  ext z x
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [loopUnitRow, loopRight, Matrix.of_apply]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single z (fun w _ hw => Finset.sum_eq_zero fun y _ => by simp [hw]) (by simp)]
  simp only [↓reduceIte, ite_true, one_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, loopCup_sum, one_mul]
  rw [loopRightMul_sum_left, Matrix.one_apply]

theorem loopLeft_ones_eq (b : Bool) : loopLeft d b *ᵥ (fun _ => 1) = loopRight d b *ᵥ (fun _ => 1) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, mul_one, loopRight, Matrix.of_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, loopRightMul_sum_right, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true, loopCup, Matrix.mulVec, dotProduct, mul_one]

/-! ### Realisability of the two maps -/

theorem bankMap_loopLeft (b : Bool) :
    BankMap (BankWire.string d (loopWord b))
      ((BankWire.string d (loopWord b)).tens (BankWire.string d (loopWord b))) (loopLeft d b) :=
  (((bankMap_gradeZeroProj d (loopWord b)).tens (BankMap.id (BankWire.string d (loopWord b)))).comp
    (bankMap_loopMul d b)).adj

theorem bankMap_loopCupCol (b : Bool) :
    BankMap (BankWire.unit d) ((BankWire.string d (loopWord b)).tens (BankWire.string d (loopWord b)))
      (Matrix.of fun k (_ : Unit) => loopCup d b k) := by
  refine ((bankMap_stringOnes d (loopWord b)).comp (bankMap_loopLeft d b)).congr ?_
  ext k ⟨⟩
  simp [loopCup, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem bankMap_loopRightMul (b : Bool) :
    BankMap ((BankWire.string d (loopWord b)).tens (BankWire.string d (loopWord b)))
      (BankWire.string d (loopWord b)) (loopRightMul d b) :=
  (bankMap_loopCross d b).comp (bankMap_loopMul d b)

theorem bankMap_loopRight (b : Bool) :
    BankMap (BankWire.string d (loopWord b))
      ((BankWire.string d (loopWord b)).tens (BankWire.string d (loopWord b))) (loopRight d b) := by
  set W := BankWire.string d (loopWord b)
  have u0 := (BankMap.id W).unitOutL (d := d)
  have u1 := (bankMap_loopCupCol d b).tens (BankMap.id W)
  have u2 := (BankMap.id (W.tens (W.tens W))).assocIn'
  have u3 := (BankMap.id W).tens (bankMap_loopRightMul d b)
  refine (((u0.comp u1).comp u2).comp u3).congr ?_
  ext ⟨k₁, k₂⟩ x
  simp [loopRight, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Matrix.submatrix_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single x (fun w _ hw => by simp [hw]) (by simp)]
  rw [Finset.sum_eq_single k₁ (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
  rw [Finset.sum_eq_single y (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
  simp only [and_self, ite_true, ↓reduceIte]
  ring

theorem bankMap_loopUnitRow (b : Bool) :
    BankMap ((BankWire.string d (loopWord b)).tens (BankWire.string d (loopWord b)))
      (BankWire.string d (loopWord b)) (loopUnitRow d b) := by
  set W := BankWire.string d (loopWord b)
  have v1 := (bankMap_stringOnes d (loopWord b)).adj.tens (BankMap.id W)
  have v2 := (BankMap.id W).unitInL (d := d)
  refine (v1.comp v2).congr ?_
  ext z ⟨y, x⟩
  simp [loopUnitRow, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Matrix.submatrix_apply, eq_comm]
  split_ifs <;> simp

/-! ### The projection of the loops -/

theorem loop_exists (b : Bool) :
    ∃ t : ℝ, 0 < t ∧ (loopLeft d b)ᴴ * loopLeft d b = (t : ℂ) • 1 ∧ (loopRight d b)ᴴ * loopRight d b = (t : ℂ) • 1 ∧
      IsOrthProjection ((t : ℂ)⁻¹ • ((loopLeft d b)ᴴ * loopRight d b)) ∧
      ((t : ℂ)⁻¹ • ((loopLeft d b)ᴴ * loopRight d b)) *ᵥ (fun _ => 1) = (fun _ => 1) ∧
      (∀ x, ((t : ℂ)⁻¹ • ((loopLeft d b)ᴴ * loopRight d b)) *ᵥ x = x ↔ loopLeft d b *ᵥ x = loopRight d b *ᵥ x) ∧
      (t : ℂ)⁻¹ • ((loopLeft d b)ᴴ * loopRight d b) =
        ((t : ℂ) ^ 2)⁻¹ • ((loopLeft d b)ᴴ * loopRight d b * (loopRight d b)ᴴ * loopLeft d b) := by
  have hA := bankMap_loopLeft d b
  have hB := bankMap_loopRight d b
  exact twoMaps_projection (loopLeft d b) (loopRight d b) (loopUnitRow d b) (loopUnitRow_left d b)
    (loopUnitRow_right d b) (stringOnes_ne' d _) (loopLeft_ones_eq d b)
    (finitePowerRays_of_bankMap d (hA.comp hA.adj))
    (finitePowerRays_of_bankMap d (hB.comp hB.adj))
    (finitePowerRays_of_bankMap d ((((hA.comp hB.adj).comp hB).comp hA.adj).congr (by simp only [Matrix.mul_assoc])))

/-- The number `t` with `A* A = B* B = t`. -/
def loopScale (b : Bool) : ℝ := (loop_exists d b).choose

/-- **The projection `Λ` of the loops** (Step 4): `Λ x = t⁻¹ λ B x = t⁻¹ Σ 𝔴₁ (x ◁ 𝔴₂)`. -/
def loopProj (b : Bool) : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ :=
  ((loopScale d b : ℝ) : ℂ)⁻¹ • ((loopLeft d b)ᴴ * loopRight d b)

theorem loopProj_eq (b : Bool) :
    loopProj d b = ((loopScale d b : ℝ) : ℂ)⁻¹ • (loopLam d b * loopRight d b) := by
  rw [loopProj, loopLeft, Matrix.conjTranspose_conjTranspose]

/-- **Step 4, "Loops": the projection of the loops.** `Λ = t⁻¹ A* B`, `t > 0` with `A* A = B* B = t`, is a realisable
orthogonal projection on the doubled wire that fixes `𝟙`; its range is the equalizer `{x | A x = B x}`; and
`Λ = t⁻² A* B B* A`. -/
theorem loopProj_spec (b : Bool) :
    0 < loopScale d b ∧ (loopLeft d b)ᴴ * loopLeft d b = ((loopScale d b : ℝ) : ℂ) • 1 ∧
      (loopRight d b)ᴴ * loopRight d b = ((loopScale d b : ℝ) : ℂ) • 1 ∧
      IsOrthProjection (loopProj d b) ∧ loopProj d b *ᵥ (fun _ => 1) = (fun _ => 1) ∧
      (∀ x, loopProj d b *ᵥ x = x ↔ loopLeft d b *ᵥ x = loopRight d b *ᵥ x) ∧
      loopProj d b = ((((loopScale d b : ℝ) : ℂ)) ^ 2)⁻¹ •
        ((loopLeft d b)ᴴ * loopRight d b * (loopRight d b)ᴴ * loopLeft d b) ∧
      loopProj d b ∈ X.palette.currentCodeMapBank (stringWord d (loopWord b)) (stringWord d (loopWord b)) 0 0
        (stringChart d (loopWord b)) (stringChart d (loopWord b)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := (loop_exists d b).choose_spec
  refine ⟨h0, h1, h2, h3, h4, h5, h6, ?_⟩
  have hb : BankMap (BankWire.string d (loopWord b)) (BankWire.string d (loopWord b)) (loopProj d b) :=
    ((bankMap_loopRight d b).comp (bankMap_loopLeft d b).adj).smul
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr h0.ne'))
  refine mem_of_bankMap_idem d hb h3.idempotent ?_
  intro hz
  have h4' : loopProj d b *ᵥ (fun _ => 1) = fun _ => 1 := h4
  apply stringOnes_ne' d (loopWord b)
  rw [← h4', hz, Matrix.zero_mulVec]

theorem bankMap_loopProj (b : Bool) :
    BankMap (BankWire.string d (loopWord b)) (BankWire.string d (loopWord b)) (loopProj d b) :=
  BankMap.of_mem (loopProj_spec d b).2.2.2.2.2.2.2

/-! ### The centre -/

theorem loopProj_comm (b : Bool) :
    loopProj d b * gradeZeroProj d (loopWord b) = gradeZeroProj d (loopWord b) * loopProj d b := by
  have hP := (loopProj_spec d b).2.2.2.1
  have hP1 := (loopProj_spec d b).2.2.2.2.1
  have hB := bankMap_loopProj d b
  exact commute_of_common_fixed hP (gradeZeroProj_isOrth d _)
    (finitePowerRays_of_bankMap d (((hB.comp (bankMap_gradeZeroProj d _)).comp hB).congr
      (by simp only [Matrix.mul_assoc]))) (stringOnes_ne' d _) hP1
    (gradeZeroProj_ones d _)

/-- **The projection of the centre** `Z = Q Λ`: the loops of grade zero. -/
def centreProj (b : Bool) : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ :=
  gradeZeroProj d (loopWord b) * loopProj d b

/-- **The centre is an object of grade zero of the kind (O2)** (Lemma 15.67(a)): `Z = Q Λ` is a realisable orthogonal
projection below the part of grade zero of the doubled wire that fixes `𝟙`. -/
theorem centreProj_spec (b : Bool) :
    (centreProj d b)ᴴ = centreProj d b ∧ centreProj d b * centreProj d b = centreProj d b ∧
      gradeZeroProj d (loopWord b) * centreProj d b = centreProj d b ∧
      centreProj d b ∈ X.palette.currentCodeMapBank (stringWord d (loopWord b)) (stringWord d (loopWord b)) 0 0
        (stringChart d (loopWord b)) (stringChart d (loopWord b)) ∧
      centreProj d b *ᵥ (fun _ => 1) = (fun _ => 1) := by
  have hP := (loopProj_spec d b).2.2.2.1
  have hQ := gradeZeroProj_isOrth d (loopWord b)
  have hc := loopProj_comm d b
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [centreProj, Matrix.conjTranspose_mul, hP.hermitian, hQ.hermitian, hc]
  · rw [centreProj]
    calc gradeZeroProj d (loopWord b) * loopProj d b * (gradeZeroProj d (loopWord b) * loopProj d b)
        = gradeZeroProj d (loopWord b) * (loopProj d b * gradeZeroProj d (loopWord b)) * loopProj d b := by
          simp only [Matrix.mul_assoc]
      _ = gradeZeroProj d (loopWord b) * loopProj d b := by
          rw [hc, ← Matrix.mul_assoc, hQ.idempotent, Matrix.mul_assoc, hP.idempotent]
  · rw [centreProj, ← Matrix.mul_assoc, hQ.idempotent]
  · exact X.palette.currentCodeMapBank_series (by convert stringChart_isometry d (loopWord b))
      (loopProj_spec d b).2.2.2.2.2.2.2
      (gradeZeroProj_actual d _)
  · rw [centreProj, ← Matrix.mulVec_mulVec, (loopProj_spec d b).2.2.2.2.1, gradeZeroProj_ones]

/-! ### The pairs of loops -/

/-- The projection `Λ ⊗ Λ` on the string `𝖢 𝖢`. -/
def loopPairProj (b : Bool) :
    Matrix (stringWire d (loopWord b ++ loopWord b)) (stringWire d (loopWord b ++ loopWord b)) ℂ :=
  (loopProj d b ⊗ₖ loopProj d b).submatrix (stringAppendEquiv d (loopWord b) (loopWord b))
    (stringAppendEquiv d (loopWord b) (loopWord b))

theorem loopPairProj_isOrth (b : Bool) : IsOrthProjection (loopPairProj d b) := by
  have h := ((loopProj_spec d b).2.2.2.1).kronecker ((loopProj_spec d b).2.2.2.1)
  refine ⟨?_, ?_⟩
  · rw [loopPairProj, Matrix.submatrix_mul_equiv, h.idempotent]
  · rw [loopPairProj, Matrix.conjTranspose_submatrix, h.hermitian]

theorem loopPairProj_ones (b : Bool) : loopPairProj d b *ᵥ (fun _ => 1) = (fun _ => 1) := by
  have h1 := (loopProj_spec d b).2.2.2.2.1
  funext t
  rw [loopPairProj, Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_apply]
  have e : (loopProj d b ⊗ₖ loopProj d b) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
    funext p
    have hA := congrFun h1 p.1
    have hB := congrFun h1 p.2
    simp only [Matrix.mulVec, dotProduct, mul_one] at hA hB ⊢
    rw [Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hA, hB, one_mul]
  show ((loopProj d b ⊗ₖ loopProj d b) *ᵥ (fun _ => (1 : ℂ))) _ = 1
  rw [e]

theorem bankMap_loopPairProj (b : Bool) :
    BankMap (BankWire.string d (loopWord b ++ loopWord b)) (BankWire.string d (loopWord b ++ loopWord b))
      (loopPairProj d b) :=
  bankMap_juxt d (bankMap_loopProj d b) (bankMap_loopProj d b)

theorem loopPairProj_comm (b : Bool) :
    loopPairProj d b * gradeZeroProj d (loopWord b ++ loopWord b) =
      gradeZeroProj d (loopWord b ++ loopWord b) * loopPairProj d b := by
  have hB := bankMap_loopPairProj d b
  exact commute_of_common_fixed (loopPairProj_isOrth d b) (gradeZeroProj_isOrth d _)
    (finitePowerRays_of_bankMap d (((hB.comp (bankMap_gradeZeroProj d _)).comp hB).congr
      (by simp only [Matrix.mul_assoc]))) (stringOnes_ne' d _)
    (loopPairProj_ones d b) (gradeZeroProj_ones d _)

/-- **The projection of the pairs of loops** `E_J = P₄ (Λ ⊗ Λ)` on the string `𝖢 𝖢`: the object `J` for `b = true`,
and `J′`, with the two letters of the doubled wire in the other order, for `b = false`. -/
def pairLoopsProj (b : Bool) :
    Matrix (stringWire d (loopWord b ++ loopWord b)) (stringWire d (loopWord b ++ loopWord b)) ℂ :=
  gradeZeroProj d (loopWord b ++ loopWord b) * loopPairProj d b

/-- **The pairs of loops are an object of grade zero of the kind (O2)** (Lemmas 15.65, 15.67(a)): `E_J = P₄ (Λ ⊗ Λ)`
is a realisable orthogonal projection below the part of grade zero of the string `𝖢 𝖢` that fixes `𝟙`. -/
theorem pairLoopsProj_spec (b : Bool) :
    (pairLoopsProj d b)ᴴ = pairLoopsProj d b ∧ pairLoopsProj d b * pairLoopsProj d b = pairLoopsProj d b ∧
      gradeZeroProj d (loopWord b ++ loopWord b) * pairLoopsProj d b = pairLoopsProj d b ∧
      pairLoopsProj d b ∈ X.palette.currentCodeMapBank (stringWord d (loopWord b ++ loopWord b))
        (stringWord d (loopWord b ++ loopWord b)) 0 0 (stringChart d (loopWord b ++ loopWord b))
        (stringChart d (loopWord b ++ loopWord b)) ∧
      pairLoopsProj d b *ᵥ (fun _ => 1) = (fun _ => 1) := by
  have hP := loopPairProj_isOrth d b
  have hQ := gradeZeroProj_isOrth d (loopWord b ++ loopWord b)
  have hc := loopPairProj_comm d b
  have hfix : pairLoopsProj d b *ᵥ (fun _ => 1) = (fun _ => 1) := by
    rw [pairLoopsProj, ← Matrix.mulVec_mulVec, loopPairProj_ones, gradeZeroProj_ones]
  have hidem : pairLoopsProj d b * pairLoopsProj d b = pairLoopsProj d b := by
    rw [pairLoopsProj]
    calc gradeZeroProj d _ * loopPairProj d b * (gradeZeroProj d _ * loopPairProj d b)
        = gradeZeroProj d _ * (loopPairProj d b * gradeZeroProj d _) * loopPairProj d b := by
          simp only [Matrix.mul_assoc]
      _ = gradeZeroProj d _ * loopPairProj d b := by
          rw [hc, ← Matrix.mul_assoc, hQ.idempotent, Matrix.mul_assoc, hP.idempotent]
  refine ⟨?_, hidem, ?_, ?_, hfix⟩
  · rw [pairLoopsProj, Matrix.conjTranspose_mul, hP.hermitian, hQ.hermitian, hc]
  · rw [pairLoopsProj, ← Matrix.mul_assoc, hQ.idempotent]
  · refine mem_of_bankMap_idem d ((bankMap_loopPairProj d b).comp (bankMap_gradeZeroProj d _)) hidem ?_
    intro hz
    apply stringOnes_ne' d (loopWord b ++ loopWord b)
    rw [← hfix, hz, Matrix.zero_mulVec]

end SymPlGH.Paper.Section15Steps
