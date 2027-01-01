module

public import SymPlGH.Paper.Section15StepsLiftsPlaces

/-!
# Section 15.11, Lemma 15.45 (10a): the concatenation of strings and the actions at a junction

The concatenation `ε : (𝒩 ⊗ S) ⊗ (𝒩 ⊗ S') → 𝒩 ⊗ S S'` carries `(ξ ⊗ s) ⊗ (η ⊗ s')` to
`((ξ ⊗ s) · η) ⊗ s'`, the right action of `η` on `𝒩 ⊗ S` beside `s'` (`strConcat_eq_submatrix`). Hence:

* `strConcat_balance`: `ε (r(η) ⊗ 1) = ε (1 ⊗ l(η))`, the concatenation balances the two actions;
* `strConcat_mul_balance`: `ε B = ε`, `B` the product over `𝒩`;
* `strConcat_adjLeft`: `ε (l(η) ⊗ 1) = l(η) ε`;
* `strConcat_junction`: for a central `y`, `r_{|S|}(y) ε = ε (r(y) ⊗ 1)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
attribute [default_instance 101] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Concat

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

/-- The concatenation in the coordinates `(𝒩 ⊗ S) ⊗ S'`: the right action of the second list on the
first string, beside the second string. -/
def concatSplit (S S' : List Bool) :
    Matrix ((F.Tup sort × strType q S) × strType q S') ((F.Tup sort × strType q S) × (F.Tup sort × strType q S')) ℂ :=
  Matrix.of fun p r => adjRight F sort (K.strCarrier S) (Pi.single r.2.1 1) p.1 r.1 * if p.2 = r.2.2 then 1 else 0

/-- **The concatenation is the right action of the second list on the first string.** -/
theorem strConcat_eq_submatrix (S S' : List Bool) :
    strConcat K sort S S' = (concatSplit K sort S S').submatrix (strSplit sort S S') id := by
  ext ⟨g, t⟩ ⟨⟨a, s⟩, ⟨b, s'⟩⟩
  simp only [strConcat, strConcatTo, concatSplit, strSplit, adjRight, rightActM, Matrix.of_apply,
    Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    Equiv.prodAssoc_symm_apply, Equiv.cast_refl, Equiv.refl_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : (strAppendEquiv S S' t).2 = s' <;> simp [h]

variable {K sort}

theorem concatSplit_apply (S S' : List Bool) (p : (F.Tup sort × strType q S) × strType q S')
    (r : (F.Tup sort × strType q S) × (F.Tup sort × strType q S')) :
    concatSplit K sort S S' p r =
      adjRight F sort (K.strCarrier S) (Pi.single r.2.1 1) p.1 r.1 * if p.2 = r.2.2 then 1 else 0 := rfl

/-- `Φ (A ⊗ 1)`: a map of the first string, then the concatenation. -/
theorem concatSplit_mul_left (S S' : List Bool) (A : Matrix (F.Tup sort × strType q S) (F.Tup sort × strType q S) ℂ) :
    concatSplit K sort S S' * (A ⊗ₖ (1 : Matrix (F.Tup sort × strType q S') (F.Tup sort × strType q S') ℂ)) =
      Matrix.of fun p r => (adjRight F sort (K.strCarrier S) (Pi.single r.2.1 1) * A :
        Matrix (F.Tup sort × strType q S) (F.Tup sort × strType q S) ℂ) p.1 r.1 *
        if p.2 = r.2.2 then 1 else 0 := by
  ext ⟨q0, s0⟩ ⟨q1, ⟨b, s'⟩⟩
  by_cases h : s0 = s' <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, concatSplit_apply, Matrix.one_apply, h, Finset.sum_mul]

/-- `(A ⊗ 1) Φ`: the concatenation, then a map of `𝒩 ⊗ S` beside `S'`. -/
theorem mul_concatSplit_left (S S' : List Bool) (A : Matrix (F.Tup sort × strType q S) (F.Tup sort × strType q S) ℂ) :
    (A ⊗ₖ (1 : Matrix (strType q S') (strType q S') ℂ)) * concatSplit K sort S S' =
      Matrix.of fun p r => (A * adjRight F sort (K.strCarrier S) (Pi.single r.2.1 1) :
        Matrix (F.Tup sort × strType q S) (F.Tup sort × strType q S) ℂ) p.1 r.1 *
        if p.2 = r.2.2 then 1 else 0 := by
  ext ⟨q0, s0⟩ ⟨q1, ⟨b, s'⟩⟩
  by_cases h : s0 = s' <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, concatSplit_apply, Matrix.one_apply, h, Finset.sum_mul]

/-- `Φ (1 ⊗ l(η))`: the left action on the second string, then the concatenation. -/
theorem concatSplit_mul_adjLeft (S S' : List Bool) (η : F.Tup sort → ℂ) :
    concatSplit K sort S S' * ((1 : Matrix (F.Tup sort × strType q S) (F.Tup sort × strType q S) ℂ) ⊗ₖ
      adjLeft (Y := strType q S') F sort η) =
      Matrix.of fun p r => adjRight F sort (K.strCarrier S) (F.frameProd sort η (Pi.single r.2.1 1)) p.1 r.1 *
        if p.2 = r.2.2 then 1 else 0 := by
  have hexp := (isRightActionOf_adjRight (Y := strType q S) (sort := sort) (K.strCarrier S)).expand
  ext ⟨q0, s0⟩ ⟨q1, ⟨b, s'⟩⟩
  rw [Matrix.of_apply, hexp (F.frameProd sort η (Pi.single b 1))]
  obtain ⟨a, s⟩ := q1
  by_cases h : s0 = s'
  · subst h
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, concatSplit_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, adjLeft, listLeft, leftMulM,
      Matrix.of_apply, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [CodeFamily.frameProd, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  · simp only [Matrix.mul_apply, Fintype.sum_prod_type, concatSplit_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, h, Matrix.of_apply, ite_false, mul_zero, mul_ite, mul_one, ite_mul, zero_mul]
    simp [Finset.sum_ite_eq', h]

theorem strConcat_submatrix_mul {A : Type} [Fintype A] [DecidableEq A] (S S' : List Bool)
    (X : Matrix ((F.Tup sort × strType q S) × (F.Tup sort × strType q S')) A ℂ) :
    strConcat K sort S S' * X = (concatSplit K sort S S' * X).submatrix (strSplit sort S S') id := by
  rw [strConcat_eq_submatrix, Matrix.submatrix_mul _ _ _ id id Function.bijective_id, Matrix.submatrix_id_id]

theorem submatrix_mul_strConcat (S S' : List Bool)
    (X : Matrix ((F.Tup sort × strType q S) × strType q S') ((F.Tup sort × strType q S) × strType q S') ℂ) :
    X.submatrix (strSplit sort S S') (strSplit sort S S') * strConcat K sort S S' =
      (X * concatSplit K sort S S').submatrix (strSplit sort S S') id := by
  rw [strConcat_eq_submatrix, Matrix.submatrix_mul _ _ _ _ id (strSplit sort S S').bijective]

/-- **The concatenation balances the two actions**: `ε (r(η) ⊗ 1) = ε (1 ⊗ l(η))`. -/
theorem strConcat_balance (S S' : List Bool) (η : F.Tup sort → ℂ) :
    strConcat K sort S S' * ((1 : Matrix (F.Tup sort × strType q S) (F.Tup sort × strType q S) ℂ) ⊗ₖ
      adjLeft (Y := strType q S') F sort η) =
    strConcat K sort S S' * (adjRight F sort (K.strCarrier S) η ⊗ₖ
      (1 : Matrix (F.Tup sort × strType q S') (F.Tup sort × strType q S') ℂ)) := by
  rw [strConcat_submatrix_mul, strConcat_submatrix_mul, concatSplit_mul_adjLeft, concatSplit_mul_left]
  congr 1
  ext p r
  simp only [Matrix.of_apply]
  rw [(isRightActionOf_adjRight (Y := strType q S) (sort := sort) (K.strCarrier S)).mul]

/-- **The concatenation commutes with the left action.** -/
theorem strConcat_adjLeft (S S' : List Bool) (η : F.Tup sort → ℂ) :
    strConcat K sort S S' * (adjLeft (Y := strType q S) F sort η ⊗ₖ
      (1 : Matrix (F.Tup sort × strType q S') (F.Tup sort × strType q S') ℂ)) =
    adjLeft (Y := strType q (S ++ S')) F sort η * strConcat K sort S S' := by
  rw [strConcat_submatrix_mul, adjLeft_strSplit, submatrix_mul_strConcat, concatSplit_mul_left,
    mul_concatSplit_left]
  congr 1
  ext p r
  simp only [Matrix.of_apply]
  rw [adjLeft_adjRight_comm]

/-- **The action at the junction after `S` of a central element is its right action on `𝒩 ⊗ S`**,
through the concatenation: `r_{|S|}(y) ε = ε (r(y) ⊗ 1)`. -/
theorem strConcat_junction (S S' : List Bool) (y : F.Tup sort → ℂ)
    (hy : ∀ η, F.frameProd sort y η = F.frameProd sort η y) :
    junctionAction K sort S S' y * strConcat K sort S S' =
    strConcat K sort S S' * (adjRight F sort (K.strCarrier S) y ⊗ₖ
      (1 : Matrix (F.Tup sort × strType q S') (F.Tup sort × strType q S') ℂ)) := by
  have hr := isRightActionOf_adjRight (Y := strType q S) (sort := sort) (K.strCarrier S)
  have e : ∀ b : F.Tup sort, adjRight F sort (K.strCarrier S) y * adjRight F sort (K.strCarrier S) (Pi.single b 1) =
      adjRight F sort (K.strCarrier S) (Pi.single b 1) * adjRight F sort (K.strCarrier S) y := by
    intro b
    rw [← hr.mul, ← hr.mul, hy]
  rw [junctionAction, submatrix_mul_strConcat, strConcat_submatrix_mul, concatSplit_mul_left,
    mul_concatSplit_left]
  simp only [e]

theorem IsLeftActionOf.sum_smul {X : Type} [Fintype X] [DecidableEq X] {lX : (F.Tup sort → ℂ) → Matrix X X ℂ}
    (hl : IsLeftActionOf sort lX) {ι : Type} [Fintype ι] (c : ι → ℂ) (v : ι → F.Tup sort → ℂ) :
    lX (∑ i, c i • v i) = ∑ i, c i • lX (v i) := by
  rw [hl.expand]
  simp_rw [hl.expand (v _)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

/-- **The concatenation vanishes off the product over `𝒩`**: `ε B = ε`. -/
theorem strConcat_mul_balance (S S' : List Bool) :
    strConcat K sort S S' * balanceWith sort (adjRight F sort (K.strCarrier S)) (adjLeft (Y := strType q S') F sort) =
      strConcat K sort S S' := by
  have hl := isLeftActionOf_adjLeft (Y := strType q S') (F := F) (sort := sort)
  have key : ∀ a b : F.Tup sort, strConcat K sort S S' * (adjRight F sort (K.strCarrier S) (Pi.single a 1) ⊗ₖ
      adjLeft (Y := strType q S') F sort (Pi.single b 1)) =
      strConcat K sort S S' * ((1 : Matrix (F.Tup sort × strType q S) (F.Tup sort × strType q S) ℂ) ⊗ₖ
        adjLeft (Y := strType q S') F sort (fun z => F.frameMul sort z (a, b))) := by
    intro a b
    rw [show adjRight F sort (K.strCarrier S) (Pi.single a 1) ⊗ₖ adjLeft (Y := strType q S') F sort (Pi.single b 1) =
        (adjRight F sort (K.strCarrier S) (Pi.single a 1) ⊗ₖ
          (1 : Matrix (F.Tup sort × strType q S') (F.Tup sort × strType q S') ℂ)) *
        ((1 : Matrix (F.Tup sort × strType q S) (F.Tup sort × strType q S) ℂ) ⊗ₖ
          adjLeft (Y := strType q S') F sort (Pi.single b 1)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
      ← Matrix.mul_assoc, ← strConcat_balance, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      ← adjLeft_mul, frameProd_single]
  have hu : ∑ p : F.Tup sort × F.Tup sort, coUnit (F.frameMul sort) (F.frameUnit sort) p •
      (fun z => F.frameMul sort z p) = F.frameUnit sort := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [coUnit_prod]; rfl
  calc strConcat K sort S S' * balanceWith sort (adjRight F sort (K.strCarrier S)) (adjLeft (Y := strType q S') F sort)
      = ∑ p : F.Tup sort × F.Tup sort, coUnit (F.frameMul sort) (F.frameUnit sort) p •
          (strConcat K sort S S' * ((1 : Matrix (F.Tup sort × strType q S) (F.Tup sort × strType q S) ℂ) ⊗ₖ
            adjLeft (Y := strType q S') F sort (fun z => F.frameMul sort z p))) := by
        simp only [balanceWith, Matrix.mul_sum, Matrix.mul_smul, key]
    _ = strConcat K sort S S' * ((1 : Matrix (F.Tup sort × strType q S) (F.Tup sort × strType q S) ℂ) ⊗ₖ
          adjLeft (Y := strType q S') F sort (∑ p : F.Tup sort × F.Tup sort,
            coUnit (F.frameMul sort) (F.frameUnit sort) p • (fun z => F.frameMul sort z p))) := by
        rw [IsLeftActionOf.sum_smul hl, sum_smul_kronecker_right, Matrix.mul_sum]
        simp only [Matrix.mul_smul]
    _ = strConcat K sort S S' := by rw [hu, adjLeft_unit, Matrix.one_kronecker_one, Matrix.mul_one]

end Concat


section Reassoc

variable {X X' Y Y' Z : Type} [Fintype X] [Fintype X'] [Fintype Y] [Fintype Y'] [Fintype Z]
  [DecidableEq X] [DecidableEq X'] [DecidableEq Y] [DecidableEq Y'] [DecidableEq Z]

/-- `P ⊗ (Q ⊗ 1) = ((P ⊗ Q) ⊗ 1)`, reassociated. -/
theorem kron_kron_one_assoc (P : Matrix X X' ℂ) (Q : Matrix Y Y' ℂ) :
    P ⊗ₖ (Q ⊗ₖ (1 : Matrix Z Z ℂ)) =
      ((P ⊗ₖ Q) ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix (Equiv.prodAssoc X Y Z).symm (Equiv.prodAssoc X' Y' Z).symm := by
  ext ⟨x, y, z⟩ ⟨x', y', z'⟩
  simp [mul_assoc]

/-- `(P ⊗ Q) ⊗ 1 = P ⊗ (Q ⊗ 1)`, reassociated. -/
theorem kron_one_kron_assoc (P : Matrix X X' ℂ) (Q : Matrix Y Y' ℂ) :
    (P ⊗ₖ Q) ⊗ₖ (1 : Matrix Z Z ℂ) =
      (P ⊗ₖ (Q ⊗ₖ (1 : Matrix Z Z ℂ))).submatrix (Equiv.prodAssoc X Y Z) (Equiv.prodAssoc X' Y' Z) := by
  ext ⟨⟨x, y⟩, z⟩ ⟨⟨x', y'⟩, z'⟩
  simp [mul_assoc]

theorem submatrix_sum_smul {ι A B A' B' : Type} [Fintype ι] (c : ι → ℂ) (Mi : ι → Matrix A B ℂ) (f : A' → A)
    (g : B' → B) : (∑ i, c i • Mi i).submatrix f g = ∑ i, c i • (Mi i).submatrix f g := by
  ext a b
  simp [Matrix.sum_apply]

end Reassoc

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}

/-- **Lemma 15.45, second statement: the passage of the lift commutes with the action of a realisable
central projection at every junction**: by (L1) the passage through `S S'` is made letter by letter, by
maps that commute with the two actions, and where the lift stands at the junction the element passes
from its one side to the other by the first statement. -/
theorem lift_junctions {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y : PlaceLift (pc := pc) Xo cX) (hL1 : rule_L1 Y) (hL4 : rule_L4 Y) (hR0 : liftPassage_empty_statement Y)
    (y : CodeFamily.Tup (shoreFamily M) sort → ℂ) (hy : RealisableCentralProjection M sort y) (S S' : List Bool) :
    relRule Y (S ++ S') (junctionAction (shoreKindCharts M) sort S S' y) := by
  have hpl := lift_places Y hL4 hR0 y hy
  have hcen : ∀ η, (shoreFamily M).frameProd sort y η = (shoreFamily M).frameProd sort η y := hy.1
  set L := Y.Λ.L
  set A := CodeFamily.Tup (shoreFamily M) sort × strType q S
  set B := CodeFamily.Tup (shoreFamily M) sort × strType q S'
  set ε := strConcat (shoreKindCharts M) sort S S' with hε
  set J := junctionAction (shoreKindCharts M) sort S S' y with hJ
  set ry := adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S) y with hry
  set R := Y.R S
  set R' := Y.R S'
  set R'' := Y.R (S ++ S')
  obtain ⟨hRR, -, hRl, hRr, -⟩ := Y.isPass S
  obtain ⟨-, -, hRl', -, -⟩ := Y.isPass S'
  obtain ⟨hRR'', -, -, -, -⟩ := Y.isPass (S ++ S')
  have hL1' := hL1 S S'
  set F1 := (ε ⊗ₖ (1 : Matrix L L ℂ)).submatrix id (Equiv.prodAssoc A B L).symm with hF1
  set F2 := ((1 : Matrix A A ℂ) ⊗ₖ R').submatrix id (Equiv.prodAssoc A L B) with hF2
  set F3 := (R ⊗ₖ (1 : Matrix B B ℂ)).submatrix id (Equiv.prodAssoc L A B).symm with hF3
  set Dom := liftDom Y S S' with hDom
  -- (i) the right action of `y` on the first string passes the passage through it
  have hRr' : R * ((1 : Matrix L L ℂ) ⊗ₖ ry) = ((1 : Matrix A A ℂ) ⊗ₖ Y.Λ.bim.r y) * R := hRr y
  have hRl'' : R' * (Y.Λ.bim.l y ⊗ₖ (1 : Matrix B B ℂ)) =
      (adjLeft (Y := strType q S') (shoreFamily M) sort y ⊗ₖ (1 : Matrix L L ℂ)) * R' := hRl' y
  have hR_ry : R * ((1 : Matrix L L ℂ) ⊗ₖ ry) = ((1 : Matrix A A ℂ) ⊗ₖ Y.Λ.bim.l y) * R := by
    rw [hRr', hpl]
  have s3 : F3 * ((1 : Matrix L L ℂ) ⊗ₖ (ry ⊗ₖ (1 : Matrix B B ℂ))) =
      (((1 : Matrix A A ℂ) ⊗ₖ Y.Λ.bim.l y) ⊗ₖ (1 : Matrix B B ℂ)) * F3 := by
    rw [hF3, kron_kron_one_assoc, ← Matrix.submatrix_mul _ _ _ _ _ (Equiv.prodAssoc L A B).symm.bijective,
      ← Matrix.mul_kronecker_mul, hR_ry, Matrix.mul_kronecker_mul,
      Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.submatrix_id_id]
  -- (ii) the left action of `y` on the lift passes the passage through the second string
  have s2 : F2 * (((1 : Matrix A A ℂ) ⊗ₖ Y.Λ.bim.l y) ⊗ₖ (1 : Matrix B B ℂ)) =
      ((1 : Matrix A A ℂ) ⊗ₖ (adjLeft (Y := strType q S') (shoreFamily M) sort y ⊗ₖ (1 : Matrix L L ℂ))) * F2 := by
    rw [hF2, kron_one_kron_assoc, ← Matrix.submatrix_mul _ _ _ _ _ (Equiv.prodAssoc A L B).bijective,
      ← Matrix.mul_kronecker_mul, hRl'', Matrix.mul_kronecker_mul,
      Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.submatrix_id_id]
  -- (iii) at the concatenation, the left action on the second string is the action at the junction
  have hεJ : ε * ((1 : Matrix A A ℂ) ⊗ₖ adjLeft (Y := strType q S') (shoreFamily M) sort y) = J * ε := by
    rw [hε, strConcat_balance, hJ, strConcat_junction _ _ y hcen]
  have s1 : F1 * ((1 : Matrix A A ℂ) ⊗ₖ (adjLeft (Y := strType q S') (shoreFamily M) sort y ⊗ₖ (1 : Matrix L L ℂ))) =
      (J ⊗ₖ (1 : Matrix L L ℂ)) * F1 := by
    rw [hF1, kron_kron_one_assoc, ← Matrix.submatrix_mul _ _ _ _ _ (Equiv.prodAssoc A B L).symm.bijective,
      ← Matrix.mul_kronecker_mul, hεJ, Matrix.mul_kronecker_mul,
      Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.submatrix_id_id]
  have s4 : F1 * F2 * F3 * ((1 : Matrix L L ℂ) ⊗ₖ (ry ⊗ₖ (1 : Matrix B B ℂ))) = (J ⊗ₖ (1 : Matrix L L ℂ)) * (F1 * F2 * F3) := by
    rw [Matrix.mul_assoc, s3, ← Matrix.mul_assoc, Matrix.mul_assoc F1, s2, ← Matrix.mul_assoc, s1]
    simp only [Matrix.mul_assoc]
  -- the domain commutes with `1 ⊗ r(y) ⊗ 1`
  have hryc : ∀ η, ry * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S) η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S) η * ry := by
    intro η
    have hr := isRightActionOf_adjRight (Y := strType q S) (sort := sort) ((shoreKindCharts M).strCarrier S)
    rw [hry, ← hr.mul, ← hr.mul, hcen]
  have hDc : ((1 : Matrix L L ℂ) ⊗ₖ (ry ⊗ₖ (1 : Matrix B B ℂ))) * Dom = Dom * ((1 : Matrix L L ℂ) ⊗ₖ (ry ⊗ₖ (1 : Matrix B B ℂ))) := by
    have c1 : ((1 : Matrix L L ℂ) ⊗ₖ ry) * balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q S) (shoreFamily M) sort) =
        balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q S) (shoreFamily M) sort) * ((1 : Matrix L L ℂ) ⊗ₖ ry) :=
      balanceWith_commute_right fun η => (adjLeft_adjRight_comm _ _ _ _ _).symm
    have c2 : (ry ⊗ₖ (1 : Matrix B B ℂ)) * balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S))
        (adjLeft (Y := strType q S') (shoreFamily M) sort) =
        balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S))
          (adjLeft (Y := strType q S') (shoreFamily M) sort) * (ry ⊗ₖ (1 : Matrix B B ℂ)) :=
      balanceWith_commute_left hryc
    have e1 : ((1 : Matrix L L ℂ) ⊗ₖ (ry ⊗ₖ (1 : Matrix B B ℂ))) *
        (balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q S) (shoreFamily M) sort) ⊗ₖ (1 : Matrix B B ℂ)).submatrix
          (Equiv.prodAssoc L A B).symm (Equiv.prodAssoc L A B).symm =
        (balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q S) (shoreFamily M) sort) ⊗ₖ (1 : Matrix B B ℂ)).submatrix
          (Equiv.prodAssoc L A B).symm (Equiv.prodAssoc L A B).symm *
        ((1 : Matrix L L ℂ) ⊗ₖ (ry ⊗ₖ (1 : Matrix B B ℂ))) := by
      rw [kron_kron_one_assoc, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, c1]
    have e2 : ((1 : Matrix L L ℂ) ⊗ₖ (ry ⊗ₖ (1 : Matrix B B ℂ))) *
        ((1 : Matrix L L ℂ) ⊗ₖ balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S))
          (adjLeft (Y := strType q S') (shoreFamily M) sort)) =
        ((1 : Matrix L L ℂ) ⊗ₖ balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S))
          (adjLeft (Y := strType q S') (shoreFamily M) sort)) * ((1 : Matrix L L ℂ) ⊗ₖ (ry ⊗ₖ (1 : Matrix B B ℂ))) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, c2]
    rw [hDom, liftDom, ← Matrix.mul_assoc, e1, Matrix.mul_assoc, e2, ← Matrix.mul_assoc]
  -- the key identity on the domain
  have hQ : F1 * F2 * F3 * Dom = R'' * ((1 : Matrix L L ℂ) ⊗ₖ ε) * Dom := hL1'
  have key : R'' * ((1 : Matrix L L ℂ) ⊗ₖ J) * ((1 : Matrix L L ℂ) ⊗ₖ ε) * Dom =
      (J ⊗ₖ (1 : Matrix L L ℂ)) * R'' * ((1 : Matrix L L ℂ) ⊗ₖ ε) * Dom := by
    calc R'' * ((1 : Matrix L L ℂ) ⊗ₖ J) * ((1 : Matrix L L ℂ) ⊗ₖ ε) * Dom
        = R'' * ((1 : Matrix L L ℂ) ⊗ₖ ε) * (((1 : Matrix L L ℂ) ⊗ₖ (ry ⊗ₖ (1 : Matrix B B ℂ))) * Dom) := by
          rw [Matrix.mul_assoc R'', ← Matrix.mul_kronecker_mul, Matrix.one_mul, hJ,
            strConcat_junction _ _ y hcen, ← hε, ← hry, ← Matrix.one_mul (1 : Matrix L L ℂ), Matrix.mul_kronecker_mul]
          simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = F1 * F2 * F3 * Dom * ((1 : Matrix L L ℂ) ⊗ₖ (ry ⊗ₖ (1 : Matrix B B ℂ))) := by
          rw [hDc, ← Matrix.mul_assoc, hQ]
      _ = (J ⊗ₖ (1 : Matrix L L ℂ)) * (F1 * F2 * F3) * Dom := by
          rw [Matrix.mul_assoc _ Dom, ← hDc, ← Matrix.mul_assoc, s4]
      _ = _ := by rw [Matrix.mul_assoc _ (F1 * F2 * F3), hQ]; simp only [Matrix.mul_assoc]
  -- `(1 ⊗ ε) Dom (1 ⊗ ε^*)` is the product over `𝒩` of the lift and `𝒩 ⊗ S S'`
  have hεD : ((1 : Matrix L L ℂ) ⊗ₖ ε) * Dom * ((1 : Matrix L L ℂ) ⊗ₖ εᴴ) =
      balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q (S ++ S')) (shoreFamily M) sort) := by
    have b1 : ((1 : Matrix L L ℂ) ⊗ₖ ε) *
        (balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q S) (shoreFamily M) sort) ⊗ₖ (1 : Matrix B B ℂ)).submatrix
          (Equiv.prodAssoc L A B).symm (Equiv.prodAssoc L A B).symm =
        balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q (S ++ S')) (shoreFamily M) sort) *
          ((1 : Matrix L L ℂ) ⊗ₖ ε) := by
      have b1p : ∀ a b : CodeFamily.Tup (shoreFamily M) sort, ((1 : Matrix L L ℂ) ⊗ₖ ε) *
          ((Y.Λ.bim.r (Pi.single a 1) ⊗ₖ adjLeft (Y := strType q S) (shoreFamily M) sort (Pi.single b 1)) ⊗ₖ
            (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc L A B).symm (Equiv.prodAssoc L A B).symm =
          (Y.Λ.bim.r (Pi.single a 1) ⊗ₖ adjLeft (Y := strType q (S ++ S')) (shoreFamily M) sort (Pi.single b 1)) *
            ((1 : Matrix L L ℂ) ⊗ₖ ε) := by
        intro a b
        rw [← kron_kron_one_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          Matrix.mul_one, hε, strConcat_adjLeft]
      simp only [balanceWith, sum_smul_kronecker_left, submatrix_sum_smul, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul, b1p]
    rw [hDom, liftDom, ← Matrix.mul_assoc, b1, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc ε, hε, strConcat_mul_balance, strConcatTo_coisometry]
    simp only [Matrix.mul_one, Matrix.one_kronecker_one]
  -- conclusion
  have hJB : ((1 : Matrix L L ℂ) ⊗ₖ J) *
      balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q (S ++ S')) (shoreFamily M) sort) =
      balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q (S ++ S')) (shoreFamily M) sort) *
        ((1 : Matrix L L ℂ) ⊗ₖ J) :=
    balanceWith_commute_right fun η => junctionAction_adjLeft_comm _ _ S S' y η
  have hRB : R'' * balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q (S ++ S')) (shoreFamily M) sort) = R'' :=
    mul_balance_of_gram R'' _ hRR'' (balanceWith_idem Y.Λ.bim.isRightActionOf isLeftActionOf_adjLeft)
  show R'' * ((1 : Matrix L L ℂ) ⊗ₖ J) = (J ⊗ₖ (1 : Matrix L L ℂ)) * R''
  calc R'' * ((1 : Matrix L L ℂ) ⊗ₖ J)
      = R'' * ((1 : Matrix L L ℂ) ⊗ₖ J) *
          balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q (S ++ S')) (shoreFamily M) sort) := by
        rw [Matrix.mul_assoc, hJB, ← Matrix.mul_assoc, hRB]
    _ = R'' * ((1 : Matrix L L ℂ) ⊗ₖ J) * ((1 : Matrix L L ℂ) ⊗ₖ ε) * Dom * ((1 : Matrix L L ℂ) ⊗ₖ εᴴ) := by
        rw [← hεD]; simp only [Matrix.mul_assoc]
    _ = (J ⊗ₖ (1 : Matrix L L ℂ)) * R'' * ((1 : Matrix L L ℂ) ⊗ₖ ε) * Dom * ((1 : Matrix L L ℂ) ⊗ₖ εᴴ) := by
        rw [key]
    _ = (J ⊗ₖ (1 : Matrix L L ℂ)) * R'' := by
        rw [Matrix.mul_assoc _ _ Dom, Matrix.mul_assoc, Matrix.mul_assoc, hεD, hRB]

end Shores

end SymPlGH.Paper.Section15Steps
