module

public import SymPlGH.Paper.Section15LoopsDoubledProduct
public import SymPlGH.Paper.Section15StepsSymmetryPassages

@[expose] public section

/-!
# Lemma 15.65 ((5a) pairs of loops): the product of pairs on the string `𝖢 𝖢`

On the doubled wire `𝖢` (the string `[(b, false), (!b, false)]` with the product `m` of
`Section15LoopsDoubledProduct`), the string `𝖢 𝖢` carries the **product of pairs**

  `(x₁ ⊗ y₁) (x₂ ⊗ y₂) = x₂ x₁ ⊗ y₁ y₂`,

the letter `x₂` being carried in front of the pair `x₁ ⊗ y₁` by the passage of the string `𝖢 𝖢` through `𝖢`, before
the two products of `𝖢` are formed. The vector `𝟙` of `𝖢 𝖢` is a unit for it on both sides: the passage carries
the passed `𝟙` across and is transparent for the crossed `𝟙`, and `𝟙` is a unit of `m`.

* `pairSplit`: the coordinates of `𝖢 𝖢` as pairs of coordinates of `𝖢`;
* `pairsMul`: **the product of pairs** `v`;
* `stringCross_passed_ones`, `stringCross_wire_ones`: the passage of a string through a string carries the passed
  `𝟙` across and is transparent for the crossed `𝟙`;
* `pairsMul_left_unit`, `pairsMul_right_unit`: **`𝟙` is a unit of the product of pairs**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-! ### The passage of a string through a string and the vectors `𝟙` -/

/-- **The passed `𝟙` is carried across**: `c_{A,L} (𝟙 ⊗ x) = x ⊗ 𝟙`. -/
theorem stringCross_passed_ones (A L : List FineLetter) (x' : stringWire d L) (r : stringWire d A)
    (x : stringWire d L) :
    ∑ a, stringCross d A L (x', r) (a, x) = if x' = x then 1 else 0 := by
  have h := (stringWireA d L).stringPass_rowSum A r
  have e := congrFun (congrFun h x') x
  simp only [Matrix.sum_apply, Finset.sum_apply, passageBlock] at e
  rw [stringCross, e, Matrix.one_apply]

/-- **The crossed `𝟙` is transparent**: `c_{A,L} (a ⊗ 𝟙) = 𝟙 ⊗ a`. -/
theorem stringCross_wire_ones (A L : List FineLetter) (x' : stringWire d L) (r a : stringWire d A) :
    ∑ x, stringCross d A L (x', r) (a, x) = if r = a then 1 else 0 := by
  have h := (stringWireA d L).stringPass_transparent A (fun l _ => stringWireA_ones d L l.1) r a
  have e := congrFun h x'
  simp only [Matrix.mulVec, dotProduct, passageBlock, mul_one] at e
  rw [stringCross, e]
  split_ifs <;> rfl

/-! ### The product of pairs -/

/-- The string `𝖢 𝖢` of the pairs. -/
abbrev pairWord (b : Bool) : List FineLetter := loopWord b ++ loopWord b

/-- **The coordinates of `𝖢 𝖢`** as pairs of coordinates of `𝖢`. -/
def pairSplit (b : Bool) : stringWire d (pairWord b) ≃ stringWire d (loopWord b) × stringWire d (loopWord b) :=
  stringAppendEquiv d (loopWord b) (loopWord b)

/-- **The product of pairs** `v((x₁ ⊗ y₁) ⊗ (x₂ ⊗ y₂)) = x₂ x₁ ⊗ y₁ y₂`: the pair `x₁ ⊗ y₁` passes the letter `x₂`
(the passage of `𝖢 𝖢` through `𝖢`), then `x₂` is multiplied by the first letter and the second letter by `y₂`. -/
def pairsMul (b : Bool) :
    Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b) × stringWire d (pairWord b)) ℂ :=
  Matrix.of fun z p => ∑ x : stringWire d (loopWord b), ∑ r : stringWire d (pairWord b),
    stringCross d (pairWord b) (loopWord b) (x, r) (p.1, (pairSplit d b p.2).1) *
      loopMul d b (pairSplit d b z).1 (x, (pairSplit d b r).1) *
      loopMul d b (pairSplit d b z).2 ((pairSplit d b r).2, (pairSplit d b p.2).2)

theorem pairsMul_apply (b : Bool) (z : stringWire d (pairWord b))
    (p : stringWire d (pairWord b) × stringWire d (pairWord b)) :
    pairsMul d b z p = ∑ x : stringWire d (loopWord b), ∑ r : stringWire d (pairWord b),
      stringCross d (pairWord b) (loopWord b) (x, r) (p.1, (pairSplit d b p.2).1) *
        loopMul d b (pairSplit d b z).1 (x, (pairSplit d b r).1) *
        loopMul d b (pairSplit d b z).2 ((pairSplit d b r).2, (pairSplit d b p.2).2) := rfl

theorem pairWord_sum (b : Bool) (f : stringWire d (pairWord b) → ℂ) :
    ∑ r, f r = ∑ u : stringWire d (loopWord b), ∑ w : stringWire d (loopWord b), f ((pairSplit d b).symm (u, w)) := by
  rw [← Fintype.sum_prod_type', ← (pairSplit d b).symm.sum_comp]

theorem pairSplit_eq_iff (b : Bool) (z p : stringWire d (pairWord b)) :
    (if z = p then (1 : ℂ) else 0) =
      (if (pairSplit d b z).1 = (pairSplit d b p).1 then 1 else 0) *
        (if (pairSplit d b z).2 = (pairSplit d b p).2 then 1 else 0) := by
  have hz : z = p ↔ pairSplit d b z = pairSplit d b p := (pairSplit d b).apply_eq_iff_eq.symm
  by_cases h : z = p
  · subst h; simp
  · rw [if_neg h]
    have h' : ¬ ((pairSplit d b z).1 = (pairSplit d b p).1 ∧ (pairSplit d b z).2 = (pairSplit d b p).2) :=
      fun k => h (hz.mpr (Prod.ext k.1 k.2))
    by_cases h1 : (pairSplit d b z).1 = (pairSplit d b p).1
    · rw [if_pos h1, if_neg (fun h2 => h' ⟨h1, h2⟩), mul_zero]
    · rw [if_neg h1, zero_mul]

/-- **`𝟙` is a left unit of the product of pairs**: `v(𝟙 ⊗ p) = p`. -/
theorem pairsMul_left_unit (b : Bool) (z p : stringWire d (pairWord b)) :
    ∑ a, pairsMul d b z (a, p) = if z = p then 1 else 0 := by
  set P := pairSplit d b
  calc ∑ a, pairsMul d b z (a, p)
      = ∑ x : stringWire d (loopWord b), ∑ r : stringWire d (pairWord b),
          (∑ a, stringCross d (pairWord b) (loopWord b) (x, r) (a, (P p).1)) *
            (loopMul d b (P z).1 (x, (P r).1) * loopMul d b (P z).2 ((P r).2, (P p).2)) := by
        simp only [pairsMul_apply, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ r : stringWire d (pairWord b),
          loopMul d b (P z).1 ((P p).1, (P r).1) * loopMul d b (P z).2 ((P r).2, (P p).2) := by
        simp only [stringCross_passed_ones, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_ite_eq']
        simp
    _ = (∑ u, loopMul d b (P z).1 ((P p).1, u)) * ∑ w, loopMul d b (P z).2 (w, (P p).2) := by
        rw [pairWord_sum, Finset.sum_mul_sum]
        simp only [Equiv.apply_symm_apply, P]
    _ = if z = p then 1 else 0 := by
        rw [loopMul_right_unit, loopMul_left_unit, pairSplit_eq_iff]

/-- **`𝟙` is a right unit of the product of pairs**: `v(p ⊗ 𝟙) = p`. -/
theorem pairsMul_right_unit (b : Bool) (z p : stringWire d (pairWord b)) :
    ∑ a, pairsMul d b z (p, a) = if z = p then 1 else 0 := by
  set P := pairSplit d b
  calc ∑ a, pairsMul d b z (p, a)
      = ∑ w : stringWire d (loopWord b), ∑ x : stringWire d (loopWord b), ∑ r : stringWire d (pairWord b),
          (∑ u, stringCross d (pairWord b) (loopWord b) (x, r) (p, u)) *
            (loopMul d b (P z).1 (x, (P r).1) * loopMul d b (P z).2 ((P r).2, w)) := by
        rw [pairWord_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [pairsMul_apply, Equiv.apply_symm_apply, Finset.sum_mul, mul_assoc, P]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ w : stringWire d (loopWord b), ∑ x : stringWire d (loopWord b),
          loopMul d b (P z).1 (x, (P p).1) * loopMul d b (P z).2 ((P p).2, w) := by
        simp only [stringCross_wire_ones, ite_mul, one_mul, zero_mul]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_ite_eq']
        simp
    _ = (∑ x, loopMul d b (P z).1 (x, (P p).1)) * ∑ w, loopMul d b (P z).2 ((P p).2, w) := by
        rw [Finset.sum_mul_sum, Finset.sum_comm]
    _ = if z = p then 1 else 0 := by
        rw [loopMul_left_unit, loopMul_right_unit, pairSplit_eq_iff]

end SymPlGH.Paper.Section15Steps
