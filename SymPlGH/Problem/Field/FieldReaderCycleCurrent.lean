module

public import SymPlGH.Problem.Field.FieldReaderCycleRead

/-!
# Current of the actual charged field cycle

The edge period removes full periods from the positive bundles.
Complementary bundles read conjugate coefficients in the same
fixed field. The Hadamard order is the one scalar in the read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open scoped Matrix Classical

private theorem complementary_power {K : Type*} [Field K] (embed : K →+* ℂ)
    (conj : K →+* K) (compatibility : ∀ x, embed (conj x) = star (embed x))
    {period : ℕ} (positive : 0 < period) (a : Fin period)
    (z : K) (periodic : z ^ period = 1) :
    z ^ (period-a.val) = conj (z ^ a.val) := by
  have unit : conj z * z = 1 := by
    apply embed.injective
    rw [map_mul,compatibility,map_one]
    have torsion : embed z ^ period = 1 := by rw [← map_pow,periodic,map_one]
    have norm := Complex.norm_eq_one_of_pow_eq_one torsion positive.ne'
    rw [mul_comm,Complex.star_def,Complex.mul_conj',norm]
    norm_num
  have live : z ≠ 0 := by
    intro zero
    simp only [zero,zero_pow positive.ne'] at periodic
    exact zero_ne_one periodic
  apply mul_right_cancel₀ (pow_ne_zero a.val live)
  rw [← pow_add,Nat.sub_add_cancel a.isLt.le,periodic,map_pow,← mul_pow,unit,one_pow]

variable {q period : ℕ} {P : Presentation q q} (R : ResiduePalette P)

/-- The tensor of a tagged gadget at pins `y, x, z` is `q` times the field current of the `a`-th
    and `b`-th block powers and the mark. -/
theorem taggedGadget_tensor_eq_current
    (a b : Fin period) (positive : 0 < period) (order : 0 < q)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (mark : Fin P.rightFields.length)
    (grade : fieldDegree a b % period ≡ R.right_grade mark [MOD R.rightOrder])
    (periodic : ∀ x y, P.block x y ^ period = 1)
    (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
    (compatibility : ∀ u, embed (conj u) = star (embed u))
    (y x z : Fin q) :
    let G := (taggedGadget R a b positive mark grade).toLocal leftDivides rightDivides
    let A : Matrix (Fin q) (Fin q) P.field.K := Matrix.of fun i j => P.block i j ^ a.val
    let B : Matrix (Fin q) (Fin q) P.field.K := Matrix.of fun i j => P.block i j ^ b.val
    G.tensor (pins y x z) = (q : P.field.K) * fieldCurrent conj A B (P.rightFields.get mark) y x z := by
  dsimp only
  rw [taggedGadget_tensor R a b positive leftDivides rightDivides mark grade]
  have reduce (k : ℕ) (i j : Fin q) : P.block i j ^ (period + k) = P.block i j ^ k := by
    rw [pow_add,periodic,one_mul]
  have mirror (u : Fin period) (i j : Fin q) :
      P.block i j ^ (period-u.val) = conj (P.block i j ^ u.val) :=
    complementary_power embed conj compatibility positive u _ (periodic i j)
  simp only [fieldCurrent,Fintype.card_fin,Matrix.map_apply,fieldCycleTable,Matrix.of_apply]
  simp_rw [reduce,mirror]
  have nonzero : (q : P.field.K) ≠ 0 := by
    apply (map_ne_zero embed).mp
    rw [map_natCast,Nat.cast_ne_zero]
    exact order.ne'
  rw [← mul_assoc,mul_inv_cancel₀ nonzero,one_mul]

end SymPlGH.TwoSorted.FieldReaderCycle
