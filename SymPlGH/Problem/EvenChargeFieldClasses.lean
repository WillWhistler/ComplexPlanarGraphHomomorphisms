module

public import SymPlGH.Problem.Placed.PlacedFieldClassChart
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Prime.Basic
public import SymPlGH.Problem.WeightedFieldCurrentNorms
public import SymPlGH.Problem.Odd.OddStarHadamard

/-!
# Physical field classes at an even state charge

Choose unit powers of the Hadamard block at the entry period.
The same choice satisfies the full tag constraint at the sole
marked vertex. Nonzero field entries have unit modulus.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope
open scoped Matrix Classical BigOperators

/-- If `b` is congruent to `a` plus the charge modulo the period, the control degree from `a` to
    `b` is congruent to the charge. -/
theorem controlDegree_modEq {period charge : ℕ}
    (a b : Fin period) (difference : a.val + charge ≡ b.val [MOD period]) :
    controlDegree a b ≡ charge [MOD period] := by
  apply Nat.ModEq.add_right_cancel' a.val
  have read : controlDegree a b + a.val = b.val + 2*period := by
    unfold controlDegree
    have h := a.isLt
    omega
  rw [read,add_comm charge a.val]
  have shift : b.val + 2 * period ≡ b.val [MOD period] := by simp [Nat.ModEq]
  exact shift.trans difference.symm

private theorem fieldDegree_modEq {period charge : ℕ}
    (a b : Fin period) (difference : a.val + charge ≡ b.val [MOD period]) :
    fieldDegree a b + charge ≡ 0 [MOD period] := by
  have read := (controlDegree_modEq a b difference).add_left (fieldDegree a b)
  rw [fieldDegree_add_controlDegree] at read
  exact read.symm.trans (by simp [Nat.ModEq])

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- The exact normalized rows of the mixed reader in their two
physical output colours. -/
def mixedRows {period : ℕ}
    (conj : P.field.K →+* P.field.K) (mark : Fin P.rightFields.length)
    (a b : Fin period) (y : Fin q) (p : Fin q × Fin q) : P.field.K :=
  fieldCurrent conj (Matrix.of fun i j => P.block i j ^ a.val)
    (Matrix.of fun i j => P.block i j ^ b.val) (P.rightFields.get mark) y p.1 p.2

/-- At specified coprime powers, construct the literal mixed reader
and the class chart of its exact rows. -/
theorem exists_fieldClasses_of_coprimePowers
    (order : 0 < q) (entry period charge : ℕ)
    (entryPositive : 0 < entry) (periodPositive : 0 < period)
    (entryDivides : entry ∣ period)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (hadamard : (Matrix.of fun x y => embed (P.block x y)).IsHadamard)
    (periodic : ∀ x y, P.block x y ^ entry = 1)
    (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y))
    (mark : Fin P.rightFields.length)
    (markCharge : R.right_grade mark + charge ≡ 0 [MOD R.rightOrder])
    (fieldLive : ∃ y, P.rightFields.get mark y ≠ 0)
    (unitOnSupport : ∀ y, P.rightFields.get mark y ≠ 0 → ‖embed (P.rightFields.get mark y)‖ = 1)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour rightControl rightControl)).Finite)
    (a b : Fin period) (ha : a.val.Coprime entry) (hb : b.val.Coprime entry)
    (difference : a.val + charge ≡ b.val [MOD period]) :
    ∃ grade : fieldDegree a b % period ≡ R.right_grade mark [MOD R.rightOrder],
      (∀ y p, (placedReader R a b periodPositive leftDivides rightDivides mark grade).table
        (outputEmbedding q q p) (controlEmbedding q q y) = (q : P.field.K) * mixedRows conj mark a b y p) ∧
      Nonempty (FieldReaderClassChart conj (mixedRows conj mark a b)
        ((Finset.univ : Finset (Fin q)).filter (fun y => P.rightFields.get mark y ≠ 0)).card) := by
  have grade : fieldDegree a b % period ≡ R.right_grade mark [MOD R.rightOrder] := by
    apply Nat.ModEq.add_right_cancel' charge
    exact ((Nat.mod_modEq (fieldDegree a b) period).of_dvd rightDivides).add_right charge |>.trans
      (((fieldDegree_modEq a b difference).of_dvd rightDivides).trans markCharge.symm)
  let F := placedReader R a b periodPositive leftDivides rightDivides mark grade
  have periodicFull (x y : Fin q) : P.block x y ^ period = 1 := by
    obtain ⟨n, hn⟩ := entryDivides
    rw [hn,pow_mul,periodic,one_pow]
  have read (y : Fin q) (p : Fin q × Fin q) :
      F.table (outputEmbedding q q p) (controlEmbedding q q y) =
        (q : P.field.K) * mixedRows conj mark a b y p :=
    placedReader_table_eq_current R a b periodPositive leftDivides rightDivides mark grade
      order periodicFull embed conj compatible y p.1 p.2
  refine ⟨grade,read,?_⟩
  let support := (Finset.univ : Finset (Fin q)).filter (fun y => P.rightFields.get mark y ≠ 0)
  have positive : 0 < support.card := by
    obtain ⟨y,h⟩ := fieldLive
    exact Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  let _ : Nonempty (Fin q) := ⟨⟨0,order⟩⟩
  have H (u : Fin period) (unit : u.val.Coprime entry) :
      (Matrix.of fun x y => embed (P.block x y) ^ u.val).IsHadamard := by
    refine hadamard_entrywisePower_of_coprime _ hadamard order entry u.val entryPositive unit ?_
    intro x y
    change embed (P.block x y) ^ entry = 1
    rw [← map_pow,periodic,map_one]
  have massRead : (∑ y, ‖embed (P.rightFields.get mark y)‖^2) = (support.card : ℝ) := by
    have term (y : Fin q) : ‖embed (P.rightFields.get mark y)‖^2 =
        if P.rightFields.get mark y ≠ 0 then (1 : ℝ) else 0 := by
      by_cases live : P.rightFields.get mark y ≠ 0
      · rw [unitOnSupport y live,one_pow,ite_eq_left live]
      · simp [not_ne_iff.mp live]
    simp_rw [term]
    rw [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul,mul_one]
  have squaredNorm (y : Fin q) : (∑ p, ‖embed (mixedRows conj mark a b y p)‖^2) =
      (support.card : ℝ) := by
    have mapPower (u : Fin period) : (Matrix.of (fun i j => P.block i j ^ u.val)).map embed =
        Matrix.of (fun i j => embed (P.block i j) ^ u.val) := by
      ext i j
      simp only [Matrix.map_apply,Matrix.of_apply,map_pow]
    simp only [mixedRows,fieldCurrent_embed embed conj compatible,mapPower,Fintype.sum_prod_type]
    have h := fieldCurrent_squaredNorm (Matrix.of fun x z => embed (P.block x z) ^ a.val)
      (Matrix.of fun x z => embed (P.block x z) ^ b.val) (embed ∘ P.rightFields.get mark) (H a ha) (H b hb) y
    exact h.trans massRead
  have scalarLive : (q : P.field.K) ≠ 0 := by
    apply (map_ne_zero embed).mp
    rw [map_natCast,Nat.cast_ne_zero]
    exact order.ne'
  exact nonempty_fieldReaderClassChart_of_actual F M order embed conj compatible edge left right
    (mixedRows conj mark a b) q scalarLive read support.card positive squaredNorm finite

end SymPlGH.TwoSorted.FieldReaderCycle
