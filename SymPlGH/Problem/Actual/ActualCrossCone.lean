module

public import SymPlGH.Core.Finite.FiniteRootOfUnityNumberField
public import SymPlGH.Problem.Actual.ActualCrossConstant
public import SymPlGH.Problem.BoundaryFrameCoefficientExtension

/-!
# Uniform torsion on the cone of actual cross tables

All actual values lie in the original fixed field. One exponent
annihilates every torsion character of those values. A shore of
size greater than one gives a literal nontorsion scalar table, so
each such character is insensitive to conic scaling.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.TypedPendant SymPlGH
open scoped Classical BigOperators

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

/-- The cone of scalar multiples of actual cross tables. -/
def actualBinaryCone (s t : Fin 2) : Set (Dom s × Dom t → Qbar) :=
  Set.range fun p : Qbar × ActualBipartiteBinary s t => fun xy =>
    p.1 * F.intoQbar (D.actualBinaryValue p.2 xy.1.val xy.2.val)

private theorem torusCharacter_const {I G : Type*} [Fintype I] [CommGroup G] (e : I → ℤ) (b : G) :
    torusCharacter e (fun _ => b) = b ^ (∑ i, e i) := by
  change (∏ i, b ^ e i) = b ^ (∑ i, e i)
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i S missing ih =>
      rw [Finset.prod_insert missing, Finset.sum_insert missing, zpow_add, ih]

/-- If the torus character with exponents `e` has finite order on every actual cross unit table,
    the exponents sum to zero. -/
theorem actualTorsionCharacter_exponentSum_eq_zero {shore s t : Fin 2}
    (large : 1 < Fintype.card (Dom shore)) (e : Dom s × Dom t → ℤ)
    (torsion : ∀ A : D.ActualCrossUnitBinary s t,
      IsOfFinOrder (torusCharacter e (D.actualCrossUnitTable A))) : (∑ i, e i) = 0 := by
  let _ : NumberField F.K := F.numberField
  let m := Fintype.card (Dom shore)
  have mZero : m ≠ 0 := by omega
  have nonzero (x : Dom s) (y : Dom t) :
      D.actualBinaryValue (isolatedCrossScalar s t shore) x.val y.val ≠ 0 := by
    rw [D.actualBinaryValue_isolatedCrossScalar]
    exact Nat.cast_ne_zero.mpr mZero
  let b : Qbarˣ := Units.mk0 (m : Qbar) (Nat.cast_ne_zero.mpr mZero)
  have read : D.actualCrossUnitTable ⟨isolatedCrossScalar s t shore, nonzero⟩ =
      fun _ => b := by
    funext i
    apply Units.ext
    change F.intoQbar (D.actualBinaryValue (isolatedCrossScalar s t shore) i.1.val i.2.val) = (m : Qbar)
    rw [D.actualBinaryValue_isolatedCrossScalar, map_natCast]
  have infinite : ¬ IsOfFinOrder b := by
    intro finite
    obtain ⟨n, hn, power⟩ := finite.exists_pow_eq_one
    have h := congrArg (fun x : Qbarˣ => (x : Qbar)) power
    change (m : Qbar)^n = 1 at h
    rw [← Nat.cast_pow, ← Nat.cast_one, Nat.cast_inj] at h
    exact (Nat.one_lt_pow hn.ne' large).ne' h
  have torsionPower := torsion ⟨isolatedCrossScalar s t shore, nonzero⟩
  rw [read, torusCharacter_const] at torsionPower
  obtain ⟨n, positive, hp⟩ := torsionPower.exists_pow_eq_one
  have equal : b ^ ((∑ i, e i) * (n : ℤ)) = b ^ (0 : ℤ) := by
    rw [zpow_mul, zpow_natCast, hp, zpow_zero]
  exact (mul_eq_zero.mp (injective_zpow_iff_not_isOfFinOrder.mpr infinite equal)).resolve_right
    (Int.natCast_ne_zero.mpr positive.ne')

/-- The same exponent works for every character that is torsion on
the actual zero-free cross gadgets. -/
theorem exists_uniform_actualBinaryCone_exponent {shore s t : Fin 2}
    (large : 1 < Fintype.card (Dom shore)) :
    ∃ n : ℕ, 0 < n ∧ ∀ e : Dom s × Dom t → ℤ,
      (∀ A : D.ActualCrossUnitBinary s t, IsOfFinOrder (torusCharacter e (D.actualCrossUnitTable A))) →
      ∀ u : Dom s × Dom t → Qbarˣ, (fun i => (u i : Qbar)) ∈ D.actualBinaryCone s t →
        torusCharacter e u ^ n = 1 := by
  let _ : NumberField F.K := F.numberField
  obtain ⟨n, positive, kills⟩ := UnitEquation.exists_uniform_rootOfUnity_exponent F.K
  refine ⟨n, positive, fun e torsion u member => ?_⟩
  obtain ⟨⟨b, A⟩, exactValue⟩ := member
  have read (i : Dom s × Dom t) : (u i : Qbar) =
      b * F.intoQbar (D.actualBinaryValue A i.1.val i.2.val) := (congrFun exactValue i).symm
  by_cases bZero : b = 0
  · have trivialTable : u = 1 := by
      funext i
      exact False.elim (Units.ne_zero (u i) (by simpa only [bZero, zero_mul] using read i))
    rw [trivialTable, map_one, one_pow]
  have support (x : Dom s) (y : Dom t) : D.actualBinaryValue A x.val y.val ≠ 0 := by
    intro hz
    exact Units.ne_zero (u (x,y)) (by simpa only [hz, map_zero, mul_zero] using read (x,y))
  let a : D.ActualCrossUnitBinary s t := ⟨A, support⟩
  let table (i : Dom s × Dom t) : F.Kˣ :=
    Units.mk0 (D.actualBinaryValue A i.1.val i.2.val) (support i.1 i.2)
  let lift := Units.map F.intoQbar.toMonoidHom
  have charRead : lift (torusCharacter e table) = torusCharacter e (D.actualCrossUnitTable a) := by
    change lift (∏ i, table i ^ e i) = ∏ i, D.actualCrossUnitTable a i ^ e i
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow]
    apply congrArg (fun u : Qbarˣ => u ^ e i)
    exact Units.ext rfl
  have tableTorsion : IsOfFinOrder (torusCharacter e table) := by
    have liftInj : Function.Injective lift := by
      intro x y eq
      apply Units.ext
      apply F.intoQbar.injective
      exact congrArg (fun x : Qbarˣ => (x : Qbar)) eq
    apply liftInj.isOfFinOrder_iff.mp
    exact charRead ▸ torsion a
  have annihilate : (torusCharacter e table) ^ n = 1 := by
    apply Units.ext
    exact kills _ (Units.isOfFinOrder_val.mpr tableTorsion)
  let scalar : Qbarˣ := Units.mk0 b bZero
  have uRead : u = (fun _ => scalar) * D.actualCrossUnitTable a := by
    funext i
    apply Units.ext
    exact read i
  rw [uRead, map_mul, torusCharacter_const, D.actualTorsionCharacter_exponentSum_eq_zero large e torsion,
    zpow_zero, one_mul, ← charRead, ← map_pow, annihilate, map_one]

/-- Constant tables respect the actual cross relations. -/
theorem const_respectsActualCrossRelations {shore s t : Fin 2}
    (large : 1 < Fintype.card (Dom shore)) (scalar : Qbarˣ) :
    D.RespectsActualCrossRelations (s := s) (t := t) (fun _ => scalar) := by
  intro e torsion
  rw [torusCharacter_const, D.actualTorsionCharacter_exponentSum_eq_zero large e torsion, zpow_zero]

/-- The saturated relations are the intersection of kernels of the
Laurent tests that are torsion on the actual values. -/
def saturatedCrossSubgroup (s t : Fin 2) : Subgroup (Dom s × Dom t → Qbarˣ) where
  carrier := {A | D.RespectsActualCrossRelations A}
  one_mem' := fun e _ => map_one (torusCharacter e)
  mul_mem' := by
    intro A B hA hB e torsion
    rw [map_mul, hA e torsion, hB e torsion, mul_one]
  inv_mem' := by
    intro A hA e torsion
    rw [map_inv, hA e torsion, inv_one]

end SymPlGH.TwoSorted.TwinPhaseCompletionData
