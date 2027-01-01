module

public import SymPlGH.Problem.NormalizedRecordEvaluation
public import SymPlGH.Problem.ScaledRecordFamily

/-!
# Normalize and sum the original native record

Finite raw type at the original arity calibrates the entry ratios.
The operation and witness for the original support also license the
normalized program. Suffix sums use the scaled family.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Core SymPlGH.Statement SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen PlanarCounting.Statement
open scoped BigOperators

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {d k : ℕ} {Context : Type}
variable (F : ExactFieldPresentation) (bits : BitEncoding Context)

local notation "P" => F.toMatrixValuePresentation d
local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k

private def extendAssignmentLists (n : ℕ) :
    ((Fin n → Fin d) → (P).K) →ₗ[(P).K] (List (Fin d) → (P).K) where
  toFun f a := if h : a.length = n then f (fun i => a.get (Fin.cast h.symm i)) else 0
  map_add' f g := by
    funext a
    by_cases h : a.length = n <;> simp [h]
  map_smul' z f := by
    funext a
    by_cases h : a.length = n <;> simp [h]

private theorem finite_recordListPowers {n : ℕ} (family : ClosedRecordFamily P)
    (finite : (projectiveRay (P).K '' family.functions n).Finite) (value : List (Fin d) → (P).K)
    (member : (fun a : Fin n → Fin d => value (List.ofFn a)) ∈ family.functions n)
    (offArity : ∀ a, a.length ≠ n → value a = 0) :
    (projectiveRay (P).K '' Set.range (fun k : ℕ => fun a => value a ^ (k+1))).Finite := by
  let f : (Fin n → Fin d) → (P).K := fun a => value (List.ofFn a)
  have power (k : ℕ) : f ^ k ∈ family.functions n := by
    induction k with
    | zero =>
      rw [pow_zero]
      exact family.one n
    | succ k ih =>
      rw [pow_succ]
      exact family.mul ih member
  apply (finite_projectiveRay_image (P).K (extendAssignmentLists F n) (family.functions n) finite).subset
  rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
  refine ⟨_,⟨f ^ (k+1),power _,?_⟩,rfl⟩
  funext a
  change (if h : a.length = n then f (fun j => a.get (Fin.cast h.symm j)) ^ (k+1) else 0) = _
  split
  · rename_i h
    have same : List.ofFn (fun j : Fin n => a.get (Fin.cast h.symm j)) = a := by
      cases h
      simpa only [Fin.cast_eq_self] using List.ofFn_get a
    rw [show f (fun j => a.get (Fin.cast h.symm j)) = value a from congrArg value same]
  · rename_i h
    change 0 = value a ^ (k+1)
    rw [offArity a h,zero_pow (Nat.succ_ne_zero k)]

/-- Calibrate the exact ratio via original records at their own arity,
then run the normalized summation with the same native operation. The
support writer may produce its frame directly from the original entries. -/
theorem exists_normalizedRecordSumProgram_of_closedFamily
    (evaluate : E →* (P).Kˣ) (faithful : Function.Injective evaluate)
    (base : Program Context E bits L)
    (entry : Program (RecordEntryQuery Context d) (Option E) (recordEntryQueryBits bits) (optionBitEncoding L))
    (arity : Context → ℕ) (family : ClosedRecordFamily P)
    (finite : ∀ n, (projectiveRay (P).K '' family.functions n).Finite)
    (fallback : Fin d) (defaultContext : Context)
    (operation : Fin d → Fin d → Fin d → Fin d) (malTsev : IsMalTsev operation)
    (support : ∀ n f, f ∈ family.functions n → PreservesRelation operation (fun a => f a ≠ 0))
    (pairs : ∀ n f, f ∈ family.functions (n+1) →
      PreservesRelation operation (SymPlGH.Problem.NonplanarNonzeroRowRayRelation P f))
    (witness : Program Context (List Unit × List (List (Fin d))) bits (physicalTypeSearchSourceEncoding d))
    (value : Context → List (Fin d) → (P).K) (reference : Context → List (Fin d))
    (baseRead : ∀ x a, value x a ≠ 0 → (evaluate (base.run x) : (P).K) = value x (reference x))
    (entryRead : ∀ x a, probeCoordinateValue evaluate (entry.run (x,a)) = value x a)
    (member : ∀ x, (fun a : Fin (arity x) → Fin d => value x (List.ofFn a)) ∈ family.functions (arity x))
    (offArity : ∀ x a, a.length ≠ arity x → value x a = 0)
    (witnessArity : ∀ x, (witness.run x).1.length = arity x)
    (witnessRows : ∀ x, ∀ a ∈ (witness.run x).2, a.length = (witness.run x).1.length)
    (witnessFrame : ∀ x, MalTsevFrame
      (fun a : Fin (witness.run x).1.length → Fin d => value x (List.ofFn a) ≠ 0)
      (fun a => List.ofFn a ∈ (witness.run x).2)) :
    ∃ sum : Program Context F.K bits F.toValueCodecPresentation.bitEncoding,
      ∀ x, sum.run x = (∑ a : Fin (arity x) → Fin d, value x (List.ofFn a)) /
        (evaluate (base.run x) : (P).K) := by
  let normalized := normalizedNativeRecordLedgerProgram P bits evaluate base entry
  have finitePowers := fun x => finite_recordListPowers F family (finite (arity x)) (value x)
    (member x) (offArity x)
  have read := normalizedNativeRecordLedgerProgram_exact_of_live_base P bits evaluate faithful base entry
    value reference baseRead entryRead finitePowers
  have denom (x : Context) : (evaluate (base.run x) : (P).K) ≠ 0 := Units.ne_zero _
  have scaledMember (x : Context) : (fun a : Fin (arity x) → Fin d => normalized.run (x,List.ofFn a)) ∈
      family.scaled.functions (arity x) := by
    refine ⟨(evaluate (base.run x) : (P).K)⁻¹,inv_ne_zero (denom x),_,member x,?_⟩
    funext a
    change normalized.run (x,List.ofFn a) = (evaluate (base.run x) : (P).K)⁻¹ * value x (List.ofFn a)
    rw [show normalized.run (x,List.ofFn a) = _ from read x (List.ofFn a)]
    exact div_eq_inv_mul _ _
  have structural := RecordMarginalStructure.of_scaledClosedFamily F bits normalized arity family
    (finite (d*d)) scaledMember operation support pairs
  have sound (x : Context) : IsRecordSupportSource F bits normalized arity (x,witness.run x) := by
    refine ⟨witnessArity x,witnessRows x,?_⟩
    change MalTsevFrame (fun a : Fin (witness.run x).1.length → Fin d => normalized.run (x,List.ofFn a) ≠ 0) _
    have same (a : List (Fin d)) : normalized.run (x,a) ≠ 0 ↔ value x a ≠ 0 := by
      rw [show normalized.run (x,a) = _ from read x a]
      exact div_ne_zero_iff.trans (and_iff_left (denom x))
    simp_rw [same]
    exact witnessFrame x
  exact exists_normalizedRecordSumProgram_of_live_base F bits evaluate base entry arity faithful fallback defaultContext
    operation malTsev structural witness sound value reference baseRead entryRead finitePowers

end SymPlGH.TwoSorted
