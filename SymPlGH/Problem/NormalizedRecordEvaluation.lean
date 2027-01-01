module

public import SymPlGH.Problem.NormalizedLedgerOracle
public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedRecordMarginalHeight
public import SymPlGH.Problem.CaiChen.CaiChenRecordWitnessEvaluator

/-!
# Exact Cai–Chen summation of the normalized record

The finite phase table gives a common rational-coordinate denominator
for every entry. A suffix sum increases the numerator by at most the
number of suffix assignments, and the support witness pays for arity.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.UnitEquation SymPlGH.Core SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Statement (commonDenominator commonDenominator_pos commonNumerator
  commonNumeratorBound commonNumerator_eq commonNumerator_natAbs_le)
open PlanarCounting.Statement
open scoped Classical BigOperators

noncomputable section

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k d : ℕ} {Context : Type}
variable (F : ExactFieldPresentation) (bits : BitEncoding Context)

local notation "P" => F.toMatrixValuePresentation d
local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k

variable (evaluate : ScalarLedger G k →* F.Kˣ)
variable (base : Program Context (ScalarLedger G k) bits (scalarLedgerBits G k))
variable (entry : Program (RecordEntryQuery Context d) (Option (ScalarLedger G k))
  (recordEntryQueryBits (d := d) bits) (optionBitEncoding (scalarLedgerBits G k)))
variable (arity : Context → ℕ)

local notation "N" => normalizedNativeRecordLedgerProgram P bits evaluate base entry
local notation "Frame" => List Unit × List (List (Fin d))

private theorem normalizedRecord_marginalBitHeight
    (arityPoly : PolynomiallyBoundedBy arity bits.size) :
    ∃ constant exponent : ℕ, RecordMarginalBitHeight F bits N arity constant exponent := by
  let roots : Finset F.K :=
    insert 0 (Finset.univ.image (fun t : CommGroup.torsion G => (evaluate (t,1) : F.K)))
  let rationalTable : Finset ℚ :=
    (roots.product Finset.univ).image (fun (x,i) => (P).coordinates x i)
  refine recordMarginalBitHeight_of_sharedPowers F bits N arity
    (commonDenominator rationalTable) 1 (commonNumeratorBound rationalTable) 1
    (commonDenominator_pos _) Nat.one_pos (fun _ => 0) arityPoly (PolynomiallyBoundedBy.const 0) ?_
  intro context assignment _
  simp only [pow_zero, one_mul]
  have valueMem : (N).run (context,assignment) ∈ roots :=
    normalizedNativeRecordLedgerProgram_mem_phaseTable P bits evaluate base entry context assignment
  refine ⟨commonDenominator_pos _, fun i => ?_⟩
  let x := (P).coordinates ((N).run (context,assignment)) i
  have mem : x ∈ rationalTable :=
    Finset.mem_image.mpr ⟨((N).run (context,assignment),i),
      Finset.mem_product.mpr ⟨valueMem, Finset.mem_univ i⟩, rfl⟩
  exact ⟨commonNumerator rationalTable x, (commonNumerator_eq rationalTable mem).symm,
    commonNumerator_natAbs_le rationalTable mem⟩

/-- Evaluate the full normalized assignment sum given the marginal
structure and the physical producer of the support witness.
No bit-size hypothesis on the unnormalized entries is needed. -/
theorem exists_normalizedRecordSumProgram_of_live_base (faithful : Function.Injective evaluate)
    (fallback : Fin d) (defaultContext : Context)
    (operation : Fin d → Fin d → Fin d → Fin d) (malTsev : IsMalTsev operation)
    (structureData : RecordMarginalStructure F bits operation N arity)
    (witness : Program Context Frame bits (physicalTypeSearchSourceEncoding d))
    (sound : ∀ source, IsRecordSupportSource F bits N arity (source,witness.run source))
    (value : Context → List (Fin d) → F.K) (reference : Context → List (Fin d))
    (baseRead : ∀ x a, value x a ≠ 0 → (evaluate (base.run x) : F.K) = value x (reference x))
    (entryRead : ∀ x a, probeCoordinateValue evaluate (entry.run (x,a)) = value x a)
    (finite : ∀ x, (SymPlGH.projectiveRay F.K '' Set.range
      (fun n : ℕ => fun a => value x a ^ (n+1))).Finite) :
    ∃ sum : Program Context F.K bits (F.toValueCodecPresentation.bitEncoding),
      ∀ x, sum.run x = (∑ a : Fin (arity x) → Fin d, value x (List.ofFn a)) / (evaluate (base.run x) : F.K) := by
  obtain ⟨_, _, height⟩ := normalizedRecord_marginalBitHeight F bits evaluate base entry arity
    (recordArity_poly_of_supportProgram F bits N arity witness sound)
  refine ⟨recordEntryWitnessEvaluatorProgram F bits fallback operation N arity malTsev structureData
    defaultContext height witness sound, fun x => ?_⟩
  calc
    _ = ∑ a : Fin (arity x) → Fin d, (N).run (x, List.ofFn a) :=
      recordEntryWitnessEvaluatorProgram_exact F bits fallback operation N arity malTsev
        structureData defaultContext height witness sound x
    _ = _ := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun a _ =>
        normalizedNativeRecordLedgerProgram_exact_of_live_base P bits evaluate faithful base entry value reference
          baseRead entryRead finite x (List.ofFn a))

end
end SymPlGH.TwoSorted
