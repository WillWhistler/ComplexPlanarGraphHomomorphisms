module

public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalSuppliedRayLabel
public import SymPlGH.Problem.CaiChen.CaiChenSuppliedRayClassLabelOracle
/-!
# Physical representative at one table context

Selection of a physical ray representative uses row-writer exactness
only for the selected table context. Other table contexts do not enter
the scale equation.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The selected physical table row spans a supported row when the
row writer is exact at this table's context. -/
theorem suppliedRayClassLabel_selected_physical_scale_at
    {d : ℕ} (P : Presentation d)
    {Context : Type} (contextEncoding : BitEncoding Context)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (row : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d → P.K)
    (rowWriter : Program (Context × List (Fin d)) (List P.K)
      (prodBitEncoding contextEncoding
        (listBitEncoding (finBitEncoding d)))
      (listBitEncoding P.bitEncoding))
    (fallback : Fin d)
    (source : {source : RayClassTableContext P Context //
      IsCompleteRayClassTable P arity support row source})
    (hrow : ∀ tuple,
      support source.val.1 tuple →
        rowWriter.run (source.val.1, List.ofFn tuple) =
          List.ofFn (row source.val.1 tuple))
    (tuple : Fin (arity source.val.1) → Fin d)
    (hsupport : support source.val.1 tuple) :
    ∃ scale : P.K, scale ≠ 0 ∧
      ∀ colour : Fin d,
        row source.val.1 tuple colour =
          scale *
            (source.val.2.getD
              (suppliedRayClassLabel P contextEncoding
                rowWriter fallback source tuple).val
              (List.replicate d 0)).getD colour.val 0 := by
  obtain ⟨representatives, hphysical, hbounded,
    hcoverage⟩ := source.property
  obtain ⟨representative, hmember, htarget,
    hnonzero, hray⟩ := hcoverage tuple hsupport
  let index := (firstNonzeroRowRayIndexProgram P).run
    (List.ofFn (row source.val.1 tuple),
      representatives.map List.ofFn)
  have hindex : index < representatives.length :=
    firstNonzeroRowRayIndexProgram_lt_of_match
      P (row source.val.1 tuple) representatives
        ⟨representative, hmember, htarget, hnonzero, hray⟩
  have hrun :
      (suppliedRayClassIndexProgram P contextEncoding
        rowWriter).run (source.val, List.ofFn tuple) =
          index := by
    rw [suppliedRayClassIndexProgram_run,
      hrow tuple hsupport, hphysical]
  have hlabel :
      (suppliedRayClassLabel P contextEncoding rowWriter
        fallback source tuple).val = index := by
    simp [suppliedRayClassLabel, hrun,
      hindex.trans_le hbounded]
  have hselected := firstNonzeroRowRayIndexProgram_selected
    P (row source.val.1 tuple) representatives hindex
  obtain ⟨unit, hunit⟩ :=
    (projectiveRay_eq_iff P.K representatives[index]
      (row source.val.1 tuple)).mp hselected.2.2.symm
  refine ⟨(unit : P.K), Units.ne_zero unit, ?_⟩
  intro colour
  rw [hphysical, hlabel]
  have hcoordinate := congrFun hunit colour
  simpa [hindex, Units.smul_def, Pi.smul_apply,
    smul_eq_mul] using hcoordinate.symm

end SymPlGH.Problem.CaiChen
