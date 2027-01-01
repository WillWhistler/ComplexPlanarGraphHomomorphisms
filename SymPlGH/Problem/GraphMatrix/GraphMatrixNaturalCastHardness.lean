module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateSharpHardness
public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentHardnessTransfer
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPresentationDomain
public import SymPlGH.Statement.FieldIntegerRetractionProgram
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Natural graph matrices in a fixed exact field

Graph values at a natural matrix embed exactly into any fixed
presented characteristic-zero field. The presented-field integer
retraction reads these oracle answers back as natural numbers with
a standard bit-costed program. Thus a natural-matrix sharp-hardness
proof transfers to the corresponding exact-field graph oracle.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators Classical
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {d h : ℕ}

/-- The value of a natural graph matrix commutes with embedding into
the fixed presented coefficient field. -/
theorem value_natural_cast
    (P : Presentation d) (M : Fin h → Fin h → ℕ)
    (code : Code) :
    value (fun i j => (M i j : P.K)) code =
      ((value M code : ℕ) : P.K) := by
  classical
  simp only [value_eq_sum, Nat.cast_sum, Nat.cast_prod]

/-- Read a natural value from its fixed-field image. The program is
total on arbitrary field values; correctness is asserted on natural
images. -/
noncomputable def fieldNaturalRetractionProgram
    (P : Presentation d) :
    Program P.K ℕ P.bitEncoding natBitEncoding :=
  integerToNatural.comp P.fieldIntegerRetractionProgram

/-- The retraction program returns a natural number from its image in the field. -/
@[simp] theorem fieldNaturalRetractionProgram_natCast
    (P : Presentation d) (value : ℕ) :
    (fieldNaturalRetractionProgram P).run (value : P.K) = value := by
  rw [fieldNaturalRetractionProgram,
    Program.comp_run]
  have h := P.fieldIntegerRetractionProgram_integer (value : ℤ)
  have hcast : ((algebraMap ℚ P.K) ((value : ℤ) : ℚ)) =
      (value : P.K) := by simp
  rw [hcast] at h
  rw [h, integerToNatural_run]
  simp

/-- A single unchanged public graph query and the exact-field
natural retraction form a costed one-query reduction. -/
noncomputable def naturalMatrixToFieldStructuredFiniteQuery
    (P : Presentation d) (M : Fin h → Fin h → ℕ) :
    StructuredFiniteQuery bitEncoding bitEncoding
      natBitEncoding P.bitEncoding
      (value M) (value (fun i j => (M i j : P.K))) :=
  ({ transformProgram := Program.identity bitEncoding
     recoverProgram := (fieldNaturalRetractionProgram P).comp
       (projectSecond bitEncoding P.bitEncoding)
     correct := by
       intro code
       simp only [Program.comp_run, Program.identity_run,
         projectSecond_run, value_natural_cast,
         fieldNaturalRetractionProgram_natCast] } :
    ProgramRecovery bitEncoding bitEncoding
      natBitEncoding P.bitEncoding
      (value M) (value (fun i j => (M i j : P.K))))
    |>.toStructuredFiniteQuery 0

/-- A hard natural graph matrix is hard in every fixed presented
coefficient field with the same public graph input encoding. -/
theorem graphMatrixStructuredSharpPComplete_naturalCast
    (P : Presentation d) (M : Fin h → Fin h → ℕ)
    (hsource : ∀ problem : CountingProblem,
      Nonempty (StructuredFiniteQuery
        bitstringEncoding bitEncoding
        natBitEncoding natBitEncoding
        problem.count (value M))) :
    GraphMatrixStructuredSharpPComplete
      (P.graphDomain h) (fun i j => (M i j : P.K)) := by
  intro problem
  obtain ⟨initial⟩ := hsource problem
  exact ⟨(naturalMatrixToFieldStructuredFiniteQuery P M).comp initial⟩

/-- In particular, every fixed positive symmetric rank-two natural
two-state matrix is sharply hard over any exact presentation. -/
theorem positiveTwoStateStructuredSharpPComplete_exactField
    (P : Presentation d)
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hrank : a * c ≠ b * b) :
    GraphMatrixStructuredSharpPComplete
      (P.graphDomain 2)
      (fun i j => (positiveTwoStateMatrix a b c i j : P.K)) := by
  apply graphMatrixStructuredSharpPComplete_naturalCast P
    (positiveTwoStateMatrix a b c)
  exact positive_two_state_structured_sharp_p_hard a b c ha hb hc hrank

end SymPlGH.Problem.GraphMatrix
