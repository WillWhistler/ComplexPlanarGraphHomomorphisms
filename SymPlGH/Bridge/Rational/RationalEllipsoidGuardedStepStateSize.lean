module

public import SymPlGH.Bridge.Rational.RationalEllipsoidGuardedStepBitSize
public import SymPlGH.Bridge.Rational.RationalEllipsoidGuardedFoldInvariant

/-!
# Physical state-word size after one guarded ellipsoid cut

The finite physical output has exactly one center row and `n` shape
rows of length `n`. Combining this format with the uniform scalar
entry budget bounds the complete standard framed product word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

/-- The complete framed rational state emitted by one guarded cut
has an explicit polynomial size bound in dimension and cut count. -/
theorem rationalEllipsoidGuardedStepProgram_state_bitSize_le
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (completed : List Unit)
    (hn : 2 ≤ n)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)))
    (hnormal : ∃ index : Fin n,
      normal index ≠ 0)
    (hentry : ∀ row column : Fin n,
      |(shape row column : ℝ)| ≤
        (5 : ℝ) ^ completed.length)
    (hcenter : ∀ index : Fin n,
      |(center index : ℝ)| ≤
        (5 : ℝ) ^ completed.length) :
    let D := 64 * (n + completed.length + 2) ^ 2
    let R := 2 * (n * (D + 1) + 1)
    (prodBitEncoding
      (listBitEncoding ratBitEncoding)
      (listBitEncoding
        (listBitEncoding ratBitEncoding))).size
        (rationalEllipsoidGuardedStepProgram.run
          ((List.ofFn center,
              List.ofFn fun row : Fin n =>
                List.ofFn (shape row)),
            (List.ofFn normal, completed))) ≤
      2 * R + 1 +
        2 * (n * (R + 1) + 1) := by
  let state : RationalEllipsoidTypedState n :=
    (center, shape)
  let output :=
    rationalEllipsoidGuardedStepProgram.run
      ((List.ofFn center,
          List.ofFn fun row : Fin n =>
            List.ofFn (shape row)),
        (List.ofFn normal, completed))
  let D := 64 * (n + completed.length + 2) ^ 2
  let R := 2 * (n * (D + 1) + 1)
  have hformat :
      output =
        (List.ofFn
          (rationalEllipsoidGuardedTypedStep
            state normal completed).1,
         List.ofFn fun row : Fin n =>
           List.ofFn
             ((rationalEllipsoidGuardedTypedStep
               state normal completed).2 row)) := by
    exact rationalEllipsoidGuardedTypedStep_physical_output
      state normal completed
  have hscalar :=
    rationalEllipsoidGuardedStepProgram_entries_bitSize_le_poly
      center shape normal completed
      hn hshape hnormal hentry hcenter
  have hcenterEntries :
      ∀ value ∈ output.1,
        ratBitEncoding.size value ≤ D := by
    intro value hvalue
    rw [hformat] at hvalue
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hvalue
    have h := hscalar.1 index
    change ratBitEncoding.size
      output.1[index.val]! ≤ D at h
    rw [hformat] at h
    simpa using h
  have hcenterLength : output.1.length = n := by
    rw [hformat]
    simp
  have hcenterSize :
      (listBitEncoding ratBitEncoding).size
        output.1 ≤ R := by
    have h := listBitEncoding_size_le
      ratBitEncoding output.1 D hcenterEntries
    simpa only [R, hcenterLength] using h
  have hshapeRows :
      ∀ row ∈ output.2,
        (listBitEncoding ratBitEncoding).size
          row ≤ R := by
    intro values hvalues
    rw [hformat] at hvalues
    obtain ⟨row, rfl⟩ :=
      List.mem_ofFn.mp hvalues
    have hentries :
        ∀ value ∈
          List.ofFn
            ((rationalEllipsoidGuardedTypedStep
              state normal completed).2 row),
          ratBitEncoding.size value ≤ D := by
      intro value hvalue
      obtain ⟨column, rfl⟩ :=
        List.mem_ofFn.mp hvalue
      have h := hscalar.2 row column
      change ratBitEncoding.size
        (output.2[row.val]!)[column.val]! ≤ D at h
      rw [hformat] at h
      simpa using h
    have h := listBitEncoding_size_le
      ratBitEncoding
      (List.ofFn
        ((rationalEllipsoidGuardedTypedStep
          state normal completed).2 row))
      D hentries
    simpa only [R, List.length_ofFn] using h
  have hshapeLength : output.2.length = n := by
    rw [hformat]
    simp
  have hshapeSize :
      (listBitEncoding
        (listBitEncoding ratBitEncoding)).size
          output.2 ≤
        2 * (n * (R + 1) + 1) := by
    have h := listBitEncoding_size_le
      (listBitEncoding ratBitEncoding)
      output.2 R hshapeRows
    simpa only [hshapeLength] using h
  change
    (prodBitEncoding
      (listBitEncoding ratBitEncoding)
      (listBitEncoding
        (listBitEncoding ratBitEncoding))).size
      output ≤
        2 * R + 1 +
          2 * (n * (R + 1) + 1)
  rw [prodBitEncoding_size]
  omega

end SymPlGH.Bridge
