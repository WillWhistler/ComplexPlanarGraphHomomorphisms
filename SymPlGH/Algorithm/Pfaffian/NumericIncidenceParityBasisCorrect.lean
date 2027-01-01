module

public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityBasis

/-!
# Semantic preservation of Boolean basis insertion

The insertion routine is Gaussian elimination in characteristic two. Every
successful insertion changes the represented system by exactly one new
equation; failure certifies an inconsistent zero row.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

/-- The componentwise XOR of two rows has the length of the shorter row. -/
@[simp] theorem boolRowXor_length (first second : List Bool) :
    (boolRowXor first second).length =
      min first.length second.length :=
  List.length_zipWith

/-- Componentwise XOR is linear for the Boolean dot product when the
coefficient rows have the same length. -/
theorem boolDot_rowXor (first second values : List Bool)
    (hlength : first.length = second.length) :
    boolDot (boolRowXor first second) values =
      (boolDot first values ^^ boolDot second values) := by
  induction first generalizing second values with
  | nil =>
      cases second with
      | nil => simp [boolRowXor, boolDot]
      | cons b bs => simp at hlength
  | cons a as ih =>
      cases second with
      | nil => simp at hlength
      | cons b bs =>
          have htail : as.length = bs.length := by simpa using hlength
          cases values with
          | nil => simp [boolRowXor, boolDot]
          | cons value rest =>
              simp only [boolRowXor, List.zipWith_cons_cons,
                boolDot_cons]
              rw [show boolDot (List.zipWith Bool.xor as bs) rest =
                (boolDot as rest ^^ boolDot bs rest) from
                  ih bs rest htail]
              rw [Bool.and_xor_distrib_right]
              simp only [Bool.xor_assoc]
              rw [Bool.xor_left_comm (b && value)
                (boolDot as rest) (boolDot bs rest)]

/-- The four Boolean bits of a pivot operation obey the exact equation
transformation used by basis insertion. -/
private theorem pivot_equation_iff
    (pivotValue pivotTail rowTail target pivotTarget : Bool)
    (hpivot : (pivotValue ^^ pivotTail) = pivotTarget) :
    ((rowTail ^^ pivotTail) = (target ^^ pivotTarget)) ↔
      ((pivotValue ^^ rowTail) = target) := by
  cases pivotValue <;> cases pivotTail <;>
    cases rowTail <;> cases target <;> cases pivotTarget <;>
      simp_all

/-- Successful insertion retains one slot per variable and the exact
suffix width of every stored pivot. -/
theorem boolBasisInsert_some_shape
    (basis next : BoolParityBasis) (row : BoolParityRow)
    (hshape : boolBasisWellShaped basis)
    (hlength : row.1.length = basis.length)
    (hresult : boolBasisInsert basis row = some next) :
    next.length = basis.length ∧ boolBasisWellShaped next := by
  induction basis generalizing row next with
  | nil =>
      rcases row with ⟨coeff, rhs⟩
      cases coeff with
      | nil =>
          cases rhs <;> simp [boolBasisInsert] at hresult
          cases hresult
          exact ⟨rfl, trivial⟩
      | cons head tail => simp at hlength
  | cons entry rest ih =>
      rcases row with ⟨coeff, rhs⟩
      cases coeff with
      | nil => simp at hlength
      | cons head tail =>
          have htail : tail.length = rest.length := by simpa using hlength
          cases entry with
          | none =>
              cases head with
              | false =>
                  cases hrec : boolBasisInsert rest (tail, rhs) with
                  | none => simp [boolBasisInsert, hrec] at hresult
                  | some updated =>
                      simp [boolBasisInsert, hrec] at hresult
                      cases hresult
                      have h := ih updated (tail, rhs)
                        (by simpa [boolBasisWellShaped] using hshape)
                        htail hrec
                      exact ⟨by simp [h.1], by simpa [boolBasisWellShaped] using h.2⟩
              | true =>
                  simp [boolBasisInsert] at hresult
                  cases hresult
                  exact ⟨rfl, ⟨htail, hshape⟩⟩
          | some pivot =>
              have hpair : pivot.1.length = rest.length ∧
                  boolBasisWellShaped rest := by
                simpa [boolBasisWellShaped] using hshape
              have hpivot := hpair.1
              have hrest := hpair.2
              cases head with
              | false =>
                  cases hrec : boolBasisInsert rest (tail, rhs) with
                  | none => simp [boolBasisInsert, hrec] at hresult
                  | some updated =>
                      simp [boolBasisInsert, hrec] at hresult
                      cases hresult
                      have h := ih updated (tail, rhs) hrest htail hrec
                      exact ⟨by simp [h.1], by
                        simpa [boolBasisWellShaped, hpivot, h.1] using h.2⟩
              | true =>
                  have hxor : (boolRowXor tail pivot.1).length = rest.length := by
                    rw [boolRowXor_length, htail, hpivot]
                    simp
                  cases hrec : boolBasisInsert rest
                      (boolRowXor tail pivot.1, rhs ^^ pivot.2) with
                  | none => simp [boolBasisInsert, hrec] at hresult
                  | some updated =>
                      simp [boolBasisInsert, hrec] at hresult
                      cases hresult
                      have h := ih updated
                        (boolRowXor tail pivot.1, rhs ^^ pivot.2)
                        hrest hxor hrec
                      exact ⟨by simp [h.1], by
                        simpa [boolBasisWellShaped, hpivot, h.1] using h.2⟩

/-- A successful insertion adds precisely the new equation to the
solution set of the existing triangular basis. -/
theorem boolBasisInsert_some_iff
    (basis next : BoolParityBasis) (row : BoolParityRow)
    (hshape : boolBasisWellShaped basis)
    (hlength : row.1.length = basis.length)
    (hresult : boolBasisInsert basis row = some next)
    (values : List Bool) (hvalues : values.length = basis.length) :
    boolBasisSatisfied next values ↔
      boolBasisSatisfied basis values ∧
        BoolParityRow.Satisfied row values := by
  induction basis generalizing row next values with
  | nil =>
      rcases row with ⟨coeff, rhs⟩
      cases coeff with
      | nil =>
          cases values with
          | nil =>
              cases rhs <;> simp [boolBasisInsert] at hresult
              cases hresult
              simp [boolBasisSatisfied, BoolParityRow.Satisfied, boolDot]
          | cons value rest => simp at hvalues
      | cons head tail => simp at hlength
  | cons entry rest ih =>
      rcases row with ⟨coeff, rhs⟩
      cases coeff with
      | nil => simp at hlength
      | cons head tail =>
          cases values with
          | nil => simp at hvalues
          | cons value suffix =>
              have htail : tail.length = rest.length := by simpa using hlength
              have hsuffix : suffix.length = rest.length := by simpa using hvalues
              cases entry with
              | none =>
                  have hrest : boolBasisWellShaped rest := hshape
                  cases head with
                  | false =>
                      cases hrec : boolBasisInsert rest (tail, rhs) with
                      | none => simp [boolBasisInsert, hrec] at hresult
                      | some updated =>
                          simp [boolBasisInsert, hrec] at hresult
                          cases hresult
                          have h := ih updated (tail, rhs)
                            hrest htail hrec suffix hsuffix
                          simpa [boolBasisSatisfied,
                            BoolParityRow.Satisfied, boolDot] using h
                  | true =>
                      simp [boolBasisInsert] at hresult
                      cases hresult
                      simp [boolBasisSatisfied,
                        BoolParityRow.Satisfied, boolDot]
                      tauto
              | some pivot =>
                  have hpair : pivot.1.length = rest.length ∧
                      boolBasisWellShaped rest := by
                    simpa [boolBasisWellShaped] using hshape
                  have hpivot := hpair.1
                  have hrest := hpair.2
                  cases head with
                  | false =>
                      cases hrec : boolBasisInsert rest (tail, rhs) with
                      | none => simp [boolBasisInsert, hrec] at hresult
                      | some updated =>
                          simp [boolBasisInsert, hrec] at hresult
                          cases hresult
                          have h := ih updated (tail, rhs)
                            hrest htail hrec suffix hsuffix
                          simp only [boolBasisSatisfied,
                            BoolParityRow.Satisfied, boolDot_cons,
                            Bool.false_and, Bool.false_xor]
                          rw [h]
                          tauto
                  | true =>
                      have hxor : (boolRowXor tail pivot.1).length =
                          rest.length := by
                        rw [boolRowXor_length, htail, hpivot]
                        simp
                      cases hrec : boolBasisInsert rest
                          (boolRowXor tail pivot.1, rhs ^^ pivot.2) with
                      | none => simp [boolBasisInsert, hrec] at hresult
                      | some updated =>
                          simp [boolBasisInsert, hrec] at hresult
                          cases hresult
                          have h := ih updated
                            (boolRowXor tail pivot.1, rhs ^^ pivot.2)
                            hrest hxor hrec suffix hsuffix
                          have hdot := boolDot_rowXor tail pivot.1
                            suffix (htail.trans hpivot.symm)
                          simp only [boolBasisSatisfied,
                            BoolParityRow.Satisfied,
                            boolDot_cons, Bool.true_and] at *
                          rw [h, hdot]
                          constructor
                          · rintro ⟨hpivotEq, ⟨hrestEq, hrowEq⟩⟩
                            exact ⟨⟨hpivotEq, hrestEq⟩,
                              (pivot_equation_iff _ _ _ _ _ hpivotEq).mp hrowEq⟩
                          · rintro ⟨⟨hpivotEq, hrestEq⟩, hrowEq⟩
                            exact ⟨hpivotEq, ⟨hrestEq,
                              (pivot_equation_iff _ _ _ _ _ hpivotEq).mpr hrowEq⟩⟩

/-- Failure of triangular insertion certifies that no assignment can
satisfy the old basis together with the inserted equation. -/
theorem boolBasisInsert_none_no_solution
    (basis : BoolParityBasis) (row : BoolParityRow)
    (hshape : boolBasisWellShaped basis)
    (hlength : row.1.length = basis.length)
    (hresult : boolBasisInsert basis row = none)
    (values : List Bool) (hvalues : values.length = basis.length) :
    ¬(boolBasisSatisfied basis values ∧
        BoolParityRow.Satisfied row values) := by
  induction basis generalizing row values with
  | nil =>
      rcases row with ⟨coeff, rhs⟩
      cases coeff with
      | nil =>
          cases values with
          | nil =>
              cases rhs <;> simp [boolBasisInsert] at hresult
              simp [BoolParityRow.Satisfied, boolDot]
          | cons value rest => simp at hvalues
      | cons head tail => simp at hlength
  | cons entry rest ih =>
      rcases row with ⟨coeff, rhs⟩
      cases coeff with
      | nil => simp at hlength
      | cons head tail =>
          cases values with
          | nil => simp at hvalues
          | cons value suffix =>
              have htail : tail.length = rest.length := by simpa using hlength
              have hsuffix : suffix.length = rest.length := by simpa using hvalues
              cases entry with
              | none =>
                  have hrest : boolBasisWellShaped rest := hshape
                  cases head with
                  | false =>
                      have hrec : boolBasisInsert rest (tail, rhs) = none := by
                        simpa [boolBasisInsert] using hresult
                      have h := ih (tail, rhs) hrest htail hrec
                        suffix hsuffix
                      simpa [boolBasisSatisfied,
                        BoolParityRow.Satisfied, boolDot] using h
                  | true =>
                      simp [boolBasisInsert] at hresult
              | some pivot =>
                  have hpair : pivot.1.length = rest.length ∧
                      boolBasisWellShaped rest := by
                    simpa [boolBasisWellShaped] using hshape
                  have hpivot := hpair.1
                  have hrest := hpair.2
                  cases head with
                  | false =>
                      have hrec : boolBasisInsert rest (tail, rhs) = none := by
                        simpa [boolBasisInsert] using hresult
                      have h := ih (tail, rhs) hrest htail hrec
                        suffix hsuffix
                      simp only [boolBasisSatisfied,
                        BoolParityRow.Satisfied, boolDot_cons,
                        Bool.false_and, Bool.false_xor] at *
                      exact fun ⟨hbasis, hrow⟩ =>
                        h ⟨hbasis.2, hrow⟩
                  | true =>
                      have hxor : (boolRowXor tail pivot.1).length =
                          rest.length := by
                        rw [boolRowXor_length, htail, hpivot]
                        simp
                      have hrec : boolBasisInsert rest
                          (boolRowXor tail pivot.1, rhs ^^ pivot.2) = none := by
                        simpa [boolBasisInsert] using hresult
                      have h := ih
                        (boolRowXor tail pivot.1, rhs ^^ pivot.2)
                        hrest hxor hrec suffix hsuffix
                      have hdot := boolDot_rowXor tail pivot.1
                        suffix (htail.trans hpivot.symm)
                      simp only [boolBasisSatisfied,
                        BoolParityRow.Satisfied,
                        boolDot_cons, Bool.true_and] at *
                      rw [hdot] at h
                      intro ⟨⟨hpivotEq, hrestEq⟩, hrowEq⟩
                      apply h
                      exact ⟨hrestEq,
                        (pivot_equation_iff _ _ _ _ _ hpivotEq).mpr hrowEq⟩
end SymPlGH.Algorithm.Pfaffian
