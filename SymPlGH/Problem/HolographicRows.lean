module

public import SymPlGH.Problem.HolographicIncidence

/-!
# Coded row weights under a holographic basis change

The local signature sum is expressed in each row's physical port order.
These lemmas connect that sum to the challenge's label-indexed row
evaluator without assuming anything about the graph outside the row.
-/

@[expose] public section

namespace SymPlGH.Problem.Holographic

open SymPlGH.Statement
open scoped Matrix

variable {K : Type} [Field K] {d e : ℕ}

/-- Evaluate one labelled row on colours assigned to its ordered ports. -/
def rowLocalWeight
    (side : List (Statement.Signature K d))
    (row : Row e)
    (colour : Fin row.ports.length → Fin d) : K :=
  if hlabel : row.label < side.length then
    let signature := side.get ⟨row.label, hlabel⟩
    if harity : row.ports.length = signature.arity then
      signature.table (fun port =>
        colour (Fin.cast harity.symm port))
    else 0
  else 0

/-- The ordinary row evaluator is this local weight after reading the
colours of the row's listed edges. -/
theorem rowValue_eq_rowLocalWeight
    (side : List (Statement.Signature K d))
    (assignment : Fin e → Fin d)
    (row : Row e) :
    rowValue side assignment row =
      rowLocalWeight side row
        (fun port => assignment (row.ports.get port)) := by
  classical
  unfold rowValue rowLocalWeight
  by_cases hlabel : row.label < side.length
  · simp only [dite_eq_left hlabel]
    by_cases harity : row.ports.length =
        (side.get ⟨row.label, hlabel⟩).arity
    · simp only [dite_eq_left harity]
      congr 1
    · simp
  · simp [dite_eq_right hlabel]

/-- Reindex the transformed signature sum along an arity equality. -/
theorem leftSignature_table_cast
    (A : Matrix (Fin d) (Fin d) K)
    (signature : Statement.Signature K d)
    {ports : ℕ}
    (harity : ports = signature.arity)
    (output : Fin ports → Fin d) :
    (leftSignature A signature).table
        (fun port => output (Fin.cast harity.symm port)) =
      ∑ input : Fin ports → Fin d,
        signature.table
          (fun port => input (Fin.cast harity.symm port)) *
          ∏ port : Fin ports,
            A (input port) (output port) := by
  cases signature with
  | mk arity table =>
      cases harity
      simp [leftSignature]

/-- The table of a transformed right signature after a cast. -/
theorem rightSignature_table_cast
    (A : Matrix (Fin d) (Fin d) K)
    (signature : Statement.Signature K d)
    {ports : ℕ}
    (harity : ports = signature.arity)
    (output : Fin ports → Fin d) :
    (rightSignature A signature).table
        (fun port => output (Fin.cast harity.symm port)) =
      ∑ input : Fin ports → Fin d,
        signature.table
          (fun port => input (Fin.cast harity.symm port)) *
          ∏ port : Fin ports,
            A⁻¹ (output port) (input port) := by
  cases signature with
  | mk arity table =>
      cases harity
      simp [rightSignature]

omit [Field K] in
/-- A signature equality transports an ordered-port evaluation through
the two arity proofs. -/
theorem signatureTable_cast_congr
    (first second : Statement.Signature K d)
    (heq : first = second)
    {ports : ℕ}
    (hfirst : ports = first.arity)
    (hsecond : ports = second.arity)
    (output : Fin ports → Fin d) :
    first.table (fun port => output (Fin.cast hfirst.symm port)) =
      second.table (fun port => output (Fin.cast hsecond.symm port)) := by
  cases heq
  rfl

/-- A transformed left row is the exact sum over colours on its own
ordered physical ports. -/
theorem rowValue_leftSignature
    (A : Matrix (Fin d) (Fin d) K)
    (side : List (Statement.Signature K d))
    (assignment : Fin e → Fin d)
    (row : Row e)
    (hvalid : row.Valid side) :
    rowValue (side.map (leftSignature A)) assignment row =
      ∑ colour : Fin row.ports.length → Fin d,
        rowLocalWeight side row colour *
          ∏ port : Fin row.ports.length,
            A (colour port)
              (assignment (row.ports.get port)) := by
  classical
  obtain ⟨hlabel, harity⟩ := hvalid
  let signature := side.get ⟨row.label, hlabel⟩
  have hlabel' : row.label < (side.map (leftSignature A)).length := by
    simpa using hlabel
  have hget :
      (side.map (leftSignature A)).get ⟨row.label, hlabel'⟩ =
        leftSignature A signature := by
    simp [signature, List.get_eq_getElem]
  have harity' : row.ports.length =
      ((side.map (leftSignature A)).get ⟨row.label, hlabel'⟩).arity := by
    simpa [hget, signature] using harity
  let output : Fin row.ports.length → Fin d :=
    fun port => assignment (row.ports.get port)
  have hrow : rowValue (side.map (leftSignature A))
      assignment row =
      (leftSignature A signature).table
        (fun port => output (Fin.cast harity.symm port)) := by
    calc
      rowValue (side.map (leftSignature A)) assignment row =
          ((side.map (leftSignature A)).get ⟨row.label, hlabel'⟩).table
            (fun port => output (Fin.cast harity'.symm port)) := by
        unfold rowValue
        rw [dite_eq_left hlabel', dite_eq_left harity']
        rfl
      _ = _ := signatureTable_cast_congr _ _ hget harity' (by
        simpa [signature] using harity) output
  have htable := leftSignature_table_cast A signature harity output
  rw [hrow]
  change (leftSignature A signature).table
      (fun port => output (Fin.cast harity.symm port)) = _
  rw [htable]
  apply Finset.sum_congr rfl
  intro colour _
  have hweight : rowLocalWeight side row colour =
      signature.table (fun port =>
        colour (Fin.cast harity.symm port)) := by
    unfold rowLocalWeight
    simp [hlabel, harity, signature]
  rw [hweight]

/-- A transformed right row is the corresponding local sum with the
inverse kernel in the opposite orientation. -/
theorem rowValue_rightSignature
    (A : Matrix (Fin d) (Fin d) K)
    (side : List (Statement.Signature K d))
    (assignment : Fin e → Fin d)
    (row : Row e)
    (hvalid : row.Valid side) :
    rowValue (side.map (rightSignature A)) assignment row =
      ∑ colour : Fin row.ports.length → Fin d,
        rowLocalWeight side row colour *
          ∏ port : Fin row.ports.length,
            A⁻¹ (assignment (row.ports.get port))
              (colour port) := by
  classical
  obtain ⟨hlabel, harity⟩ := hvalid
  let signature := side.get ⟨row.label, hlabel⟩
  have hlabel' : row.label < (side.map (rightSignature A)).length := by
    simpa using hlabel
  have hget :
      (side.map (rightSignature A)).get ⟨row.label, hlabel'⟩ =
        rightSignature A signature := by
    simp [signature, List.get_eq_getElem]
  have harity' : row.ports.length =
      ((side.map (rightSignature A)).get ⟨row.label, hlabel'⟩).arity := by
    simpa [hget, signature] using harity
  let output : Fin row.ports.length → Fin d :=
    fun port => assignment (row.ports.get port)
  have hrow : rowValue (side.map (rightSignature A))
      assignment row =
      (rightSignature A signature).table
        (fun port => output (Fin.cast harity.symm port)) := by
    calc
      rowValue (side.map (rightSignature A)) assignment row =
          ((side.map (rightSignature A)).get ⟨row.label, hlabel'⟩).table
            (fun port => output (Fin.cast harity'.symm port)) := by
        unfold rowValue
        rw [dite_eq_left hlabel', dite_eq_left harity']
        rfl
      _ = _ := signatureTable_cast_congr _ _ hget harity' (by
        simpa [signature] using harity) output
  have htable := rightSignature_table_cast A signature harity output
  rw [hrow]
  change (rightSignature A signature).table
      (fun port => output (Fin.cast harity.symm port)) = _
  rw [htable]
  apply Finset.sum_congr rfl
  intro colour _
  have hweight : rowLocalWeight side row colour =
      signature.table (fun port =>
        colour (Fin.cast harity.symm port)) := by
    unfold rowLocalWeight
    simp [hlabel, harity, signature]
  rw [hweight]

end SymPlGH.Problem.Holographic
