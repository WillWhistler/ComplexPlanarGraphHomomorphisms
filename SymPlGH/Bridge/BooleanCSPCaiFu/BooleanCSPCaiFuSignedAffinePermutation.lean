module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSignedAffineTensor
public import SymPlGH.Problem.Matching.MatchingBoolIncidenceBridge

/-!
# Signed affine data under Boolean port permutations

The tensor decomposition of Cai–Fu product-type primitives can be
reordered without changing the affine class. Each printed support row
is permuted at the coefficient level, and the sign product follows
the same port equivalence.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian
open scoped Classical BigOperators

variable {K : Type} [Field K]

/-- Reindex the physical columns of one width-`n` Boolean row. The
default only gives total behaviour for a malformed input row. -/
def caiFuSignedPermuteRow {n : ℕ}
    (permutation : Fin n ≃ Fin n)
    (row : BoolParityRow) : BoolParityRow :=
  (List.ofFn fun newPort : Fin n =>
    row.1.getD (permutation.symm newPort).val false,
   row.2)

/-- Permuting a signed row keeps its width. -/
@[simp] theorem caiFuSignedPermuteRow_width {n : ℕ}
    (permutation : Fin n ≃ Fin n)
    (row : BoolParityRow) :
    (caiFuSignedPermuteRow permutation row).1.length = n := by
  simp [caiFuSignedPermuteRow]

private theorem caiFuSignedRow_coeff_ofFn {n : ℕ}
    (row : BoolParityRow)
    (hwidth : row.1.length = n) :
    row.1 = List.ofFn (fun port : Fin n =>
      row.1.getD port.val false) := by
  apply List.ext_getElem
  · simp [hwidth]
  · intro index hleft hright
    simp only [List.getElem_ofFn]
    rw [List.getD_eq_getElem]

/-- Permuting a complete support row is the same as permuting the
assignment read by the original row. -/
theorem caiFuSignedPermuteRow_satisfied_iff {n : ℕ}
    (permutation : Fin n ≃ Fin n)
    (row : BoolParityRow)
    (hwidth : row.1.length = n)
    (bits : Fin n → Fin 2) :
    BoolParityRow.Satisfied
      (caiFuSignedPermuteRow permutation row)
      (List.ofFn fun port => decide (bits port = 1)) ↔
    BoolParityRow.Satisfied row
      (List.ofFn fun port =>
        decide (bits (permutation port) = 1)) := by
  let coeff : Fin n → Bool := fun port =>
    row.1.getD port.val false
  have hrowList : row.1 = List.ofFn coeff :=
    caiFuSignedRow_coeff_ofFn row hwidth
  have hconverted :
      boolParityValue
        (boolDot row.1
          (List.ofFn fun port : Fin n =>
            decide (bits (permutation port) = 1))) =
      ∑ port : Fin n,
        boolParityValue (coeff port) *
          boolParityValue
            (decide (bits (permutation port) = 1)) := by
    conv_lhs => rw [hrowList]
    exact boolParityValue_boolDot_ofFn n coeff
      (fun port => decide (bits (permutation port) = 1))
  have hdot :
      boolDot
        (List.ofFn fun port : Fin n =>
          row.1.getD (permutation.symm port).val false)
        (List.ofFn fun port : Fin n =>
          decide (bits port = 1)) =
      boolDot row.1
        (List.ofFn fun port : Fin n =>
          decide (bits (permutation port) = 1)) := by
    apply boolParityValue_injective
    calc
      _ = ∑ newPort : Fin n,
            boolParityValue (coeff (permutation.symm newPort)) *
              boolParityValue (decide (bits newPort = 1)) :=
          boolParityValue_boolDot_ofFn n _ _
      _ = ∑ oldPort : Fin n,
            boolParityValue (coeff oldPort) *
              boolParityValue
                (decide (bits (permutation oldPort) = 1)) := by
          symm
          apply Fintype.sum_equiv permutation
            (fun oldPort : Fin n =>
              boolParityValue (coeff oldPort) *
                boolParityValue
                  (decide (bits (permutation oldPort) = 1)))
            (fun newPort : Fin n =>
              boolParityValue (coeff (permutation.symm newPort)) *
                boolParityValue (decide (bits newPort = 1)))
          intro oldPort
          simp
      _ = _ := hconverted.symm
  simp only [BoolParityRow.Satisfied,
    caiFuSignedPermuteRow, hdot]

/-- Reorder a table by sending each old port to its new location. -/
def caiFuSignedPermuteTable {n : ℕ}
    (permutation : Fin n ≃ Fin n)
    (table : (Fin n → Fin 2) → K)
    (bits : Fin n → Fin 2) : K :=
  table (fun oldPort => bits (permutation oldPort))

/-- The signed phase is invariant under a simultaneous permutation of the selection and the bits. -/
theorem caiFuSignedPhase_permute {n : ℕ}
    (permutation : Fin n ≃ Fin n)
    (selected : Fin n → Bool)
    (bits : Fin n → Fin 2) :
    caiFuSignedPhase (K := K)
      (fun newPort => selected (permutation.symm newPort)) bits =
    caiFuSignedPhase selected
      (fun oldPort => bits (permutation oldPort)) := by
  unfold caiFuSignedPhase
  symm
  apply Fintype.prod_equiv permutation
    (fun oldPort : Fin n =>
      if selected oldPort &&
          decide (bits (permutation oldPort) = 1)
      then (-1 : K) else 1)
    (fun newPort : Fin n =>
      if selected (permutation.symm newPort) &&
          decide (bits newPort = 1)
      then (-1 : K) else 1)
  intro oldPort
  simp

/-- Reindex the support equations and sign phase with the physical ports. -/
noncomputable def CaiFuSignedAffineData.permute
    {n : ℕ} {table : (Fin n → Fin 2) → K}
    (data : CaiFuSignedAffineData table)
    (permutation : Fin n ≃ Fin n) :
    CaiFuSignedAffineData
      (caiFuSignedPermuteTable permutation table) where
  supportRows := data.supportRows.map
    (caiFuSignedPermuteRow permutation)
  supportWidth := by
    intro row hmem
    obtain ⟨original, _, rfl⟩ := List.mem_map.mp hmem
    exact caiFuSignedPermuteRow_width permutation original
  scalar := data.scalar
  selected := fun newPort =>
    data.selected (permutation.symm newPort)
  exact := by
    intro bits
    let oldBits : Fin n → Fin 2 :=
      fun oldPort => bits (permutation oldPort)
    have hrows :
        (∀ row ∈ data.supportRows.map
            (caiFuSignedPermuteRow permutation),
          BoolParityRow.Satisfied row
            (List.ofFn fun port => decide (bits port = 1))) ↔
        (∀ row ∈ data.supportRows,
          BoolParityRow.Satisfied row
            (List.ofFn fun port =>
              decide (oldBits port = 1))) := by
      constructor
      · intro hall row hmem
        exact (caiFuSignedPermuteRow_satisfied_iff
          permutation row (data.supportWidth row hmem) bits).mp
            (hall (caiFuSignedPermuteRow permutation row)
              (List.mem_map_of_mem hmem))
      · intro hall row hmem
        obtain ⟨original, horiginal, rfl⟩ :=
          List.mem_map.mp hmem
        exact (caiFuSignedPermuteRow_satisfied_iff
          permutation original
          (data.supportWidth original horiginal) bits).mpr
            (hall original horiginal)
    have hphase := caiFuSignedPhase_permute
      (K := K) permutation data.selected bits
    change table oldBits = _
    rw [data.exact oldBits]
    by_cases hsupport : ∀ row ∈ data.supportRows,
        BoolParityRow.Satisfied row
          (List.ofFn fun port => decide (oldBits port = 1))
    · rw [ite_eq_left hsupport, ite_eq_left (hrows.mpr hsupport)]
      exact congrArg (fun phase => data.scalar * phase) hphase.symm
    · rw [ite_eq_right hsupport, ite_eq_right (fun h => hsupport (hrows.mp h))]

end SymPlGH.Bridge
