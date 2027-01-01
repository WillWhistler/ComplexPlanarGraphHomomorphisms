module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55OriginalFieldPower

/-!
# Physical Lemma 2.38 powers as EQ₄ and source-table combinations

The paired support has two canonical four-port tables: literal EQ₄
and the original paired source. The Cayley–Hamilton coefficients of
the physical power chain multiply these two tables entrywise. This
is the table identity needed before applying a homogeneous marked-row
expansion to a complete source instance.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

noncomputable section

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Literal ordered four-port equality, including its zero entries. -/
def caiFuRightEQFourTable (bits : Fin 4 → Fin 2) : K :=
  if bits 0 = bits 1 ∧ bits 1 = bits 2 ∧ bits 2 = bits 3 then 1 else 0

private theorem paired_eq_four_eq (bits : Fin 4 → Fin 2) :
    ((bits 0 = bits 1 ∧ bits 2 = bits 3) ∧ bits 0 = bits 2) ↔
      (bits 0 = bits 1 ∧ bits 1 = bits 2 ∧ bits 2 = bits 3) := by
  constructor
  · rintro ⟨⟨h01, h23⟩, h02⟩
    exact ⟨h01, h01.symm.trans h02, h23⟩
  · rintro ⟨h01, h12, h23⟩
    exact ⟨⟨h01, h23⟩, h01.trans h12⟩

private theorem eqFourTable_paired (bits : Fin 4 → Fin 2) :
    caiFuRightEQFourTable (K := K) bits =
      if bits 0 = bits 1 ∧ bits 2 = bits 3 then
        (if bits 0 = bits 2 then 1 else 0)
      else 0 := by
  by_cases hpair : bits 0 = bits 1 ∧ bits 2 = bits 3
  · by_cases heq : bits 0 = bits 2
    · have hall := (paired_eq_four_eq bits).mp ⟨hpair, heq⟩
      simp [caiFuRightEQFourTable, hpair, hall]
    · have hnall : ¬(bits 0 = bits 1 ∧ bits 1 = bits 2 ∧ bits 2 = bits 3) := by
        intro hall
        exact heq ((paired_eq_four_eq bits).mpr hall).2
      simp [caiFuRightEQFourTable, hpair]
  · have hnall : ¬(bits 0 = bits 1 ∧ bits 1 = bits 2 ∧ bits 2 = bits 3) := by
      intro hall
      exact hpair ((paired_eq_four_eq bits).mpr hall).1
    simp [caiFuRightEQFourTable, hpair, hnall]

omit [Field K] in
private theorem outerBlock_paired_entry
    (table : (Fin 4 → Fin 2) → K) (i j : Fin 2) :
    table ![i,i,j,j] = caiFuFourOuterBlock table i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- An arbitrary paired-only four-port tensor is completely
determined by its active two-by-two outer block. -/
theorem caiFuFourPairedOnly_table_eq_outerBlock
    (table : (Fin 4 → Fin 2) → K)
    (hsupport : CaiFuFourPairedOnly table)
    (bits : Fin 4 → Fin 2) :
    table bits =
      if bits 0 = bits 1 ∧ bits 2 = bits 3 then
        caiFuFourOuterBlock table (bits 0) (bits 2)
      else 0 := by
  by_cases hpair : bits 0 = bits 1 ∧ bits 2 = bits 3
  · have hbits : bits = ![bits 0,bits 0,bits 2,bits 2] := by
      funext i
      fin_cases i <;> simp [hpair.1, hpair.2]
    calc
      table bits = table ![bits 0,bits 0,bits 2,bits 2] :=
        congrArg table hbits
      _ = caiFuFourOuterBlock table (bits 0) (bits 2) :=
        outerBlock_paired_entry table (bits 0) (bits 2)
      _ = if bits 0 = bits 1 ∧ bits 2 = bits 3 then
          caiFuFourOuterBlock table (bits 0) (bits 2) else 0 := by
        simp only [hpair, true_and, ite_true]
  · have hbad : bits 0 ≠ bits 1 ∨ bits 2 ≠ bits 3 := by tauto
    simp only [hpair, ↓reduceIte]
    exact hsupport bits hbad

/-- A physical four-port power is exactly the linear combination of
right EQ₄ and the original paired tensor, with coefficients computed
in the source field. -/
theorem caiFuFourPowerBoundary_linearCombination
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (hsupport : CaiFuFourPairedOnly source.sourceValue)
    (n : ℕ) (bits : Fin 4 → Fin 2) :
    let A := caiFuFourOuterBlock source.sourceValue
    let pair := binaryMatrixPowerPair A.trace A.det (n + 1)
    (caiFuFourPowerBoundary caps source n).sourceValue bits =
      pair.1 * caiFuRightEQFourTable bits +
        pair.2 * source.sourceValue bits := by
  dsimp only
  have hpower := caiFuFourPowerBoundary_originalFieldPair
    caps source hsupport n bits
  dsimp only at hpower
  rw [hpower, caiFuFourPairedOnly_table_eq_outerBlock
    source.sourceValue hsupport bits, eqFourTable_paired]
  by_cases hpair : bits 0 = bits 1 ∧ bits 2 = bits 3
  · simp only [hpair, true_and, ite_true]
  · simp only [hpair, ite_false, mul_zero, add_zero]

end

end SymPlGH.Bridge
