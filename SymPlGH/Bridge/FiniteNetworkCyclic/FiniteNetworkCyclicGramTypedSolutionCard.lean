module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicGramComponentRowsProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicGramPreimageCountExact

/-!
# The paid Gram Smith count as a typed matrix kernel

The Smith preimage theorem counts canonical numeric solutions. This
module identifies those solutions with the kernel of the same printed
Gram row map over the chosen prime power, so CRT can be applied to
the paid count.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped Classical BigOperators

private theorem gramTypedRowHom_value
    (modulus : ℕ) [NeZero modulus]
    (rows : List (List ℕ))
    (coefficients : Fin rows.length → ZMod modulus)
    (row : Fin rows.length) :
    denseCyclicRowValue modulus rows.length
      (rows[row.val]?.getD [])
      (List.ofFn fun i => (coefficients i).val) =
    gramTypedRowHom modulus rows.length rows coefficients row := by
  unfold denseCyclicRowValue gramTypedRowHom
  apply Finset.sum_congr rfl
  intro column _
  simp [ZMod.natCast_val, mul_comm]

/-- On canonical square rows, a typed coefficient vector solves the
raw homogeneous dense system precisely when the printed Gram row map
annihilates it. -/
theorem rawPrimePowerGramDenseSolution_iff_gramKernel
    (p exponent width : ℕ) (hp : p.Prime)
    (hexponent : 0 < exponent)
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord
      (p ^ exponent) width rows)
    (coefficients : Fin rows.length → ZMod (p ^ exponent)) :
    DenseSystemSolution (p ^ exponent)
      (rawPrimePowerGramDenseSystem rows)
      (List.ofFn fun i => (coefficients i).val) ↔
    gramTypedRowHom (p ^ exponent) rows.length rows
      coefficients = 0 := by
  letI : NeZero (p ^ exponent) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos exponent)⟩
  constructor
  · intro hsolution
    funext row
    have hmem : ((rows[row.val]?.getD []), 0) ∈
        (rawPrimePowerGramDenseSystem rows).2 := by
      change ((rows[row.val]?.getD []), 0) ∈
        rows.map fun data => (data, 0)
      rw [List.getElem?_eq_getElem row.isLt]
      exact List.mem_map.mpr
        ⟨rows[row.val], List.getElem_mem row.isLt, rfl⟩
    have h := hsolution.2.2.2 _ hmem
    simp only [rawPrimePowerGramDenseSystem,
      Nat.cast_zero] at h
    rw [gramTypedRowHom_value] at h
    simpa using h
  · intro hzero
    refine ⟨rawPrimePowerGramDenseSystem_valid
      p exponent width hp hexponent rows hrows,
      by simp [rawPrimePowerGramDenseSystem],
      ?_, ?_⟩
    · intro value hvalue
      obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hvalue
      exact ZMod.val_lt _
    · intro denseRow hdense
      obtain ⟨sourceRow, hsource, rfl⟩ :=
        List.mem_map.mp hdense
      obtain ⟨row, hget⟩ := List.mem_iff_get.mp hsource
      subst sourceRow
      have h := congrFun hzero row
      simp only [rawPrimePowerGramDenseSystem,
        Nat.cast_zero]
      have hvalue := gramTypedRowHom_value
        (p ^ exponent) rows coefficients row
      simp only [List.getElem?_eq_getElem row.isLt,
        Option.getD_some] at hvalue
      simp only [List.get_eq_getElem]
      rw [hvalue]
      simpa using h

/-- The actual paid prime-power Smith count is the cardinality of the
typed kernel of the same canonical physical square. -/
theorem primePowerGramSmithPreimageCountProgram_exact_gramKernel
    (p exponent width : ℕ) (hp : p.Prime)
    (hexponent : 0 < exponent)
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord
      (p ^ exponent) width rows) :
    (primePowerGramSmithPreimageCountProgram p exponent
      (pow_pos hp.pos exponent)).run rows =
    Nat.card (gramTypedRowHom (p ^ exponent)
      rows.length rows).ker := by
  letI : NeZero (p ^ exponent) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos exponent)⟩
  rw [primePowerGramSmithPreimageCountProgram_exact_typed
    p exponent width hp hexponent rows hrows]
  exact Nat.card_congr (Equiv.subtypeEquiv
    (Equiv.refl (Fin rows.length → ZMod (p ^ exponent)))
    (fun coefficients =>
      rawPrimePowerGramDenseSolution_iff_gramKernel
        p exponent width hp hexponent rows hrows
          coefficients))

/-- Entrywise reduction at the chosen modulus does not change the
typed Gram kernel cardinality. -/
theorem gramTypedRowHom_component_kernelCard
    (modulus : ℕ) (hpositive : 0 < modulus)
    (width : ℕ)
    (rows : List (List ℕ)) :
    Nat.card
      (gramTypedRowHom modulus width
        (gramComponentRows modulus rows)).ker =
    Nat.card (gramTypedRowHom modulus width rows).ker := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt hpositive⟩
  have hhom : gramTypedRowHom modulus width
        (gramComponentRows modulus rows) =
      gramTypedRowHom modulus width rows := by
    apply AddMonoidHom.ext
    intro coefficients
    funext row
    unfold gramTypedRowHom
    change (∑ column : Fin width,
        (((gramComponentRows modulus rows)[row.val]?.getD [])[column.val]?.getD 0 :
          ZMod modulus) *
          coefficients column) =
      ∑ column : Fin width,
        ((rows[row.val]?.getD [])[column.val]?.getD 0 :
          ZMod modulus) * coefficients column
    apply Finset.sum_congr rfl
    intro column _
    rw [gramComponentRows_read modulus hpositive rows]
    simp only [ZMod.natCast_mod]
  rw [hhom]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
