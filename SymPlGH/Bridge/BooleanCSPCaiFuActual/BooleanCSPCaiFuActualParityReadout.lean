module

public import SymPlGH.Bridge.Palette.PalettePositiveNegativePositiveBundleSum
public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaAtArity
public import SymPlGH.Core.CaiFuParityReadout

/-!
# Cai–Fu's parity readout as an actual planar palette boundary

An all-positive even-parity corolla is attached to every port of an
all-negative boundary, leaving the parity corolla's first port open.
The bundle construction performs ordered adjacent joins, and its
finite-sum theorem identifies the resulting unary table exactly.
The parity corolla is an explicit palette resource; this file does
not assert that it can be synthesized from arbitrary `EQᶜ`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open scoped Classical BigOperators

variable {F : Type} [Field F]

/-- Regard an all-negative boundary as the zero-output operator
expected by the physical bundle constructor. -/
def caiFuRightInputBoundary (palette : Palette F 2) (arity : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin arity => false)) :
    PaletteFormalBoundary palette (oppositeParallelWord arity 0) :=
  ((right.castPortCount (by omega : arity = arity + 0)).relabelColour
    (by
      funext port
      simp [oppositeParallelWord]))

/-- The right input boundary has the values of the right boundary. -/
theorem caiFuRightInputBoundary_value (palette : Palette F 2)
    (arity : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin arity => false))
    (middle : Fin arity → Fin 2) :
    (caiFuRightInputBoundary palette arity right).sourceValue
        (Fin.append middle (Fin.elim0 : Fin 0 → Fin 2)) =
      right.sourceValue middle := by
  simp [caiFuRightInputBoundary,
    PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_castPortCount]

/-- The actual planar contraction of the parity host with a right
boundary. The sole surviving port is the host's first port. -/
def caiFuActualParityReadoutBoundary (palette : Palette F 2)
    (arity : ℕ)
    (parity : PaletteFormalBoundary palette
      (fun _ : Fin (1 + arity) => true))
    (right : PaletteFormalBoundary palette
      (fun _ : Fin arity => false)) :
    PaletteFormalBoundary palette (fun _ : Fin (1 + 0) => true) :=
  applyLastPositiveBlockOperator 1 arity 0 (by omega)
    palette parity (caiFuRightInputBoundary palette arity right)

/-- Ordered physical contraction is the expected parity tensor sum.
The reversal records the cyclic seam of the planar bundle. -/
theorem caiFuActualParityReadoutBoundary_sum
    (palette : Palette F 2) (arity : ℕ)
    (parity : PaletteFormalBoundary palette
      (fun _ : Fin (1 + arity) => true))
    (right : PaletteFormalBoundary palette
      (fun _ : Fin arity => false))
    (output : Fin 2) :
    (caiFuActualParityReadoutBoundary palette arity parity right).sourceValue
        ![output] =
      ∑ middle : Fin arity → Fin 2,
        parity.sourceValue
            (Fin.append ![output] (middle ∘ Fin.revPerm)) *
          right.sourceValue middle := by
  have h := applyLastPositiveBlockOperator_sum_value
    1 arity 0 (by omega) palette parity
    (caiFuRightInputBoundary palette arity right)
    ![output] (Fin.elim0 : Fin 0 → Fin 2)
  have houtput :
      Fin.append ![output] (Fin.elim0 : Fin 0 → Fin 2) =
        ![output] := by
    funext port
    fin_cases port
    rfl
  rw [houtput] at h
  change (caiFuActualParityReadoutBoundary palette arity parity right).sourceValue
    ![output] = _ at h
  simpa only [caiFuRightInputBoundary_value] using h

/-- With the even-parity host table, the physical unary is exactly
the algebraic readout of the right boundary's table. -/
theorem caiFuActualParityReadoutBoundary_value
    (palette : Palette F 2) (arity : ℕ)
    (parity : PaletteFormalBoundary palette
      (fun _ : Fin (1 + arity) => true))
    (right : PaletteFormalBoundary palette
      (fun _ : Fin arity => false))
    (hparity : ∀ (output : Fin 2) (middle : Fin arity → Fin 2),
      parity.sourceValue
          (Fin.append ![output] (middle ∘ Fin.revPerm)) =
        if (booleanHammingWeight middle + output.val) % 2 = 0
          then 1 else 0)
    (output : Fin 2) :
    (caiFuActualParityReadoutBoundary palette arity parity right).sourceValue
        ![output] =
      evenParityReadout
        ({arity := arity, table := right.sourceValue} :
          SymPlGH.Statement.Signature F 2)
        output := by
  rw [caiFuActualParityReadoutBoundary_sum]
  unfold evenParityReadout
  apply Finset.sum_congr rfl
  intro middle _
  rw [hparity]
  split_ifs <;> simp

/-- A named `EQᶜ` parity gate in the finite palette. The table
equation includes the reversal at the planar gluing seam. -/
structure CaiFuEvenParityGateResource
    (palette : Palette F 2) (arity : ℕ) where
  label : Fin palette.left.length
  arityEq : (palette.left.get label).arity = 1 + arity
  table : ∀ (output : Fin 2) (middle : Fin arity → Fin 2),
    (palette.left.get label).table
        ((Fin.append ![output] (middle ∘ Fin.revPerm)) ∘
          Fin.cast arityEq) =
      if (booleanHammingWeight middle + output.val) % 2 = 0
        then 1 else 0

/-- The resource supplies an actual left palette corolla, including
its port order and planar embedding. -/
def CaiFuEvenParityGateResource.boundary
    {palette : Palette F 2} {arity : ℕ}
    (gate : CaiFuEvenParityGateResource palette arity) :
    PaletteFormalBoundary palette
      (fun _ : Fin (1 + arity) => true) :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity palette false
    gate.label (1 + arity) gate.arityEq

/-- The boundary value of the even-parity gate is one when the output bit and the middle bits have
    even total weight and zero otherwise. -/
theorem CaiFuEvenParityGateResource.boundary_table
    {palette : Palette F 2} {arity : ℕ}
    (gate : CaiFuEvenParityGateResource palette arity)
    (output : Fin 2) (middle : Fin arity → Fin 2) :
    gate.boundary.sourceValue
        (Fin.append ![output] (middle ∘ Fin.revPerm)) =
      if (booleanHammingWeight middle + output.val) % 2 = 0
        then 1 else 0 := by
  have hsource : gate.boundary.sourceValue =
      fun assignment => (palette.left.get gate.label).table
        (assignment ∘ Fin.cast gate.arityEq) := by
    simpa [CaiFuEvenParityGateResource.boundary, paletteSide] using
      (PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue
        palette false gate.label (1 + arity) gate.arityEq)
  rw [hsource]
  exact gate.table output middle

/-- The parity readout of a right boundary sums its values over the words whose Hamming parity
    matches the output bit. -/
theorem CaiFuEvenParityGateResource.actualReadout_value
    {palette : Palette F 2} {arity : ℕ}
    (gate : CaiFuEvenParityGateResource palette arity)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin arity => false))
    (output : Fin 2) :
    (caiFuActualParityReadoutBoundary palette arity
        gate.boundary right).sourceValue ![output] =
      evenParityReadout
        ({arity := arity, table := right.sourceValue} :
          SymPlGH.Statement.Signature F 2) output :=
  caiFuActualParityReadoutBoundary_value palette arity
    gate.boundary right gate.boundary_table output

/-- A Boolean word other than all ones has strictly smaller weight
than its arity. -/
theorem booleanHammingWeight_lt_arity_of_ne_ones
    {arity : ℕ} (bits : Fin arity → Fin 2)
    (hne : bits ≠ fun _ => 1) :
    booleanHammingWeight bits < arity := by
  classical
  have hport : ∃ port : Fin arity, bits port ≠ 1 := by
    by_contra hnone
    have hall : ∀ port, bits port = 1 := by
      intro port
      by_contra hbit
      exact hnone ⟨port, hbit⟩
    exact hne (funext hall)
  obtain ⟨port, hbit⟩ := hport
  calc
    booleanHammingWeight bits =
        ∑ index : Fin arity, (bits index).val := rfl
    _ < ∑ _index : Fin arity, (1 : ℕ) := by
      apply Finset.sum_lt_sum
      · intro index _
        have := (bits index).isLt
        omega
      · refine ⟨port, Finset.mem_univ _, ?_⟩
        have := (bits port).isLt
        have hzero : bits port = 0 := by
          apply Fin.ext
          have hval : (bits port).val ≠ 1 := by
            intro hval
            exact hbit (Fin.ext hval)
          omega
        simp [hzero]
    _ = arity := by simp

/-- If an all-ones odd assignment is minimum among the source's
supported odd assignments, it is the only supported odd assignment.
This is the unpinned special case of Cai–Fu's first branch. -/
theorem uniqueOdd_of_minimal_allOnes
    (signature : SymPlGH.Statement.Signature F 2)
    (hminimal : ∀ bits, signature.table bits ≠ 0 →
      booleanHammingWeight bits % 2 = 1 →
        signature.arity ≤ booleanHammingWeight bits) :
    ∀ bits, signature.table bits ≠ 0 →
      booleanHammingWeight bits % 2 = 1 →
        bits = fun _ => 1 := by
  intro bits hnonzero hodd
  by_contra hne
  have hlt := booleanHammingWeight_lt_arity_of_ne_ones bits hne
  have hle := hminimal bits hnonzero hodd
  omega

end SymPlGH.Bridge
