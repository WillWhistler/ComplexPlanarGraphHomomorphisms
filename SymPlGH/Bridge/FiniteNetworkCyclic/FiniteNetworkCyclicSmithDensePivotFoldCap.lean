module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotFoldSemantics
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Source-relative cap for the complete dense Smith pivot fold

Canonical fixed-modulus coefficients, unchanged rectangular matrix
dimensions, and a valid same-width coset give one cubic bit bound for
every outer-fold state. The initial unary width pays for the binary
processed-position counter.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_finiteNetworkCyclicSmithDensePivotFoldCap := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDensePivotFoldCap := listBitEncoding N_finiteNetworkCyclicSmithDensePivotFoldCap
abbrev Row_finiteNetworkCyclicSmithDensePivotFoldCap := prodBitEncoding NL_finiteNetworkCyclicSmithDensePivotFoldCap N_finiteNetworkCyclicSmithDensePivotFoldCap
abbrev Rows_finiteNetworkCyclicSmithDensePivotFoldCap := listBitEncoding Row_finiteNetworkCyclicSmithDensePivotFoldCap
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotFoldCap.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDensePivotFoldCap
open FiniteNetworkCyclicSmithDensePivotFoldCap
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotFoldCap.PairEncoding :=
  prodBitEncoding DenseEncoding cosetEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotFoldCap.StateEncoding :=
  prodBitEncoding N_finiteNetworkCyclicSmithDensePivotFoldCap PairEncoding

/-- Binary encoding of a natural never exceeds a unary copy plus
one bit. -/
private theorem densePivotFold_natSize_le (value : ℕ) :
    N_finiteNetworkCyclicSmithDensePivotFoldCap.size value ≤ value + 1 := by
  rw [natBitEncoding_size_eq_natSize]
  apply Nat.size_le.mpr
  calc
    value < 2 ^ value := Nat.lt_two_pow_self
    _ < 2 ^ (value + 1) :=
      Nat.pow_lt_pow_right (by omega) (by omega)

/-- Every canonical intermediate matrix/coset pair of the original
shape fits one polynomial cap computed from the complete initial
pair and the fixed modulus. -/
theorem canonicalDensePivotFoldState_sourceCap
    (modulus start : ℕ)
    (original current : DenseSystemWord)
    (originalCoset currentCoset : CosetWord)
    (hvalid : DenseSystemValid modulus current)
    (hcoset : CosetValid modulus currentCoset)
    (hwidth : current.1 = original.1)
    (hrows : current.2.length = original.2.length)
    (hcosetWidth : currentCoset.1 = original.1)
    (hstart : start ≤ min original.1 original.2.length) :
    StateEncoding.size (start, (current, currentCoset)) ≤
      8192 * (N_finiteNetworkCyclicSmithDensePivotFoldCap.size modulus + 2) *
        (StateEncoding.size
          (0, (original, originalCoset)) + 1) ^ 3 := by
  let T := StateEncoding.size
    (0, (original, originalCoset))
  let S := T + 1
  let K := N_finiteNetworkCyclicSmithDensePivotFoldCap.size modulus + 2
  have hwidthPaid : original.1 ≤ T := by
    have hunary := value_le_unaryNatBitEncoding_size original.1
    have hpair : unaryNatBitEncoding.size original.1 ≤
        PairEncoding.size (original, originalCoset) := by
      simp only [PairEncoding, DenseEncoding,
        prodBitEncoding_size]
      omega
    have hstate : PairEncoding.size
        (original, originalCoset) ≤ T := by
      dsimp only [T, StateEncoding]
      simp only [prodBitEncoding_size]
      omega
    exact hunary.trans (hpair.trans hstate)
  have hstartWidth : start ≤ original.1 :=
    hstart.trans (Nat.min_le_left _ _)
  have hstartSize : N_finiteNetworkCyclicSmithDensePivotFoldCap.size start ≤ S := by
    have hbits := densePivotFold_natSize_le start
    change N_finiteNetworkCyclicSmithDensePivotFoldCap.size start ≤ T + 1
    omega
  have hdelta : StateEncoding.size
      (start, (original, originalCoset)) ≤
        2 * N_finiteNetworkCyclicSmithDensePivotFoldCap.size start + T := by
    dsimp only [T, StateEncoding]
    simp only [prodBitEncoding_size]
    omega
  have hsourceStart :
      StateEncoding.size
        (start, (original, originalCoset)) + 1 ≤ 3 * S := by
    dsimp only [S]
    omega
  have hcanonical := canonicalDenseColumnState_sourceCap
    modulus start original current originalCoset currentCoset
      hvalid hcoset hwidth hrows hcosetWidth
  have hpow :
      (StateEncoding.size
        (start, (original, originalCoset)) + 1) ^ 3 ≤
          (3 * S) ^ 3 := Nat.pow_le_pow_left hsourceStart 3
  calc
    StateEncoding.size (start, (current, currentCoset)) ≤
        256 * K *
          (StateEncoding.size
            (start, (original, originalCoset)) + 1) ^ 3 :=
          hcanonical
    _ ≤ 256 * K * (3 * S) ^ 3 := by
      exact Nat.mul_le_mul_left (256 * K) hpow
    _ ≤ 8192 * K * S ^ 3 := by
      nlinarith [Nat.zero_le (K * S ^ 3)]

/-- A standard-TM2 prints the cubic outer-fold cap from the full
initial matrix/coset packet. -/
noncomputable def densePivotFoldSourceCapProgram
    (p exponent : ℕ) :
    Program (DenseSystemWord × CosetWord) ℕ
      PairEncoding unaryNatBitEncoding := by
  let zero : Program _ ℕ PairEncoding N_finiteNetworkCyclicSmithDensePivotFoldCap :=
    constant PairEncoding N_finiteNetworkCyclicSmithDensePivotFoldCap 0
  let initial : Program _
      (ℕ × (DenseSystemWord × CosetWord))
      PairEncoding StateEncoding :=
    zero.fanout (Program.identity PairEncoding)
  exact (physicalMonomialBudget StateEncoding
    (8192 * (N_finiteNetworkCyclicSmithDensePivotFoldCap.size (p ^ exponent) + 2)) 3).comp initial

set_option maxRecDepth 2048 in
/-- The pivot fold source cap program returns the cap `8192 * (size of p ^ exponent + 2) * (state
    size + 1) ^ 3`. -/
@[simp] theorem densePivotFoldSourceCapProgram_run
    (p exponent : ℕ)
    (system : DenseSystemWord) (coset : CosetWord) :
    (densePivotFoldSourceCapProgram p exponent).run
      (system, coset) =
      8192 * (N_finiteNetworkCyclicSmithDensePivotFoldCap.size (p ^ exponent) + 2) *
        (StateEncoding.size (0, (system, coset)) + 1) ^ 3 := by
  change (physicalMonomialBudget StateEncoding
    (8192 * (N_finiteNetworkCyclicSmithDensePivotFoldCap.size (p ^ exponent) + 2)) 3).run
      (0, (system, coset)) = _
  exact physicalMonomialBudget_run StateEncoding
    (8192 * (N_finiteNetworkCyclicSmithDensePivotFoldCap.size (p ^ exponent) + 2)) 3
      (0, (system, coset))

/-- The source-paid cap bounds every ordinary fold state after any
physical prefix of the rectangular schedule. -/
theorem densePivotFold_prefix_sourceCap
    (p exponent : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (consumed remaining : List ℕ)
    (hsplit : densePivotScheduleProgram.run system =
      consumed ++ remaining) :
    StateEncoding.size
      (stateAfter (densePivotFoldClientProgram p exponent).run
        (0, (system, coset)) consumed) ≤
      (densePivotFoldSourceCapProgram p exponent).run
        (system, coset) := by
  let count := min system.1 system.2.length
  have hrange : List.range count = consumed ++ remaining := by
    simpa only [count, densePivotScheduleProgram_run] using hsplit
  have hlength : consumed.length ≤ count := by
    have h := congrArg List.length hrange
    simp only [List.length_range, List.length_append] at h
    omega
  have hconsumed : consumed = List.range consumed.length := by
    have htake := congrArg
      (fun entries : List ℕ => entries.take consumed.length) hrange
    simpa [List.take_range, hlength] using htake.symm
  let current := densePivotFoldState p exponent consumed.length
    system coset
  have hcurrent := densePivotFoldState_invariants p exponent
    consumed.length system coset hp hexponent hvalid hcoset
      hwidth hlength
  dsimp only at hcurrent
  have hstart : current.1 ≤ min system.1 system.2.length := by
    rw [hcurrent.1]
    exact hlength
  have hcap := canonicalDensePivotFoldState_sourceCap
    (p ^ exponent) current.1 system current.2.1 coset
      current.2.2 hcurrent.2.1 hcurrent.2.2.1
      hcurrent.2.2.2.1 hcurrent.2.2.2.2.1
      (hcurrent.2.2.2.2.2.1.trans hcurrent.2.2.2.1)
      hstart
  rw [densePivotFoldSourceCapProgram_run]
  have hstate :
      stateAfter (densePivotFoldClientProgram p exponent).run
        (0, (system, coset)) consumed = current := by
    rw [hconsumed]
    rfl
  rw [hstate]
  exact hcap

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
