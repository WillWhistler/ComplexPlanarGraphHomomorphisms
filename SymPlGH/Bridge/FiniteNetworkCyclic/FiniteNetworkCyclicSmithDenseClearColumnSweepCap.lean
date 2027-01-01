module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseClearColumnSweepCorrect
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseClearRowSweepCap

/-!
# Source-relative cap for dense column and coset sweeps

The fixed modulus bounds every canonical matrix coefficient and every
coset coordinate. Each column shear retains the matrix dimensions,
coset dimension, and generator count. Thus the complete matrix/coset
state has a polynomial bit bound in its original physical source.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_finiteNetworkCyclicSmithDenseClearColumnSweepCap := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDenseClearColumnSweepCap := listBitEncoding N_finiteNetworkCyclicSmithDenseClearColumnSweepCap
private abbrev NLL := listBitEncoding NL_finiteNetworkCyclicSmithDenseClearColumnSweepCap
abbrev Row_finiteNetworkCyclicSmithDenseClearColumnSweepCap := prodBitEncoding NL_finiteNetworkCyclicSmithDenseClearColumnSweepCap N_finiteNetworkCyclicSmithDenseClearColumnSweepCap
abbrev Rows_finiteNetworkCyclicSmithDenseClearColumnSweepCap := listBitEncoding Row_finiteNetworkCyclicSmithDenseClearColumnSweepCap
noncomputable abbrev FiniteNetworkCyclicSmithDenseClearColumnSweepCap.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseClearColumnSweepCap
open FiniteNetworkCyclicSmithDenseClearColumnSweepCap
private noncomputable abbrev MatrixState :=
  prodBitEncoding N_finiteNetworkCyclicSmithDenseClearColumnSweepCap DenseEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDenseClearColumnSweepCap.PairEncoding :=
  prodBitEncoding DenseEncoding cosetEncoding
noncomputable abbrev State_finiteNetworkCyclicSmithDenseClearColumnSweepCap :=
  prodBitEncoding N_finiteNetworkCyclicSmithDenseClearColumnSweepCap PairEncoding

private theorem natEncoding_size_le_succ_self (value : ℕ) :
    N_finiteNetworkCyclicSmithDenseClearColumnSweepCap.size value ≤ value + 1 := by
  rw [natBitEncoding_size_eq_natSize]
  apply Nat.size_le.mpr
  calc
    value < 2 ^ value := Nat.lt_two_pow_self
    _ < 2 ^ (value + 1) :=
      Nat.pow_lt_pow_right (by omega) (by omega)

/-- A valid coset's offset and generator frames have a quadratic bit
bound in its declared dimension at fixed modulus. -/
theorem canonicalCoset_size_le
    (modulus : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset) :
    cosetEncoding.size coset ≤
      16 * (N_finiteNetworkCyclicSmithDenseClearColumnSweepCap.size modulus + 2) * (coset.1 + 1) ^ 2 := by
  let n := coset.1
  let K := N_finiteNetworkCyclicSmithDenseClearColumnSweepCap.size modulus + 2
  let wordBound := 2 * (n * (N_finiteNetworkCyclicSmithDenseClearColumnSweepCap.size modulus + 1) + 1)
  have hoffset : NL_finiteNetworkCyclicSmithDenseClearColumnSweepCap.size coset.2.1 ≤ wordBound := by
    simpa [wordBound, n, hvalid.2.1] using
      canonicalCoefficientList_size_le modulus coset.2.1
        hvalid.2.2.1
  have hgenerators : ∀ generator ∈ coset.2.2,
      NL_finiteNetworkCyclicSmithDenseClearColumnSweepCap.size generator ≤ wordBound := by
    intro generator hgenerator
    have hg := hvalid.2.2.2.2 generator hgenerator
    simpa [wordBound, n, hg.1] using
      canonicalCoefficientList_size_le modulus generator hg.2
  have hlist := listEncodingTokenCount_le NL_finiteNetworkCyclicSmithDenseClearColumnSweepCap coset.2.2
    wordBound hgenerators
  have hgenFrames : NLL.size coset.2.2 ≤
      2 * (coset.2.2.length * (wordBound + 1) + 1) := by
    rw [listBitEncoding_size]
    omega
  have hgenCount : coset.2.2.length ≤ n := hvalid.2.2.2.1
  have hgenFramesBound : NLL.size coset.2.2 ≤
      2 * (n * (wordBound + 1) + 1) := by
    calc
      _ ≤ 2 * (coset.2.2.length * (wordBound + 1) + 1) :=
        hgenFrames
      _ ≤ 2 * (n * (wordBound + 1) + 1) := by
        exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right
          (Nat.mul_le_mul_right (wordBound + 1) hgenCount) 1)
  have hnsize := natEncoding_size_le_succ_self n
  have hK : 2 ≤ K := by dsimp [K]; omega
  have hsize : cosetEncoding.size coset ≤
      2 * (n + 1) + 2 * wordBound +
        2 * (n * (wordBound + 1) + 1) + 2 := by
    simp only [cosetEncoding, prodBitEncoding_size]
    dsimp only [N_finiteNetworkCyclicSmithDenseClearColumnSweepCap, NL_finiteNetworkCyclicSmithDenseClearColumnSweepCap, NLL] at *
    change 2 * natBitEncoding.size n + 1 +
      (2 * (listBitEncoding natBitEncoding).size coset.2.1 + 1 +
        (listBitEncoding (listBitEncoding natBitEncoding)).size coset.2.2) ≤ _
    omega
  dsimp [wordBound, K, n] at *
  nlinarith

/-- The full source pays for the matrix state and the declared unary
dimension of every same-width coset. -/
private theorem denseColumnSource_size_bounds
    (start : ℕ) (system : DenseSystemWord)
    (coset : CosetWord) :
    MatrixState.size (start, system) ≤
        State_finiteNetworkCyclicSmithDenseClearColumnSweepCap.size (start, (system, coset)) ∧
      system.1 ≤ State_finiteNetworkCyclicSmithDenseClearColumnSweepCap.size (start, (system, coset)) := by
  simp only [MatrixState, State_finiteNetworkCyclicSmithDenseClearColumnSweepCap, PairEncoding, DenseEncoding,
    prodBitEncoding_size, unaryNatBitEncoding_size]
  omega

/-- Canonical matrix and coset states of the original shape have
one fixed cubic source-relative bit cap. -/
theorem canonicalDenseColumnState_sourceCap
    (modulus start : ℕ)
    (original current : DenseSystemWord)
    (originalCoset currentCoset : CosetWord)
    (hvalid : DenseSystemValid modulus current)
    (hcoset : CosetValid modulus currentCoset)
    (hwidth : current.1 = original.1)
    (hrows : current.2.length = original.2.length)
    (hcosetWidth : currentCoset.1 = original.1) :
    State_finiteNetworkCyclicSmithDenseClearColumnSweepCap.size (start, (current, currentCoset)) ≤
      256 * (N_finiteNetworkCyclicSmithDenseClearColumnSweepCap.size modulus + 2) *
        (State_finiteNetworkCyclicSmithDenseClearColumnSweepCap.size (start, (original, originalCoset)) + 1) ^ 3 := by
  let T := State_finiteNetworkCyclicSmithDenseClearColumnSweepCap.size (start, (original, originalCoset))
  let S := T + 1
  let K := N_finiteNetworkCyclicSmithDenseClearColumnSweepCap.size modulus + 2
  have hinput := denseColumnSource_size_bounds start original originalCoset
  have hmatrix := canonicalDenseState_sourceCap modulus start
    original current hvalid hwidth hrows
  have hmatrixSource : MatrixState.size (start, original) ≤ T := hinput.1
  have hmatrixBound : MatrixState.size (start, current) ≤
      64 * K * S ^ 3 := by
    have hpow : (MatrixState.size (start, original) + 1) ^ 3 ≤ S ^ 3 :=
      Nat.pow_le_pow_left (by dsimp [S, T]; omega) 3
    dsimp [MatrixState, K] at hmatrixSource ⊢
    calc
      _ ≤ 64 * K * (MatrixState.size (start, original) + 1) ^ 3 :=
        hmatrix
      _ ≤ 64 * K * S ^ 3 := Nat.mul_le_mul_left _ hpow
  have hcosetSize := canonicalCoset_size_le modulus currentCoset hcoset
  have hdim : currentCoset.1 ≤ T := by
    rw [hcosetWidth]
    exact hinput.2
  have hdimPow : (currentCoset.1 + 1) ^ 2 ≤ S ^ 2 :=
    Nat.pow_le_pow_left (by dsimp [S, T]; omega) 2
  have hS : 1 ≤ S := by dsimp [S]; omega
  have hS3 : S ^ 2 ≤ S ^ 3 := by
    calc
      S ^ 2 ≤ S ^ 2 * S := by
        simpa only [mul_one] using Nat.mul_le_mul_left (S ^ 2) hS
      _ = S ^ 3 := by ring
  have hcosetBound : cosetEncoding.size currentCoset ≤
      16 * K * S ^ 3 := by
    calc
      _ ≤ 16 * K * (currentCoset.1 + 1) ^ 2 := hcosetSize
      _ ≤ 16 * K * S ^ 2 := Nat.mul_le_mul_left _ hdimPow
      _ ≤ 16 * K * S ^ 3 := Nat.mul_le_mul_left _ hS3
  have hstate : State_finiteNetworkCyclicSmithDenseClearColumnSweepCap.size (start, (current, currentCoset)) ≤
      2 * MatrixState.size (start, current) +
        cosetEncoding.size currentCoset + 1 := by
    simp only [State_finiteNetworkCyclicSmithDenseClearColumnSweepCap, MatrixState, PairEncoding,
      prodBitEncoding_size]
    omega
  have hK : 2 ≤ K := by dsimp [K]; omega
  have hS3Pos : 1 ≤ S ^ 3 := by
    exact pow_pos (by omega : 0 < S) _
  dsimp [K, S, T] at *
  nlinarith

/-- Every consumed physical suffix-column prefix satisfies the
same cap derived from the complete original matrix/coset word. -/
theorem denseClearColumnFold_prefix_sourceCap
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (targets consumed remaining : List ℕ)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (hrow : start < system.2.length)
    (hstart : start < system.1)
    (htargets : ∀ target ∈ targets,
      start < target ∧ target < system.1)
    (hsplit : targets = consumed ++ remaining) :
    State_finiteNetworkCyclicSmithDenseClearColumnSweepCap.size
      (stateAfter (denseClearColumnFoldStepProgram p exponent).run
        (start, (system, coset)) consumed) ≤
      256 * (N_finiteNetworkCyclicSmithDenseClearColumnSweepCap.size (p ^ exponent) + 2) *
        (State_finiteNetworkCyclicSmithDenseClearColumnSweepCap.size (start, (system, coset)) + 1) ^ 3 := by
  have hconsumed : ∀ target ∈ consumed,
      start < target ∧ target < system.1 := by
    intro target hmem
    exact htargets target (by rw [hsplit]; simp [hmem])
  obtain ⟨outputSystem, outputCoset, hfold, houtValid,
      houtCoset, houtWidth, houtRows, _, houtCompatible⟩ :=
    denseClearColumnFold_valid_shape p exponent start system
      coset consumed hvalid hcoset hwidth hrow hstart hconsumed
  change State_finiteNetworkCyclicSmithDenseClearColumnSweepCap.size
    (foldWords (denseClearColumnFoldStepProgram p exponent).run
      ((start, (system, coset)), consumed)) ≤ _
  rw [hfold]
  exact canonicalDenseColumnState_sourceCap (p ^ exponent)
    start system outputSystem coset outputCoset houtValid
      houtCoset houtWidth houtRows
      (houtCompatible.trans houtWidth)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
