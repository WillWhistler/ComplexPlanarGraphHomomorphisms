module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseClearRowSweepZero
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Source-relative cap for fixed-modulus dense row sweeps

Canonical coefficients and right-hand sides have a fixed bit bound.
Each row update retains the declared unary width and physical row
count. These facts bound every ordinary prefix state by a polynomial
in the complete original state word.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_finiteNetworkCyclicSmithDenseClearRowSweepCap := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDenseClearRowSweepCap := listBitEncoding N_finiteNetworkCyclicSmithDenseClearRowSweepCap
abbrev Row_finiteNetworkCyclicSmithDenseClearRowSweepCap := prodBitEncoding NL_finiteNetworkCyclicSmithDenseClearRowSweepCap N_finiteNetworkCyclicSmithDenseClearRowSweepCap
abbrev Rows_finiteNetworkCyclicSmithDenseClearRowSweepCap := listBitEncoding Row_finiteNetworkCyclicSmithDenseClearRowSweepCap
noncomputable abbrev FiniteNetworkCyclicSmithDenseClearRowSweepCap.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseClearRowSweepCap
open FiniteNetworkCyclicSmithDenseClearRowSweepCap
noncomputable abbrev State_finiteNetworkCyclicSmithDenseClearRowSweepCap :=
  prodBitEncoding N_finiteNetworkCyclicSmithDenseClearRowSweepCap DenseEncoding

/-- Fixed-modulus canonical coefficient lists have a linear framed
bit bound in their physical length. -/
theorem canonicalCoefficientList_size_le
    (modulus : ℕ) (values : List ℕ)
    (hbound : ∀ value ∈ values, value < modulus) :
    NL_finiteNetworkCyclicSmithDenseClearRowSweepCap.size values ≤
      2 * (values.length * (N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size modulus + 1) + 1) := by
  have hsize : ∀ value ∈ values,
      N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size value ≤ N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size modulus := by
    intro value hvalue
    exact natBitEncoding_size_mono
      (Nat.le_of_lt (hbound value hvalue))
  have htokens := listEncodingTokenCount_le N_finiteNetworkCyclicSmithDenseClearRowSweepCap values
    (N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size modulus) hsize
  rw [listBitEncoding_size]
  omega

/-- A valid row's complete coefficient and right-hand-side frame
has a uniform bit bound at its declared width. -/
private theorem canonicalDenseRow_size_le
    (modulus width : ℕ) (row : List ℕ × ℕ)
    (hwidth : row.1.length = width)
    (hrhs : row.2 < modulus)
    (hcoeff : ∀ value ∈ row.1, value < modulus) :
    Row_finiteNetworkCyclicSmithDenseClearRowSweepCap.size row ≤
      4 * width * (N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size modulus + 1) +
        N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size modulus + 5 := by
  have hlist := canonicalCoefficientList_size_le
    modulus row.1 hcoeff
  have hrhsSize : N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size row.2 ≤ N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size modulus :=
    natBitEncoding_size_mono (Nat.le_of_lt hrhs)
  rw [hwidth] at hlist
  simp only [Row_finiteNetworkCyclicSmithDenseClearRowSweepCap, prodBitEncoding_size]
  nlinarith

/-- The complete matrix frame is bounded by row count times the
fixed-width canonical row bound. -/
private theorem canonicalDenseRows_size_le
    (modulus width : ℕ)
    (rows : List (List ℕ × ℕ))
    (hrows : ∀ row ∈ rows,
      row.1.length = width ∧ row.2 < modulus ∧
        ∀ value ∈ row.1, value < modulus) :
    Rows_finiteNetworkCyclicSmithDenseClearRowSweepCap.size rows ≤
      2 * (rows.length *
        (4 * width * (N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size modulus + 1) +
          N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size modulus + 6) + 1) := by
  have hbound : ∀ row ∈ rows,
      Row_finiteNetworkCyclicSmithDenseClearRowSweepCap.size row ≤
        4 * width * (N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size modulus + 1) +
          N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size modulus + 5 := by
    intro row hrow
    exact canonicalDenseRow_size_le modulus width row
      (hrows row hrow).1 (hrows row hrow).2.1
      (hrows row hrow).2.2
  have htokens := listEncodingTokenCount_le Row_finiteNetworkCyclicSmithDenseClearRowSweepCap rows
    (4 * width * (N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size modulus + 1) +
      N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size modulus + 5) hbound
  rw [listBitEncoding_size]
  convert Nat.mul_le_mul_left 2 htokens using 1

/-- Explicit bit bound for any canonical dense state with this
width, row count, and retained pivot control. -/
theorem canonicalDenseState_size_le
    (modulus start : ℕ) (system : DenseSystemWord)
    (hvalid : DenseSystemValid modulus system) :
    State_finiteNetworkCyclicSmithDenseClearRowSweepCap.size (start, system) ≤
      2 * N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size start + 1 + 4 * (system.1 + 1) + 1 +
        2 * (system.2.length *
          (4 * system.1 * (N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size modulus + 1) +
            N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size modulus + 6) + 1) := by
  have hrows := canonicalDenseRows_size_le modulus system.1
    system.2 hvalid.2
  simp only [State_finiteNetworkCyclicSmithDenseClearRowSweepCap, DenseEncoding, prodBitEncoding_size,
    unaryNatBitEncoding_size]
  omega

/-- The original complete state pays for its declared unary width,
its physical row count, and its retained pivot control. -/
private theorem denseInitialState_size_bounds
    (start : ℕ) (system : DenseSystemWord) :
    system.1 ≤ State_finiteNetworkCyclicSmithDenseClearRowSweepCap.size (start, system) ∧
      system.2.length ≤ State_finiteNetworkCyclicSmithDenseClearRowSweepCap.size (start, system) ∧
      N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size start ≤ State_finiteNetworkCyclicSmithDenseClearRowSweepCap.size (start, system) := by
  have hrows : system.2.length ≤ Rows_finiteNetworkCyclicSmithDenseClearRowSweepCap.size system.2 := by
    have h := length_le_listEncodingTokenCount Row_finiteNetworkCyclicSmithDenseClearRowSweepCap system.2
    rw [listBitEncoding_size]
    omega
  simp only [State_finiteNetworkCyclicSmithDenseClearRowSweepCap, DenseEncoding, prodBitEncoding_size,
    unaryNatBitEncoding_size]
  omega

/-- Any canonical matrix with the same width and physical row count
as the source fits one fixed-degree polynomial in the source bits. -/
theorem canonicalDenseState_sourceCap
    (modulus start : ℕ)
    (original current : DenseSystemWord)
    (hvalid : DenseSystemValid modulus current)
    (hwidth : current.1 = original.1)
    (hrows : current.2.length = original.2.length) :
    State_finiteNetworkCyclicSmithDenseClearRowSweepCap.size (start, current) ≤
      64 * (N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size modulus + 2) *
        (State_finiteNetworkCyclicSmithDenseClearRowSweepCap.size (start, original) + 1) ^ 3 := by
  let T := State_finiteNetworkCyclicSmithDenseClearRowSweepCap.size (start, original)
  let S := T + 1
  let K := N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size modulus + 2
  have hinput := denseInitialState_size_bounds start original
  have hn : current.1 ≤ S := by
    rw [hwidth]
    dsimp [S, T]
    omega
  have hk : current.2.length ≤ S := by
    rw [hrows]
    dsimp [S, T]
    omega
  have hs : N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size start ≤ S := by
    exact hinput.2.2.trans (by dsimp [S, T]; omega)
  have hS : 1 ≤ S := by dsimp [S]; omega
  have hK : 2 ≤ K := by dsimp [K]; omega
  have hnk : current.2.length * current.1 ≤ S * S :=
    Nat.mul_le_mul hk hn
  have hnkK :
      current.2.length * current.1 * (N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size modulus + 1) ≤
        S * S * K := by
    exact Nat.mul_le_mul hnk (by dsimp [K]; omega)
  have hkK : current.2.length * N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size modulus ≤ S * K := by
    exact Nat.mul_le_mul hk (by dsimp [K]; omega)
  have hsize := canonicalDenseState_size_le modulus start
    current hvalid
  have hS2 : S ≤ S * S := by nlinarith
  have hS3 : S * S ≤ S ^ 3 := by
    calc
      S * S ≤ (S * S) * S := by
        simpa only [mul_one] using
          Nat.mul_le_mul_left (S * S) hS
      _ = S ^ 3 := by ring
  have hK2 : K * (S * S) ≤ K * S ^ 3 :=
    Nat.mul_le_mul_left K hS3
  dsimp [T, S, K] at *
  nlinarith

/-- Every physical-target prefix stays canonical and retains the
source width and row count, regardless of any zero-pattern or
common-factor invariant. -/
theorem denseClearRowFold_valid_shape
    (p exponent start : ℕ)
    (system : DenseSystemWord) (targets : List ℕ)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hstartRow : start < system.2.length)
    (hstartColumn : start < system.1)
    (htargets : ∀ target ∈ targets,
      target < system.2.length) :
    ∃ output : DenseSystemWord,
      foldWords (denseClearRowFoldStepProgram p exponent).run
        ((start, system), targets) = (start, output) ∧
      DenseSystemValid (p ^ exponent) output ∧
      output.1 = system.1 ∧
      output.2.length = system.2.length := by
  induction targets generalizing system with
  | nil => exact ⟨system, rfl, hvalid, rfl, rfl⟩
  | cons target rest ih =>
      have htarget := htargets target (by simp)
      let changed := (denseClearRowAt p exponent start target system).2
      have hshape := denseClearRowAt_shape p exponent start target system
      have hchangedValid : DenseSystemValid (p ^ exponent) changed :=
        denseSelectedAddSystem_valid (p ^ exponent)
          (denseClearRowAt p exponent start target system).1
          start target system hvalid
      have hstartNew : start < changed.2.length := by
        simpa [changed, hshape.2] using hstartRow
      have hcolumnNew : start < changed.1 := by
        simpa [changed, hshape.1] using hstartColumn
      have hrest : ∀ next ∈ rest,
          next < changed.2.length := by
        intro next hnext
        simpa [changed, hshape.2] using
          htargets next (by simp [hnext])
      obtain ⟨output, hfold, houtValid, houtWidth, houtRows⟩ :=
        ih changed hchangedValid hstartNew hcolumnNew hrest
      refine ⟨output, ?_, houtValid, ?_, ?_⟩
      · change foldWords
          (denseClearRowFoldStepProgram p exponent).run
            ((denseClearRowFoldStepProgram p exponent).run
              ((start, system), target), rest) = _
        rw [denseClearRowFoldStepProgram_run p exponent start
          target system hvalid hstartRow htarget hstartColumn]
        exact hfold
      · exact houtWidth.trans hshape.1
      · exact houtRows.trans hshape.2

/-- The complete original state pays one fixed cubic bit cap for
every ordinary row-sweep prefix on a canonical source. -/
theorem denseClearRowFold_prefix_sourceCap
    (p exponent start : ℕ)
    (system : DenseSystemWord) (targets : List ℕ)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hstartRow : start < system.2.length)
    (hstartColumn : start < system.1)
    (htargets : ∀ target ∈ targets,
      target < system.2.length)
    (consumed remaining : List ℕ)
    (hsplit : targets = consumed ++ remaining) :
    State_finiteNetworkCyclicSmithDenseClearRowSweepCap.size
      (stateAfter (denseClearRowFoldStepProgram p exponent).run
        (start, system) consumed) ≤
      64 * (N_finiteNetworkCyclicSmithDenseClearRowSweepCap.size (p ^ exponent) + 2) *
        (State_finiteNetworkCyclicSmithDenseClearRowSweepCap.size (start, system) + 1) ^ 3 := by
  have hconsumed : ∀ target ∈ consumed,
      target < system.2.length := by
    intro target hmem
    exact htargets target (by rw [hsplit]; simp [hmem])
  obtain ⟨output, hfold, houtValid, houtWidth, houtRows⟩ :=
    denseClearRowFold_valid_shape p exponent start system consumed
      hvalid hstartRow hstartColumn hconsumed
  change State_finiteNetworkCyclicSmithDenseClearRowSweepCap.size
    (foldWords (denseClearRowFoldStepProgram p exponent).run
      ((start, system), consumed)) ≤ _
  rw [hfold]
  exact canonicalDenseState_sourceCap (p ^ exponent) start
    system output houtValid houtWidth houtRows

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
